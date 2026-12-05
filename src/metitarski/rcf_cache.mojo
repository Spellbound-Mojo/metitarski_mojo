"""Canonical RCF query cache and bounded subset-UNSAT core history."""

from std.collections import Dict
from .clause import Literal


def _clause_key(clause: List[Literal]) -> String:
    var key = String()
    for i in range(len(clause)):
        if i > 0:
            key += "|"
        if clause[i].negated:
            key += "~"
        key += String(Int(clause[i].atom))
    return key^


def _query_cache_key(clauses: List[List[Literal]]) -> String:
    """Canonical sorted string key for a set of ground algebraic clauses."""
    var parts = List[String](capacity=len(clauses))
    for i in range(len(clauses)):
        parts.append(_clause_key(clauses[i]))
    for i in range(1, len(parts)):
        var key = parts[i]
        var j = i - 1
        while j >= 0 and key < parts[j]:
            parts[j + 1] = parts[j]
            j -= 1
        parts[j + 1] = key
    var out = String()
    for i in range(len(parts)):
        if i > 0:
            out += ";"
        out += parts[i]
    return out^


struct RCFCache(Movable):
    var verdicts: Dict[String, UInt8]
    var smt_provenance: Dict[String, Bool]
    var unsat_cores: List[List[String]]
    var unsat_core_used_smt: List[Bool]
    var max_entries: Int
    var max_unsat_cores: Int

    def __init__(out self, max_entries: Int = 4096, max_unsat_cores: Int = 512):
        self.verdicts = Dict[String, UInt8]()
        self.smt_provenance = Dict[String, Bool]()
        self.unsat_cores = List[List[String]]()
        self.unsat_core_used_smt = List[Bool]()
        self.max_entries = max_entries
        self.max_unsat_cores = max_unsat_cores

    def get(self, key: String) -> Optional[UInt8]:
        return self.verdicts.get(key)

    def used_smt_for(self, key: String) -> Bool:
        return self.smt_provenance.get(key).or_else(False)

    def set_used_smt(mut self, key: String, used_smt: Bool):
        self.smt_provenance[key] = used_smt

    def record(mut self, key: String, verdict: UInt8):
        if len(self.verdicts) >= self.max_entries:
            self.verdicts.clear()
            self.smt_provenance.clear()
        self.verdicts[key] = verdict

    def clear_unknown(mut self, unknown_verdict: UInt8):
        var to_drop = List[String]()
        for entry in self.verdicts.items():
            if entry.value == unknown_verdict:
                to_drop.append(entry.key)
        for i in range(len(to_drop)):
            _ = self.verdicts.pop(to_drop[i], unknown_verdict)
            _ = self.smt_provenance.pop(to_drop[i], False)

    def record_unsat_core(mut self, clauses: List[List[Literal]], used_smt: Bool = False):
        if len(clauses) == 0 or len(clauses) > 12:
            return
        var keys = List[String](capacity=len(clauses))
        var seen = Dict[String, Bool]()
        for i in range(len(clauses)):
            var key = _clause_key(clauses[i])
            if key not in seen:
                seen[key] = True
                keys.append(key^)
        if len(self.unsat_cores) >= self.max_unsat_cores:
            _ = self.unsat_cores.pop(0)
            _ = self.unsat_core_used_smt.pop(0)
        self.unsat_cores.append(keys^)
        self.unsat_core_used_smt.append(used_smt)

    def record_unsat(
        mut self,
        key: String,
        clauses: List[List[Literal]],
        unsat_verdict: UInt8,
        used_smt: Bool = False,
    ):
        self.record(key, unsat_verdict)
        self.set_used_smt(key, used_smt)
        self.record_unsat_core(clauses, used_smt)

    def has_subset_unsat(self, clauses: List[List[Literal]]) -> Tuple[Bool, Bool]:
        if len(self.unsat_cores) == 0:
            return (False, False)
        var query_set = Dict[String, Bool]()
        for i in range(len(clauses)):
            query_set[_clause_key(clauses[i])] = True
        var matched_smt = False
        for i in range(len(self.unsat_cores) - 1, -1, -1):
            ref core = self.unsat_cores[i]
            if len(core) > len(query_set):
                continue
            var subset = True
            for j in range(len(core)):
                if core[j] not in query_set:
                    subset = False
                    break
            if subset:
                if not self.unsat_core_used_smt[i]:
                    return (True, False)
                matched_smt = True
        if matched_smt:
            return (True, True)
        return (False, False)
