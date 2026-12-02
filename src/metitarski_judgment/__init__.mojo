"""Layer-2 `judgment` integration for MetiTarski: Scalar domain checking, independent proof
reconstruction, and `MetiTarskiEngine` facade (Gates MT-G5, MT-G6, MT-G8).
"""

from .domain_check import (
    DomainContext, DomainCheckResult, classify_scalar_domain,
    DOMAIN_OK, DOMAIN_MISSING_REAL_GUARD, DOMAIN_EMPTY_GOAL,
)
from .reconstruct import (
    JudgmentRecipe, RecipeOp, ExternalClaimRecord, reconstruct_recipe,
    DEP_CORE, DEP_PROFILE_AXIOM, DEP_THEOREM, DEP_IMPORTED_STATEMENT, DEP_EXTERNAL,
    EVIDENCE_CHECKED, EVIDENCE_UNCHECKED,
    OP_ASSUME, OP_THEOREM, OP_AUDITED_BOUND, OP_RESOLVE, OP_PARAMOD,
    OP_PRODUCT_SPLIT, OP_CASE_SPLIT, OP_RCF_NATIVE, OP_RCF_EXTERNAL_CLAIM,
)
from .engine import (
    MetiTarskiEngine, EngineDescriptorInfo, EngineOutcome,
    ENGINE_PROVED_CHECKED, ENGINE_REFUSED_DOMAIN, ENGINE_COUNTEREXAMPLE,
    ENGINE_INCOMPLETE, ENGINE_VERIFY_FAILED,
)
