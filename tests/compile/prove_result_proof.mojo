from metitarski import MTProof, ProveResult


def read_proof(result: ProveResult) -> MTProof:
    return result.proof.copy()


def main():
    pass
