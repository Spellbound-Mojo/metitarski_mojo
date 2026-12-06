from metitarski import Prover, ProverConfig, validate_prover_config


def main():
    var prover = Prover(validate_prover_config(ProverConfig()))
