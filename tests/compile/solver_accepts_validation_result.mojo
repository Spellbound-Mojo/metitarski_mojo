from metitarski import Context, ProverConfig, Solver, validate_prover_config


def main() raises:
    var ctx = Context()
    var solver = Solver(ctx, validate_prover_config(ProverConfig()))
