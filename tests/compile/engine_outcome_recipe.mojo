from metitarski_judgment import EngineOutcome, JudgmentRecipe


def read_recipe(outcome: EngineOutcome) -> Optional[JudgmentRecipe]:
    return outcome.recipe.copy()


def main():
    pass
