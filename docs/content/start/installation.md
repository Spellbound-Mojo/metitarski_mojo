# Installation

`metitarski_mojo` targets **Mojo 1.2.0**, **APN Mojo 1.0.2**,
**FP Mojo nightly `7d9465a`**, **Poly Mojo 1.0.2**, and **Z3 5.3.3** (`z3_mojo`) on:

- Linux x86-64 (`linux-64`)
- Linux ARM64 (`linux-aarch64`)
- macOS Apple Silicon (`osx-arm64`)

## Setting up from a checkout

Clone `z3_mojo` next to `metitarski_mojo`, fetch `libz3`, and let
[Pixi](https://pixi.sh/) install the rest of the toolchain:

```sh
# 1. Clone z3_mojo beside metitarski_mojo and download libz3 5.3.3
git clone https://github.com/Spellbound-Mojo/z3_mojo.git
cd z3_mojo
pixi install
pixi run fetch
cd ..

# 2. Clone and set up metitarski_mojo
git clone --recurse-submodules https://github.com/Spellbound-Mojo/metitarski_mojo.git
cd metitarski_mojo
pixi install
```

`pixi.toml` points `Z3_MOJO_LIBRARY` at
`$PIXI_PROJECT_ROOT/../z3_mojo/third_party/z3/bin/libz3.{so,dylib}` and installs
`mojo==1.2.0`, `apn_mojo==1.0.2`, and `poly_mojo==1.0.2`. FP Mojo nightly is
imported from `third_party/fp_mojo/src` at pinned commit
`7d9465af1b4df96a4a3244c955605d01a63a7de5`. Existing checkouts should run
`git submodule update --init --recursive` after pulling.

## Checking your setup

Run all 10 test suites (terms/arithmetic, polynomial RCF solver, prover,
high-level Mojo API, splitting and counterexamples, proof verification, Track A
and Track B MetiTarski 2.4 faithfulness, compile-fail API checks, and the bound
soundness audit):

```sh
pixi run test
```

Compile and run every example in `docs/examples/`:

```sh
pixi run docs-test
```

Build the `-O3` TPTP command-line runner (`build/metit_bench`):

```sh
pixi run build-bench
```

## Installing as a Pixi dependency (once published)

Once `z3_mojo` and `metitarski_mojo` are published to `modular-community`, you
will be able to add them directly to any Mojo project without a sibling
checkout:

```sh
pixi init my-prover-project \
  --platform linux-64 --platform linux-aarch64 --platform osx-arm64 \
  -c https://conda.modular.com/max \
  -c https://repo.prefix.dev/modular-community \
  -c conda-forge
cd my-prover-project
pixi add "mojo==1.2.0" "metitarski_mojo"
```

## Previewing the docs locally

The documentation site uses its own small Pixi environment (`-e docs`):

```sh
pixi run docs-gen            # regenerate API reference pages from src/
pixi run -e docs docs-check  # build docs strictly and check links/search
pixi run -e docs docs-serve  # local preview with live reload
```
