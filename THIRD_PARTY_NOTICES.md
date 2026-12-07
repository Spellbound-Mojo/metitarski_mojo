# Third-Party Notices

This repository implements a native Mojo port of the MetiTarski theorem prover
and its special-function bound libraries.

## MetiTarski 2.4 & Metis (MIT License)

Algorithms, term-ordering heuristics (extended KBO with subterm coefficients),
clause-splitting mechanics (`SplitStack`), special-function upper/lower bound
axioms (`tptp/Axioms/*.ax`), and benchmark problem suites are derived from
MetiTarski 2.4 (University of Cambridge — B. Akbarpour, L. C. Paulson,
J. P. Bridge, G. O. Passmore) and Joe Hurd's Metis prover, distributed under
the MIT License:

> Permission is hereby granted, free of charge, to any person obtaining a copy
> of this software and associated documentation files (the "Software"), to deal
> in the Software without restriction, including without limitation the rights
> to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
> copies of the Software, and to permit persons to whom the Software is
> furnished to do so, subject to the following conditions:
>
> The above copyright notice and this permission notice shall be included in
> all copies or substantial portions of the Software.
>
> THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
> IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
> FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
> AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
> LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
> OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
> THE SOFTWARE.

## FP Mojo (Apache-2.0 License)

`third_party/fp_mojo` is a source submodule of
[Spellbound-Mojo/fp_mojo](https://github.com/Spellbound-Mojo/fp_mojo), pinned to
commit `7d9465af1b4df96a4a3244c955605d01a63a7de5`. FP Mojo is distributed under
the Apache License 2.0; its license and notices are included in the submodule.
