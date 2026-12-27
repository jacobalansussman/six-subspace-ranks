# Shared pairings for six subspaces and a face with one arbitrary block

Jacob Sussman · 27 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proofs](Solution.lean) · [Exact computation](checks/verify.py)

## Code license

Copyright 2026 Jacob Sussman.

The Lean formalization, build configuration, and computational checking code
are licensed under the [Apache License, Version 2.0](LICENSE) (SPDX identifier
`Apache-2.0`). The manuscript files in `paper/` are excluded from this code
license. Third-party dependencies retain their own licenses.

## What is proved

**Theorem 2.1** compares two triples of arbitrary finite-dimensional subspaces by tracing them on the intersection of their spans. The common pairing gives a bound with two maxima. Its observable version expands into four linear rank inequalities. The two Lean theorems prove the subspace statements over an arbitrary field. Passing to the closed cone uses linearity and continuity.

**Theorem 1.1** describes an exposed face of the closed all-fields cone. Three axes span directly and eight of nine square blocks are invertible. The ninth block is unrestricted. The face has dimension 18, with 79 facets and 56,207 primitive extreme rays. The paper gives the construction and the checker certifies the finite enumeration. This result has not been formalized in Lean.

| Rank of the ninth block | Rays |
| --- | ---: |
| Zero | 49 |
| Strictly between zero and full | 41,040 |
| Full | 15,118 |

The unrestricted six-variable polyhedrality problem remains open in this work.

## Reproduce the finite computation

Use Python 3.10 or newer with assertions enabled and a C++17 compiler with 128-bit integer support. No Python dependencies are required. The checker builds a temporary executable using `CXX` or `c++`.

```sh
cd checks
python3 -B verify.py > replay.txt
diff -u verified.txt replay.txt
```

The last line should read `PASS`. The files `facets.json` and `lifts.json` encode the 79 inward rows and the 8,211 representatives with lift parameters. The script checks the common-pairing rows, template decompositions, feasibility and rank formulas. It expands the symmetry orbits and independently enumerates the rays by double description, compares both sets and checks facet ranks. The general geometric argument is in Sections 2–4 of the paper.

## Check the Lean proofs

Use Elan with the supplied toolchain and pinned Mathlib. From the repository root, with dependencies available, run

```sh
lake exe cache get
lake build Solution
lake env lean Audit.lean
lake build Challenge
```

* `SixRanks.shared_pairing` proves the common-pairing inequality.
* `SixRanks.observed_bounds` proves its observable form with both maxima.
* [Audit output](checks/lean-axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound` for the two theorems and the two definitions.
* `Challenge.lean` is the statement-only Comparator input. Its two intentional `sorry` declarations are independent of `Solution.lean`. The proofs import no challenge statements.

The two modules were compiled directly with Lean 4.37.0 against cached Mathlib. A separate Comparator run is required for an independent comparison. The repository makes no claim of platform acceptance.

## Build the manuscript

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The bibliography is embedded. The author directed the investigation. OpenAI ChatGPT and Codex assisted extensively with the mathematics, writing, software and formalization. This is a research preprint awaiting independent review.
