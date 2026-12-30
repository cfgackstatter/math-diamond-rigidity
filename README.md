# math-diamond-rigidity

Algebraic core of causal-diamond volume rigidity: if the
order-\(\tau^2\) and vacuum order-\(\tau^4\) diamond-volume coefficients
vanish for every unit timelike axis, the Ricci and Weyl tensors vanish.

The English statement is `notes/candidate-theorem.md`. It is identical to
`Challenge.lean`. The geometric reading is `notes/diamond-rigidity.md`.
The nearest published and formalized results are in `notes/prior-art.md`.

## Status

- The algebraic core is proved in Lean with no `sorry`.
- `Challenge.lean` states the four theorems with `sorry` by design.
  The proofs are in `DiamondRigidity/` and are exported by
  `Solution.lean`.
- The paper is `paper/main.tex`.
- The public repository is <https://github.com/cfgackstatter/math-diamond-rigidity>.
- The all-versions Zenodo DOI is [10.5281/zenodo.25793540](https://doi.org/10.5281/zenodo.25793540).

## Layout

```
math-diamond-rigidity/
  Challenge.lean                    statement, Mathlib only
  Solution.lean                     proved exports
  DiamondRigidity/                  Ricci, restriction, screen, null lemma
  paper/main.tex                    pdfLaTeX note
  notes/
    candidate-theorem.md            English statement
    diamond-rigidity.md             geometric proof (motivation)
    prior-art.md                    nearest published and formalized results
    workflow.md                     order of work
    ai-use.md                       disclosure log
  scripts/
    check_diamond_volume.py         geometric coefficient checks
    compare_challenge.py            Challenge against Solution
```

## Check

```bash
lake build DiamondRigidity Solution Challenge
python3 scripts/compare_challenge.py
cd paper && make
```

An arXiv source upload of the paper should include `paper/main.tex`,
`paper/references.bib` and the generated `paper/main.bbl`.

The volume script needs NumPy, SymPy and mpmath:

```bash
python3 scripts/check_diamond_volume.py
```
