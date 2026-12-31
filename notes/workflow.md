# Workflow

## Goal

Prove the algebraic core of causal-diamond volume rigidity, formalize it
in Lean 4, and write a pdfLaTeX note. The geometric theorem motivates
the algebraic core; Mathlib has no Lorentzian manifold library sufficient
to state causal diamonds.

## Order of work

1. Keep the machine able to build Mathlib from cache.
2. Maintain the prior-art table.
3. Freeze one English theorem, with every hypothesis explicit.
4. Formalize that theorem in Lean, with no `sorry`.
5. Match the paper statement to `Challenge.lean`.
6. Deposit the public commit, Palomar record, and Hexagon source.

State on 31 December 2026:

- Steps 1--5 are done for the algebraic core. The frozen statement is
  `notes/candidate-theorem.md` and `Challenge.lean`. The proofs are in
  `DiamondRigidity/` and `Solution.lean`. The paper is
  `paper/main.tex`.
- The public repository is
  `https://github.com/cfgackstatter/math-diamond-rigidity`.
  Release `v1.0.1` is archived at Zenodo and includes the DOI in the
  paper. The all-versions DOI is `10.5281/zenodo.25793540`.
- Palomar submission is in progress. The Hexagon source is prepared;
  the deposit itself has not been made.

## Next steps

1. Finish Palomar registration after the review.
2. The human contributor submits the Hexagon source.
