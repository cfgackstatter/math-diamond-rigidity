# AI use

Generative AI is used as a tool.
It is not an author.

## Uses so far

- A prior-art search on causal-diamond volume rigidity, recorded in `notes/prior-art.md`.
- The proof outline in `notes/diamond-rigidity.md`: the decomposition of the vacuum order-\(\tau^4\) coefficient, the constant \(c_d\) from the plane-wave volume, the restriction to the null cone, the null lemma, and the outline of the smooth-dependence lemma.
- The geometric proof in `notes/diamond-rigidity.md`: smooth dependence of the diamond volume, vanishing of the odd coefficients, the vacuum reduction of the order-\(\tau^4\) coefficient, the spanning argument for \(C^2\), \(K(u)\) and \(E(u)\), the plane-wave world function, and the model-space expansions of \(a_2\).
- `scripts/check_diamond_volume.py`: exact series for the order-\(\tau^2\) constants in two model spaces, the plane-wave constant \(c_d\) in dimensions 4 to 8, the Weyl-tensor identities, and a rank test of the null lemma.
- The English statement in `notes/candidate-theorem.md` and `Challenge.lean` (Ricci step, restriction of a vacuum quartic to the null cone, screen vanishing, null lemma).
- Lean proofs with no `sorry`: `DiamondRigidity/Ricci.lean`, `Null.lean` (polynomial interpolant), `Screen.lean` (Lorentz Frobenius of the screen block), `Weyl.lean` (electric, magnetic, and assembly of \(C=0\)).
- `scripts/compare_challenge.py`, a local check that `Challenge.lean` and `Solution.lean` state the same definitions and theorems, and `formalization.yaml`.
- Draft of `paper/main.tex` and `paper/references.bib` for the algebraic core, with the geometric reading as motivation.
- Revision of `paper/main.tex` after a referee-style reading: process language removed, Weyl symmetries written out, algebraic and geometric claims separated, proofs expanded, and the Gackstatter citation corrected against Schimming's bibliography. The same English statement was copied into `notes/candidate-theorem.md` and the module comment of `Challenge.lean`.
- Follow-up corrections to the same draft: Theorem~1 numbering, preservation of the German title in the bibliography, and weaker wording for the unproved geometric spanning statement.
- Minor paper corrections: citation of the Lean files, Lean~4 and Mathlib; a sign remark for the homogeneous quartic; retention of `paper/main.bbl` for an arXiv upload; and a shorter screen-vanishing sentence in the null lemma. No public archive URL was inserted, because the repository has not been deposited.
- Rename of the Lean library from the earlier `MathBounds` layout to `DiamondRigidity/`, matching the paper, and removal of leftover files from abandoned topics.
- Notation polish in the null-lemma proof: the spatial electric bilinear form is written \(\mathcal{E}(x,y)\), so that it is distinct from the scalar contraction \(E(v)\).
- First public GitHub commit and release `v1.0.0`. After the author enabled the Zenodo GitHub integration, the release was archived and the all-versions DOI `10.5281/zenodo.25793540` was inserted in `paper/references.bib`. Release `v1.0.1` archives that citation.
- Palomar metadata repair in `formalization.yaml`: the local note is recorded as an original proof, cited papers use the Palomar source types, and the review status is `unchecked`.
- GitHub Pages was enabled for the documentation deploy, and Lean Action CI was restricted to `main`, pull requests, and manual runs so tag pushes no longer fail the Pages deploy.
- A short AI-use section was added to `paper/main.tex` for the Hexagon methodology statement.
- The ORCID URL `https://orcid.org/0009-0004-6327-257X` was added under the author name as contact information for the Hexagon deposit.
- The AI-use section in `paper/main.tex` was rewritten to record the repeated Grok exchanges and to state that no part of the mathematics has been checked or understood by a human.

## Human responsibility

The human contributor is responsible for the deposit.
No part of the mathematics has been checked or understood by a human.
