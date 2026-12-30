# Prior art

Status: **frozen algebraic core, 29 December 2026.**
The frozen statement is `notes/candidate-theorem.md`. The geometric
diamond-volume theorem remains the motivation and is not the frozen
statement.

The active question is causal-diamond volume rigidity: if every sufficiently
small causal diamond in a Lorentzian manifold has the volume of the
Minkowski diamond of the same proper duration, is the manifold flat?
This is the diamond form of the Lorentzian volume problem that F. Gackstatter
posed for truncated light cones.

Signature convention in the sources below is not uniform. Comparisons of
coefficients use the convention of the source being quoted.

## Nearest published results

| Result | What it proves | Relation to the diamond statement |
| --- | --- | --- |
| F. and B. Gackstatter, *Über Volumendefekte und Krümmung in Riemannschen Mannigfaltigkeiten mit Anwendungen in der Relativitätstheorie*, Ann. Phys. (7) 41 (1984), 35–44; F. Gackstatter, personal communication, as cited by Schimming | Related volume defects of truncated light cones to curvature in dimension 4. Schimming records the flatness conjecture as a personal communication | The conjecture that the diamond statement generalizes. The diamond is a two-tip Alexandrov set, not a truncated cone |
| R. Schimming, *Lorentzian geometry as determined by the volumes of small truncated light cones*, Arch. Math. (Brno) 24 (1988), no. 1, 5–15 | In Lorentzian dimension at least 3, a manifold whose small truncated light cones have the Minkowski volume is flat. The same volumes detect Ricci-flatness. The proof uses the expansion of the cone volume | The nearest proved rigidity theorem. It is about cones from one vertex, not about diamonds. It does not cite causal diamonds |
| R. Schimming and D. Matel-Kaminska, *The volume problem for pseudo-Riemannian manifolds*, Z. Anal. Anwend. 9 (1990), no. 1, 3–14 | In signature \((p,q)\) with \(p,q \ge 2\), vanishing cone-volume defect does not force flatness. They conjecture that it forces the manifold to be simply harmonic | A different signature. The diamond search stays in Lorentzian signature |
| J. Myrheim, CERN-TH-2538 (1978) | Volume of a small causal diamond in dimension 4, including the first curvature correction | The expansion, not a rigidity theorem |
| G. W. Gibbons and S. N. Solodukhin, *The geometry of small causal diamonds*, Phys. Lett. B 649 (2007), 317–324, arXiv:hep-th/0703098 | In every dimension \(d\), \(V = V_{\mathrm{flat}}(\tau)\bigl(1 - \frac{d}{24(d+1)(d+2)} R \tau^2 + \frac{d}{24(d+1)} R_{\hat 0\hat 0} \tau^2 + \cdots\bigr)\). The directional dependence measures the Ricci tensor. They note that causal order plus volume fixes the metric, and they do not give the order-\(\tau^4\) term in dimension greater than 2 | The order-\(\tau^2\) law used below. They do not state that matching the Minkowski volume forces flatness or Ricci-flatness |
| S. Khetrapal and S. Surya, Class. Quantum Grav. 30 (2013), 065005, arXiv:1212.0629 | The boundary contribution to the small-diamond volume is \(V_{\mathrm{flat}} \cdot (\tau^2/24) R_{00}\) in every dimension, and the next correction vanishes | Supports the order-\(\tau^2\) expansion. No rigidity statement |
| J. Wang, *Geometry of small causal diamonds*, Phys. Rev. D 100 (2019), 064020, arXiv:1904.01034 | Vacuum expansion of the Alexandrov-interval volume through the leading Weyl-squared term, in general dimension, Eq. (79) | The only published vacuum volume formula at this order. Its printed \(E^2\) and \(H^2\) coefficients are not used below: three later computations disagree with Eq. (79) in dimension 4 |
| C. Berthiere, G. Gibbons and S. N. Solodukhin, *Comparison theorems for causal diamonds*, Phys. Rev. D 92 (2015), 064036, arXiv:1507.03619 | Inequalities between diamond volumes in curved and Minkowski spacetimes, mainly for large diamonds in static asymptotically flat geometries | Comparison, not the small-diamond rigidity statement |
| Y. Choquet-Bruhat, P. T. Chruściel and J. M. Martín-García, *The light-cone theorem*, Class. Quantum Grav. 26 (2009), 135011, arXiv:0905.2133 | Under energy conditions, light-cone cross-section areas are at most the Minkowski, de Sitter or anti-de Sitter areas, with equality forcing the model geometry in a domain of dependence | Area of a light-cone cut, with energy conditions. The diamond statement asks for volumes and assumes no energy condition |
| R. Milson, A. Coley, V. Pravda and A. Pravdová, *Alignment and algebraically special tensors in Lorentzian geometry*, arXiv:gr-qc/0401010; A. Coley, R. Milson, V. Pravda and A. Pravdová, *Classification of the Weyl tensor in higher dimensions*, arXiv:gr-qc/0401008 | A null vector \(k\) is aligned with the Weyl tensor when the boost-weight-2 components \(C_{0i0j}\) vanish. In dimension at least 5 the generic Weyl tensor has no aligned null direction | The algebraic lemma of the proof says that a Weyl tensor for which every null direction is aligned is zero. This is the statement that a nonzero Weyl tensor has maximal boost order 2, which these papers use. A sentence stating it as a lemma was not located in the four sources searched; `notes/diamond-rigidity.md` gives a direct proof |
| A. Gray and L. Vanhecke; later partial results including arXiv:2404.15665 | Riemannian geodesic-ball volumes. The flat volume conjecture is proved in dimensions at most 3 and remains open in general from dimension 4 | The Riemannian analogue. It is not a Lorentzian diamond theorem |

## Later computations, not used as published theorems

| Source | What it claims | Status for this search |
| --- | --- | --- |
| G. Pellegrin, Zenodo 10.5281/zenodo.22051159, 22 August 2026 | Corrects Wang Eq. (79). The corrected numerator is \((7d^3+58d^2+146d+116)E^2 + 3(d+2)(d+6)H^2 - \frac32(d+2)D^2\). In dimension 4 this is \(\delta V/V_{\mathrm{flat}} = (17 E^2 + 3 B^2)\tau^4/10080\). The note says J. Wang confirmed the correction privately | Unrefereed. The dimension-4 combination \(17E^2+3B^2\) agrees with the two checks in the next rows |
| OpenRSI-Foundation/physics-commons issue 706, 13 December 2026 | Same dimension-4 coefficients: \(V = \frac{2\pi}{3} l^4\bigl(1 + l^4(\frac{17}{630} E^2 + \frac{1}{210} B^2) + O(l^6)\bigr)\), with \(l=\tau/2\) | Unrefereed GitHub comment |
| M. F. Abdel-Sattar, Zenodo record 25609057, 24 December 2026 | Dimension 4, through order \(\tau^4\). Rest-frame vacuum coefficient \(c_4 = (17 E^2 + 3 B^2)/10080\). An exact plane-wave integral and a Schwarzschild type-D expansion are reported to give \(255 E^2 + 45 B^2\) in the units \(\pi l^8/14175\), against Wang's \(254 E^2 + 90 B^2\). The plane wave checks only the sum, because \(E^2=B^2\) there; the Schwarzschild check is reported to separate the \(E^2\) coefficient | Unrefereed manuscript. The plane-wave integral was recomputed in this project; see below. The Schwarzschild separation was not recomputed here |
| G. Pellegrin, *Quartic vacuum curvature corrections to causal-set chain abundances and the Kretschmann contrast*, Zenodo 10.5281/zenodo.25229320 (the index page shows 1 July 2026; the text cites December 2026 material) | Dimension 4, Ricci-flat neighbourhood. Theorem 1 states the interval-volume response \((17E^2+3B^2)T^4/10080\). The proof classifies the scalar coefficients by contractions with \(g\) and \(u\), calibrates on exact Kasner and plane-wave geometries, and includes a smooth-dependence argument that splits the diamond at a waist time | Unrefereed. This is the nearest existing text to sections 2, 3 and 5 of `notes/diamond-rigidity.md`, in dimension 4. It states no rigidity theorem and no general-dimension result |
| G. Pellegrin, *Exact causal-chain abundances and volume-matched suppression in symmetric vacuum plane waves*, Zenodo 10.5281/zenodo.25228661, 15 December 2026 | Dimension 4. Exact plane-wave volume ratio, with leading term \(W T^4/1008\), \(W = E^2+B^2\) | Unrefereed. Equal to \(c_4 E(u) = E^2/504\) of this project, since \(E^2=B^2\) on the plane wave |

## What this project checked

`scripts/check_diamond_volume.py`, run on 27 December 2026.

The proof these checks support is `notes/diamond-rigidity.md`.

- Order \(\tau^2\). The Gibbons–Solodukhin constants \(p = -\frac{d}{24(d+1)(d+2)}\), \(q = \frac{d}{24(d+1)}\) were recomputed from exact series for the Einstein static universe and de Sitter space in dimensions 2 to 8. The algebraic step is short: if \(pR + q\operatorname{Ric}(u,u) = 0\) for every unit timelike \(u\), then \(q\operatorname{Ric} = pR\,g\), hence \(R=0\) and \(\operatorname{Ric}=0\), because \(q \ne 0\) and \(q - pd = \frac{d}{12(d+2)} \ne 0\).
- Order \(\tau^4\), vacuum, every dimension \(d \ge 4\). The coefficient of \(E(u) = C_{aubu}C^{a}{}_u{}^{b}{}_u\) in the decomposition \(a\,C^2 + b\,K(u) + c\,E(u)\) is \(c_d = \frac{d(7d+22)}{2880(d+1)(d+3)}\). It was derived by hand from the exact plane-wave volume and checked by exact series in dimensions 4 to 8 and by quadrature in dimensions 4, 5 and 6. On the plane wave it agrees with Pellegrin's corrected numerator in every dimension and disagrees with the printed numerator of Wang's Eq. (79).
- Linear algebra of the Weyl tensor, dimensions 4, 5 and 6: the identities \(H^2 = K + 2E\) and \(D^2 = C^2 + 4K + 4E\); \(C^2 = 0\) and \(K = 0\) for the plane wave; \(E(k)\) as a sum of squares on null vectors; and the null lemma as a rank statement on the Weyl space (ranks 10, 35, 84).
- Dimension 4. The plane-wave value \(c_4 = 1/504\) equals the combination \((17 E^2 + 3 B^2)/10080\) at \(E^2 = B^2\). The separate electric and magnetic coefficients were not rederived here, and the proof does not use them.

## Nearest formalized results

| Source | What is formalized | Relation |
| --- | --- | --- |
| This repository, `DiamondRigidity/` | The algebraic Ricci step, restriction of a vacuum quartic to the null cone, screen vanishing, and the null lemma | The frozen statement |
| the-omega-institute blueprint `CausalOrderWeylDeformation4D`, snapshot of 28 November 2026 | Lean statements: the flat diamond volume \(\pi\tau^4/24\); the order-\(\tau^2\) volume coefficient; vanishing of that coefficient on every unit timelike axis if and only if the Ricci sector vanishes; a nonzero Weyl tensor whose order-\(\tau^2\) coefficient vanishes in every direction | Formalizes the Ricci step in dimension 4, and records that volumes at order \(\tau^2\) do not see the Weyl tensor. It does not state diamond-volume rigidity, and it does not formalize the order-\(\tau^4\) coefficient |
| Mathlib, pinned revision in this repository | No Lorentzian manifold library sufficient for causal diamonds, proper time, or curvature expansions | A Lean proof of the geometric theorem is not available from the library as it stands. The algebraic Ricci step can be formalized |

No formalization of the statement "Minkowski volumes of all small causal diamonds imply flatness" was found.

## What was not found

Searches on 27 December 2026, over arXiv, Crossref, Zenodo, two general web searches and the pages cited above, did not find a published or unrefereed theorem of the following form: a Lorentzian manifold is flat if every sufficiently small causal diamond has the Minkowski volume of the same proper duration.

The searches also did not find a proof that the vacuum order-\(\tau^4\) diamond volume vanishes for every axis only when the Weyl tensor vanishes, in dimension greater than 4, and did not find the constant \(c_d\) stated in closed form.

In dimension 4 the rigidity statement is a short corollary of the formula \((17E^2+3B^2)\tau^4/10080\) in the unrefereed manuscripts above. The contribution that the search supports is therefore the theorem statement itself, its proof in every dimension through the restriction to the null cone, and the constant \(c_d\).

## Gaps recorded at freeze

The algebraic core was frozen on 29 December 2026. The geometric theorem
is not the frozen statement. The following remain for the geometric
reading.

- The geometric proof is written in `notes/diamond-rigidity.md`. It cites Kraft–Procesi, *Classical Invariant Theory, a Primer*, §10.2, for the first fundamental theorem of \(\mathrm{O}(d-1)\), and Procesi, Adv. Math. 19 (1976), §7, for the multilinear form.
- The proof uses only the plane-wave constant \(c_d\). The disputed coefficients of \(E^2\), \(H^2\) and \(D^2\) in Wang's Eq. (79) are outside the argument, and the paper should say so.
- An explicit statement of the null lemma in the literature on Weyl aligned null directions should be looked for once more before the paper cites that literature. The proof note proves the lemma directly.
- Constant-curvature models have their own diamond volumes. A de Sitter or anti-de Sitter form of the statement needs its own expansion and is outside the working theorem.
- The search covered what the tools could reach. MathSciNet and zbMATH reviews of Schimming's paper and its citing papers were not consulted.
- Abdel-Sattar and Pellegrin give smooth-dependence arguments in dimension 4; both are unrefereed and were not rechecked here. The proof note writes the argument for every dimension.

## Search record

- Schimming 1988, full text from dml.cz, read earlier on 27 December 2026. Volume, issue and pages from the EuDML record 18228.
- Schimming–Matel-Kaminska 1990, pages from the Crossref record of doi 10.4171/zaa/377.
- Gibbons–Solodukhin, arXiv:hep-th/0703098v3.
- Wang, arXiv:1904.01034v2, Eq. (79) and the electromagnetic identities.
- Khetrapal–Surya, arXiv:1212.0629.
- Berthiere–Gibbons–Solodukhin, arXiv:1507.03619.
- Choquet-Bruhat–Chruściel–Martín-García, arXiv:0905.2133.
- Pellegrin, Zenodo 22051159, including the ancillary correction scripts. Those scripts were inspected, not rerun as the authority for the coefficient.
- Abdel-Sattar, Zenodo 25609057.
- Physics-commons issue 706.
- Blueprint page `CausalOrderWeylDeformation4D`.
- arXiv API queries for causal-diamond volume and flatness, and for causal-diamond volume and the Weyl tensor.
- Pellegrin, Zenodo 25229320 and 25228661, index pages with extracted text.
- Milson–Coley–Pravda–Pravdová, arXiv:gr-qc/0401010; Coley–Milson–Pravda–Pravdová, arXiv:gr-qc/0401008 and arXiv:0710.1598; Ortaggio–Pravda–Pravdová, Class. Quantum Grav. review of 2013; Reall, arXiv:1105.4057. Searched for a statement that alignment of every null direction forces the Weyl tensor to vanish.
- Web searches for a causal-diamond or Alexandrov-interval volume rigidity theorem, and for the general-dimension Weyl-squared coefficient.
