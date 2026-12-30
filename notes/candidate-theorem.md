# Candidate theorem

Status: **frozen.** 29 December 2026.

The prior-art record is `notes/prior-art.md`. The geometric argument that
motivates the algebraic core is `notes/diamond-rigidity.md`. The English
statement below is identical to the content of `Challenge.lean`.

Mathlib has no Lorentzian manifold library sufficient for causal diamonds.
The frozen theorem is therefore the algebraic core of diamond-volume
rigidity: the Ricci step, the restriction of a vanishing vacuum quartic
to the null cone, and the null lemma for algebraic Weyl tensors.

## Frozen statement

Let \(W\) be a finite-dimensional real inner product space, and let
\(d=\dim(\mathbb{R}\times W)\). Minkowski space is \(\mathbb{R}\times W\)
with the Lorentz form
\(g\bigl((s,x),(t,y)\bigr)=-st+\langle x,y\rangle\).

An algebraic Weyl tensor is a quadrilinear form \(C\) with the pair
symmetries of a curvature tensor, the first Bianchi identity, and
vanishing Lorentz trace. Write
\(C^2=C_{abcd}C^{abcd}\),
\(K(v)=C_{vbcd}C_v{}^{bcd}\) and
\(E(v)=C_{avbv}C^{a}{}_{v}{}^{b}{}_{v}\).

(a) Let \(\mathrm{Ric}\) be a symmetric bilinear form, and write \(R\) for
its Lorentz trace. Let \(p,q\in\mathbb{R}\) with \(q\neq 0\) and
\(q\neq pd\). If \(pR+q\,\mathrm{Ric}(u,u)=0\) for every unit timelike
\(u\), then \(\mathrm{Ric}=0\).

(b) Let \(a,b,c\in\mathbb{R}\) with \(c\neq 0\), and let \(C\) be an
algebraic Weyl tensor. If \(a\,C^2+b\,K(u)+c\,E(u)=0\) for every unit
timelike \(u\), then \(E(k)=0\) for every null vector \(k\). In that case
\(C(k,x,k,y)=0\) for every null \(k\) and all \(x,y\) orthogonal to
\(k\).

(c) If \(d\ge 4\) and \(C\) is an algebraic Weyl tensor with
\(C(k,x,k,y)=0\) for every null \(k\) and all \(x,y\) orthogonal to
\(k\), then \(C=0\).

## Geometric reading

On a smooth Lorentzian manifold these three steps are the algebraic
content of the working geometric theorem in `notes/diamond-rigidity.md`:
vanishing of the order-\(\tau^2\) diamond-volume coefficient for every
axis forces Ricci-flatness, and vanishing of the vacuum order-\(\tau^4\)
coefficient for every axis forces the Weyl tensor to vanish. The geometric
theorem itself is not the frozen statement.
