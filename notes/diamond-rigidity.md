# Diamond rigidity

Status: **proof note, 29 December 2026.** Geometric motivation for the
frozen algebraic core in `notes/candidate-theorem.md`. The geometric
theorem itself is not the frozen statement.
The computations quoted below are checked by `scripts/check_diamond_volume.py`.

## 1. Statement

Conventions: signature \((-,+,\dots,+)\), dimension \(d \ge 2\), smooth
metric. For \(m \in M\), a unit timelike \(u \in T_mM\) and small
\(\tau > 0\), put \(p = \exp_m(-\tau u/2)\), \(q = \exp_m(\tau u/2)\) and

\[ D(m,u,\tau) = I^+(p) \cap I^-(q), \]

with futures and pasts taken inside a convex normal neighbourhood of \(m\)
and time orientation given by \(u\). Section 2 shows that the set is the
same for every such neighbourhood once \(\tau\) is small. The Minkowski
diamond of duration \(\tau\) has volume \(\omega_d \tau^d\), where

\[ \omega_d = \frac{\operatorname{vol}(B^{d-1})}{d\, 2^{d-1}}, \qquad
   \omega_2 = \tfrac12,\quad \omega_4 = \tfrac{\pi}{24}. \]

**Working theorem.** Let \((M,g)\) be a smooth Lorentzian manifold of
dimension \(d \ge 2\).

(a) \(\operatorname{Ric} = 0\) if and only if
\(\operatorname{Vol} D(m,u,\tau) = \omega_d \tau^d (1 + o(\tau^2))\) as
\(\tau \to 0\), for every \(m\) and every unit timelike \(u\) at \(m\).

(b) \(g\) is flat if and only if
\(\operatorname{Vol} D(m,u,\tau) = \omega_d \tau^d (1 + o(\tau^4))\) as
\(\tau \to 0\), for every \(m\) and every unit timelike \(u\) at \(m\).
In that case \(\operatorname{Vol} D(m,u,\tau) = \omega_d \tau^d\) for all
small \(\tau\).

The rate of convergence may depend on \((m,u)\).

## 2. Smooth dependence of the volume

### 2.1 Convex normal neighbourhoods

A convex normal neighbourhood is an open set that is a normal neighbourhood
of each of its points. Every point of a semi-Riemannian manifold has one
(O'Neill, *Semi-Riemannian Geometry*, 1983, p. 130). Inside such a
neighbourhood \(N\), any two points are joined by a unique geodesic segment
lying in \(N\), and the points of \(N\) reached from \(p \in N\) by a
timelike curve contained in \(N\) are exactly the points
\(\exp_p(v)\) with \(v\) future timelike (Beem, Ehrlich and Easley,
*Global Lorentzian Geometry*, 2nd ed., 1996).

The Lorentzian distance \(d(x,y)\) is the supremum of the lengths of
future causal curves from \(x\) to \(y\), and \(0\) if \(y\) lies outside
the causal future of \(x\). It satisfies the reverse triangle inequality:
if \(x \le y \le z\), then
\(d(x,y) + d(y,z) \le d(x,z)\) (Minguzzi, Living Rev. Relativ. 22 (2019),
Theorem 2.32). Inside \(N\), if \(y \in I^+(x)\), the distance
\(d(x,y)\) equals the length of the unique geodesic from \(x\) to \(y\).

The world function is
\(\Omega(x,y) = \tfrac12 g(\exp_x^{-1} y, \exp_x^{-1} y)\). It is smooth
on \(N \times N\). If \(y \in I^+(x)\), then
\(\Omega(x,y) = -\tfrac12 d(x,y)^2\).

For small \(\tau\) the diamond computed inside \(N\) agrees with the
diamond computed in \(M\). Indeed, in normal coordinates at \(m\) the
metric is \(C^0\)-close to the Minkowski metric on a ball of radius
\(2\tau\), and a future causal curve starting at \(p\) stays inside that
ball until its coordinate time has increased by \(O(\tau)\). The tips lie
at coordinate distance \(\tau/2\) from \(m\), so every causal curve
joining two points of the local diamond stays in \(N\).

### 2.2 Rescaling

Fix normal coordinates at \(m\) with \(u = \partial_0\). For \(\tau > 0\)
small, let \(g_\tau\) be the metric whose components in the coordinate
\(y\) are \(g_{ij}(\tau y)\). The map \(y \mapsto \tau y\) sends the
\(g_\tau\)-diamond with tips \(\mp u/2\) onto \(D(m,u,\tau)\), and

\[ \operatorname{Vol}_g D(m,u,\tau) = \tau^d\, F(g_\tau), \]

where \(F(h)\) is the \(h\)-volume of the \(h\)-diamond with those tips.
The components of \(g_\tau\) are smooth in \((\tau, y)\) on a fixed ball,
and \(g_0 = \eta\).

### 2.3 The diamond as a sublevel set

Let \(h\) be a metric \(C^2\)-close to \(\eta\) on a ball containing the
Minkowski diamond of duration \(1\). Write \(\Omega_p\) and \(\Omega_q\)
for the world functions of the tips \(p = -u/2\) and \(q = u/2\), and
put \(T = \Omega_q - \Omega_p\). For \(\eta\), one has \(T = t\), the
time coordinate.

The set \(I^+(p)\) is the image under \(\exp_p\) of the future timelike
cone. The same holds for \(I^-(q)\).

**Claim.** \(I^+(p) \cap \{T < 0\} \subset I^-(q)\), and
\(I^-(q) \cap \{T > 0\} \subset I^+(p)\).

Take \(x \in I^+(p)\) with \(T(x) < 0\). Then
\(\Omega_q(x) < \Omega_p(x) < 0\), so the unique geodesic from \(q\) to
\(x\) is timelike. The point \(x\) lies in \(I^-(q)\) or in \(I^+(q)\).
The second case is impossible: it would give \(p \ll q \ll x\), hence
\(d(p,x) \ge d(p,q) + d(q,x) > d(q,x)\) by the reverse triangle
inequality, and therefore \(\Omega_p(x) < \Omega_q(x)\), contradicting
\(T(x) < 0\). The other inclusion is symmetric.

The hypersurface \(\{T = 0\}\) is smooth near the closed diamond. For
\(\eta\), \(dT = dt\). The world functions depend continuously on the
metric in the \(C^1\) topology, so \(dT \ne 0\) on a neighbourhood of the
closed diamond for every metric \(C^1\)-close to \(\eta\). A smooth
hypersurface has measure zero. The boundary of the diamond lies on the
two null cones and on the tip set, and has measure zero as well.
Therefore, up to a null set,

\[ D = \bigl(I^+(p) \cap \{T < 0\}\bigr)
     \cup \bigl(I^-(q) \cap \{T > 0\}\bigr). \]

### 2.4 The volume as an integral

Choose an \(h\)-orthonormal frame at \(p\), depending smoothly on \(h\) in
the \(C^1\) topology, with first leg future timelike. A future timelike
vector at \(p\) has the form \(\lambda(1,w)\) with \(|w| < 1\) and
\(\lambda > 0\). Every point of \(I^+(p)\) is
\(\exp_p\bigl(\lambda(1,w)\bigr)\) for a unique such pair.

For \(\eta\), \(T\bigl(\exp_p \lambda(1,w)\bigr) = \lambda - \tfrac12\).
The compact ray set \(|w| \le 1\), \(0 \le \lambda \le 1\) contains the
closed diamond. The function \(\partial_\lambda T\) equals \(1\) on this
set for \(\eta\), and \(T\) equals \(-\tfrac12\) at \(p\) and is positive
at \(\lambda = 1\). By continuity, there is a \(C^2\) neighbourhood
\(\mathcal{U}\) of \(\eta\) such that for every \(h \in \mathcal{U}\):

- the coordinate ball of radius \(2\) is a convex normal neighbourhood
  for \(h\), and it contains the ray set;
- \(\partial_\lambda T \ge \tfrac12\) on the ray set;
- each ray, including the null rays \(|w| = 1\), meets \(\{T = 0\}\) at
  exactly one parameter \(\Lambda(w)\).

The implicit function theorem gives that \(\Lambda\) is smooth in \(w\)
and in the coefficients of \(h\). The volume density in normal
coordinates at \(p\) is a smooth function \(\theta\), with
\(\theta(0) = 1\). The Jacobian of \((\lambda, w) \mapsto \lambda(1,w)\)
is \(\lambda^{d-1}\). Hence

\[ \operatorname{Vol}\bigl(I^+(p) \cap \{T < 0\}\bigr)
   = \int_{|w| \le 1} \int_0^{\Lambda(w)}
     \theta\bigl(\lambda(1,w)\bigr)\, \lambda^{d-1}\, d\lambda\, dw. \]

The substitution \(\lambda = s \Lambda(w)\) rewrites the integral over
the fixed domain \(|w| \le 1\), \(0 \le s \le 1\), with a smooth
integrand. The upper half, computed from \(q\), is the same. The sum of
the two integrals defines a functional \(\widetilde F\) on
\(\mathcal{U}\), smooth along every \(C^\infty\) family of metrics in
\(\mathcal{U}\), and equal to \(F\) on \(\mathcal{U}\). The construction
is unchanged by an \(h\)-isometry that fixes the two tips, so
\(\widetilde F\) is invariant under the stabilizer of \(u\) in the
Lorentz group of \(\eta\).

For small \(\tau\), the rescaled metric \(g_\tau\) lies in
\(\mathcal{U}\), and
\(\operatorname{Vol} D(m,u,\tau) = \tau^d\, \widetilde F(g_\tau)\).

### 2.5 Taylor expansion

In normal coordinates the metric has the expansion

\[ g_{ij}(x) = \eta_{ij} + \tfrac13 R_{i\alpha\beta j}(m)\, x^\alpha x^\beta
   + \tfrac16 \nabla_\gamma R_{i\alpha\beta j}(m)\, x^\gamma x^\alpha x^\beta
   + O(|x|^4), \]

in which the order-\(|x|^4\) coefficient is a universal polynomial in
\(\nabla\nabla\mathrm{Riem}(m)\) and \(\mathrm{Riem}(m) \otimes
\mathrm{Riem}(m)\) (Müller, Schubert and van de Ven, Gen. Relativ.
Gravit. 31 (1999), 1759–1768, equation (6); the overall sign depends on
the curvature convention). Consequently

\[ g_\tau = \eta + \tau^2 h_2 + \tau^3 h_3 + \tau^4 h_4
   + \tau^5 \rho_\tau, \]

where \(\rho\) is smooth in \((\tau, y)\), \(h_2\) is linear in
\(\mathrm{Riem}(m)\), \(h_3\) is linear in \(\nabla\mathrm{Riem}(m)\),
and \(h_4\) is linear in \(\nabla\nabla\mathrm{Riem}(m)\) plus a
quadratic term in \(\mathrm{Riem}(m)\).

Apply the smoothness of \(\widetilde F\) to the family
\(\eta + t_2 h_2 + t_3 h_3 + t_4 h_4 + s \rho_\sigma\). Substituting
\(t_k = \tau^k\), \(s = \tau^5\) and \(\sigma = \tau\) gives

\[ \frac{\operatorname{Vol} D(m,u,\tau)}{\omega_d \tau^d}
   = 1 + a_2 \tau^2 + a_3 \tau^3 + a_4 \tau^4 + O(\tau^5), \]

\[ \omega_d a_2 = D\widetilde F(\eta)[h_2], \qquad
   \omega_d a_3 = D\widetilde F(\eta)[h_3], \]

\[ \omega_d a_4 = D\widetilde F(\eta)[h_4]
      + \tfrac12 D^2\widetilde F(\eta)[h_2,h_2]. \]

## 3. The coefficients are orthogonal invariants

The stabilizer of \(u\) in \(\mathrm{O}(1,d-1)\) is
\(\mathrm{O}(d-1)\), acting on \(u^\perp\). Each coefficient \(a_k\) is
unchanged by this action, because an isometry fixing \(m\) and \(u\)
maps the diamond to itself.

By the first fundamental theorem, a polynomial on several copies of
\(\mathbb{R}^{d-1}\) that is invariant under \(\mathrm{O}(d-1)\) is a
polynomial in the scalar products (Kraft and Procesi, *Classical
Invariant Theory, a Primer*, §10.2). Polarization gives the multilinear
form: a multilinear invariant of the orthogonal group is a linear
combination of complete contractions (Procesi, Adv. Math. 19 (1976),
306–381, §7, first fundamental theorem). The spatial scalar product is
\(g + u^\flat \otimes u^\flat\). Therefore each \(a_k\) is a linear
combination, with coefficients depending only on \(d\), of complete
contractions of the curvature tensors appearing in \(h_2,h_3,h_4\) with
copies of \(g\) and of \(u\).

**Odd coefficients.** The diamond \(D(m,u,\tau)\) equals
\(D(m,-u,\tau)\): replacing \(u\) by \(-u\) exchanges the tips and
reverses the time orientation, and the intersection
\(I^+(p) \cap I^-(q)\) is unchanged. So \(a_k(m,-u) = a_k(m,u)\).

A covariant derivative \(\nabla^r \mathrm{Riem}\) has \(4+r\) indices and
scaling weight \(2+r\). A product of such factors with total weight
\(k\) therefore has total index count congruent to \(k\) modulo \(2\).
A complete contraction of an odd number of indices with \(g\) and \(u\)
uses an odd number of copies of \(u\), and changes sign under
\(u \mapsto -u\). Every odd coefficient therefore vanishes. In
particular \(a_3 = 0\), and the expansion is

\[ \frac{\operatorname{Vol} D(m,u,\tau)}{\omega_d \tau^d}
   = 1 + a_2 \tau^2 + a_4 \tau^4 + O(\tau^5). \]

## 4. Order \(\tau^2\)

The complete contractions of one Riemann tensor with \(g\) and \(u\) are
\(R\) and \(\operatorname{Ric}(u,u)\). So

\[ a_2 = p\, R + q \operatorname{Ric}(u,u). \]

Two model spaces of radius \(1\) fix the constants. Write
\(m = d-2\) and \(\Omega_{d-2}\) for the area of the unit sphere in
\(\mathbb{R}^{d-1}\). The Minkowski diamond of duration \(\tau\) has
volume \(\Omega_{d-2}\, 2\, d^{-1}(d-1)^{-1} (\tau/2)^d\), which equals
\(\omega_d \tau^d\).

**Einstein static universe** \(\mathbb{R} \times S^{d-1}\). The metric is
\(-dt^2 + d\chi^2 + \sin^2\chi\, d\Omega^2\), the scalar curvature is
\((d-1)(d-2)\), and \(\operatorname{Ric}(\partial_t,\partial_t) = 0\).
Radial null geodesics satisfy \(d\chi/dt = \pm 1\), so the diamond with
tips at \(t = \pm \tau/2\) has volume

\[ 2\Omega_{d-2} \int_0^{\tau/2}\! dt
   \int_0^{\tau/2 - t} \sin^{d-2}\chi\, d\chi. \]

Write \(m = d-2\). The expansion
\(\sin^m \chi = \chi^m\bigl(1 - m\chi^2/6 + O(\chi^4)\bigr)\) and the
elementary integrals of \((\tau/2 - t)^{m+1}\) and
\((\tau/2 - t)^{m+3}\) give the relative correction
\(-m(m+1)(m+2)\tau^2 / \bigl(24(m+3)(m+4)\bigr)\), hence

\[ a_2 = -\frac{d(d-1)(d-2)}{24(d+1)(d+2)}. \]

**de Sitter space.** In conformal time,
\(ds^2 = \cos^{-2}\eta\,(-d\eta^2 + d\chi^2 + \sin^2\chi\, d\Omega^2)\),
with scalar curvature \(d(d-1)\) and
\(\operatorname{Ric}(u,u) = -(d-1)\) for the unit static observer. Null
curves still satisfy \(d\chi = \pm d\eta\), and the volume element
carries the factor \(\cos^{-d}\eta\). The conformal half-duration is the
Gudermannian \(\operatorname{gd}(\tau/2) = \tau/2 - \tau^3/48 + O(\tau^5)\).
Write \(N\) for the conformal duration and \(m = d-2\). Expanding
\(\cos^{-d}\eta = 1 + (d/2)\eta^2 + O(\eta^4)\) and
\(\sin^m\chi = \chi^m(1 - m\chi^2/6 + O(\chi^4))\), the relative
correction at conformal duration \(N = 2\) is \((4-m^2)/(6(m+4))\).
The coefficient of \(N^2\) is one quarter of that number. Passing from
conformal duration \(N = \tau - \tau^3/24 + O(\tau^5)\) to proper
duration multiplies the flat volume by
\(1 - d\tau^2/24 + O(\tau^4)\). The two contributions give

\[ a_2 = -\frac{d(d-1)}{12(d+2)}. \]

Solving the two linear equations yields

\[ p = -\frac{d}{24(d+1)(d+2)}, \qquad q = \frac{d}{24(d+1)}, \qquad
   q - p\,d = \frac{d}{12(d+2)}. \]

These are the constants of Gibbons and Solodukhin, Eq. (73). In
dimension \(2\), \(\operatorname{Ric} = (R/2)g\), the two invariants are
proportional, and \(a_2 = -R/48\). The Einstein static formula is read
as \(0\) in dimension \(2\), where \(\mathbb{R} \times S^1\) is flat; de
Sitter space alone fixes the constant.

**Ricci step.** If \(a_2 = 0\) for every unit timelike \(u\) at \(m\),
then \(q \operatorname{Ric}(v,v) = p R\, g(v,v)\) on the open cone of
timelike vectors, hence for all \(v\). So
\(q \operatorname{Ric} = p R\, g\). The trace gives \((q - pd) R = 0\),
so \(R = 0\), and then \(\operatorname{Ric} = 0\) because \(q \ne 0\).

This proves (a): the converse direction is \(a_2 = 0\) and the remainder
\(O(\tau^4)\). The algebraic step is formalized in
`DiamondRigidity/Ricci.lean`.

## 5. Order \(\tau^4\) when \(\operatorname{Ric} = 0\) on \(M\)

The hypothesis of (b) and part (a) give \(\operatorname{Ric} = 0\) on
\(M\). The Riemann tensor equals the Weyl tensor \(C\). The contracted
Bianchi identity reads

\[ \nabla^a R_{abcd} = \nabla_c \operatorname{Ric}_{bd}
   - \nabla_d \operatorname{Ric}_{bc}, \]

so every divergence of \(C\) vanishes, and every covariant derivative of
every trace of \(C\) vanishes.

### 5.1 The linear term in \(\nabla\nabla C\)

The part of \(a_4\) linear in \(\nabla\nabla C\) is a combination of
complete contractions of \(\nabla_e \nabla_f C_{abcd}\) with \(g\) and
\(u\). There are three cases.

- The derivative indices are contracted with each other. The contraction
  is a combination of \(\Box R\) and \(\Box\operatorname{Ric}(u,u)\),
  both zero on a neighbourhood of \(m\).
- At least one derivative index is contracted with an index of \(C\).
  The contraction is a contraction of \(\nabla\nabla(\operatorname{div} C)\),
  up to a commutator of covariant derivatives. The commutator is
  quadratic in \(C\). The differentiated Bianchi identity makes the
  remaining term vanish on a neighbourhood of \(m\).
- Both derivative indices are contracted with \(u\). The contraction is
  a second directional derivative of a complete contraction of \(C\),
  hence of \(R\) or \(\operatorname{Ric}(u,u)\), both identically zero
  nearby.

The linear contribution of \(\nabla\nabla C\) therefore vanishes. The
coefficient \(a_4\) is a quadratic \(\mathrm{O}(d-1)\)-invariant of
\(C(m)\).

### 5.2 Quadratic invariants

Fix the rest frame of a unit timelike \(u\). Write
\(E_{ij} = C_{0i0j}\), \(H_{ijk} = C_{0ijk}\) and
\(S_{ijkl} = C_{ijkl}\), and write \(|E|^2\), \(|H|^2\), \(|S|^2\) for
the sums of squares of these components. The pair symmetries and the
four slots of \(C\) give

\[ C^2 = 4|E|^2 - 4|H|^2 + |S|^2, \qquad
   K(u) = |H|^2 - 2|E|^2, \qquad
   E(u) = |E|^2. \]

Equivalently, \(|H|^2 = K(u) + 2E(u)\) and
\(|S|^2 = C^2 + 4K(u) + 4E(u)\).

The tensor \(E\) is symmetric and traceless, \(H\) is antisymmetric in
its last two indices and satisfies
\(H_{ijk} + H_{jki} + H_{kij} = 0\), and \(S\) is an algebraic curvature
tensor on \(u^\perp\) whose Ricci tensor equals \(E\). These data
determine \(C\).

Every complete contraction of two copies of \(C\) with the spatial
metric is a complete contraction of \(E\), \(H\) and \(S\). The
possible pairings reduce as follows.

- A contraction of \(E_{ij}E_{kl}\) is a multiple of \(|E|^2\), because
  \(E\) is traceless.
- A contraction of \(H_{ijk}H_{abc}\) pairs all six indices. The cyclic
  identity and the antisymmetry reduce every such pairing to a multiple
  of \(|H|^2\): contracting the cyclic identity with \(H_{ijk}\) gives
  \(|H|^2 + H_{ijk}H_{jki} + H_{ijk}H_{kij} = 0\), and the two cyclic
  sums agree by relabelling, so each equals \(-\tfrac12 |H|^2\).
- A contraction of two curvature tensors with the metric reduces to a
  multiple of the squared norm. Write
  \(\alpha = R_{abcd}R^{abcd}\), \(\beta = R_{abcd}R^{acbd}\) and
  \(\gamma = R_{abcd}R^{adbc}\). Renaming \(c \leftrightarrow d\) in
  \(\beta\) and using antisymmetry gives \(\beta = -\gamma\). The
  Bianchi identity rearranges to
  \(R_{acbd} = R_{abcd} + R_{adbc}\), and contracting with
  \(R^{abcd}\) gives \(\beta = \alpha + \gamma\). Hence
  \(\beta = \alpha/2\) and \(\gamma = -\alpha/2\). The same reduction
  applies to \(S\) and to its trace-free Weyl part, which have the
  same pair symmetries and the same Bianchi identity.
- A contraction of \(E\) with \(H\), or of \(H\) with \(S\), has an odd
  number of indices and vanishes. A contraction of \(E_{ij}\) with
  \(S_{klrs}\) pairs the two indices of \(E\) with \(S\) and pairs the
  remaining two indices of \(S\), producing a trace of \(S\), hence a
  component of \(E\). The cross term is a multiple of \(|E|^2\).

Every even quadratic invariant is therefore a combination of
\(|E|^2\), \(|H|^2\) and \(|S|^2\), and hence of \(C^2\), \(K(u)\) and
\(E(u)\). There are constants \(a,b,c\), depending only on \(d\), with

\[ a_4(m,u) = a\, C^2 + b\, K(u) + c\, E(u). \]

In dimension \(4\) the spatial curvature tensor in dimension \(3\) is
determined by \(E\), and the three functions are linearly dependent;
the same argument gives a combination of \(C^2\) and \(E(u)\).

In the rest frame one also has
\(H^2 = K(u) + 2E(u)\) and \(D^2 = C^2 + 4K(u) + 4E(u)\) for the
squared norms of the magnetic and spatial blocks, which is the form
checked by the script.

## 6. The plane wave fixes \(c\)

Take \(ds^2 = -du\,dw + |dx|^2 + (x^{\mathsf T} A x)\, du^2\) with
\(x \in \mathbb{R}^{n}\), \(n = d-2\), and \(\operatorname{tr} A = 0\).
The determinant of the metric is \(-1/4\), so \(\sqrt{|g|} = 1/2\). The
nonzero Christoffel symbols are
\(\Gamma^w_{ui} = -2(Ax)_i\) and \(\Gamma^i_{uu} = -(Ax)_i\). The
coordinate \(u\) is affine along geodesics, and the spatial equation is
\(x'' = Ax\).

The spacetime is Ricci-flat. With \(\ell = du\), the Weyl tensor is

\[ C_{abcd} = -\bigl(\ell_a\ell_c A_{bd} - \ell_a\ell_d A_{bc}
   - \ell_b\ell_c A_{ad} + \ell_b\ell_d A_{ac}\bigr), \qquad
   A_{ab}\ell^b = 0,\quad \ell_a\ell^a = 0. \]

Every term of \(C^2\) and of \(K(u)\) contains \(\ell_a \ell^a\) or
\(A_{ab}\ell^b\), so \(C^2 = 0\) and \(K \equiv 0\), and
\(E(u) = (\ell\cdot u)^4 \operatorname{tr}(A^2)\). For the axis observer,
\(\ell \cdot u = 1\).

Diagonalize \(A\), with eigenvalues \(a_i = k_i^2\), allowing \(k_i\)
imaginary. The solution of \(x_i'' = a_i x_i\) with \(x_i(0) = 0\) is
\(x_i(s) = v_i S_i(s)\), where \(S_i(s) = \sinh(k_i s)/k_i\) for
\(a_i \ne 0\) and \(S_i(s) = s\) for \(a_i = 0\). Integrating the
geodesic equation for \(w\) gives, for a geodesic that starts on the
axis and has parameter length \(s\),

\[ \Delta w = \sum_i C_i(s)\, x_i(s)^2, \qquad
   C_i(s) = k_i \coth(k_i s), \]

on the null cone, with the usual limits \(C_i(s) = 1/s\) when
\(a_i = 0\) and \(C_i(s) = k_i \cot(k_i s)\) when \(a_i < 0\). The
identity behind the kernel is
\(S_i'(s)^2 - a_i S_i(s)^2 = 1\).

Work inside a convex normal neighbourhood of the axis point at
\(u = 0\), small enough that \(|k_i|s < \pi\) on every geodesic
segment in the neighbourhood. The explicit geodesic is then the unique
geodesic, and the world function is the one computed from it. A point
at parameter distance \(s > 0\) from an axis point \(p\) lies in
\(I^+(p)\) exactly when \(\Delta w > \sum_i C_i(s) x_i^2\).

Place the tips at \(u = \mp l\), \(w = \mp l\), so \(\tau = 2l\), and
take \(l\) small enough that the diamond lies in the neighbourhood. At
fixed \(u \in (-l,l)\), the section of the diamond is the set of
\((w,x)\) with

\[ w + l > \sum_i C_i(l+u)\, x_i^2, \qquad
   l - w > \sum_i C_i(l-u)\, x_i^2. \]

The length of the \(w\)-interval is \(2l - \sum_i c_i(u) x_i^2\), where
\(c_i(u) = C_i(l+u) + C_i(l-u)\), on the ellipsoid
\(\sum_i c_i(u) x_i^2 < 2l\). Integrating the ellipsoid and using
\(\sqrt{|g|} = 1/2\) gives

\[ \operatorname{Vol} = \frac{\operatorname{vol}(B^n)}{n+2}\,(2l)^{1+n/2}
   \int_{-l}^{l} \frac{du}{\sqrt{\prod_i c_i(u)}}. \]

For \(A = 0\), \(c_i(u) = 2l/(l^2 - u^2)\), and the integral equals
\(\omega_d \tau^d\).

The expansion
\(k\coth(ks) = s^{-1}\bigl(1 + a s^2/3 - a^2 s^4/45 + \cdots\bigr)\)
and \(P = l^2 - u^2\) give

\[ \frac{1}{\sqrt{\prod_i c_i}} = \Bigl(\frac{P}{2l}\Bigr)^{n/2}
   \Bigl(1 + \operatorname{tr}(A^2)\Bigl[\frac{2 l^2 P}{45}
   - \frac{P^2}{180}\Bigr] + \cdots\Bigr). \]

The averages of \(P\) and \(P^2\) against the weight \(P^{n/2}\) on
\([-l,l]\) are
\(\langle P\rangle = l^2(n+2)/(n+3)\) and
\(\langle P^2\rangle = l^4 (n+2)(n+4)/((n+3)(n+5))\). Therefore

\[ \frac{\operatorname{Vol}}{\omega_d\tau^d} - 1
   = \operatorname{tr}(A^2)\, l^4\, \frac{(n+2)(7n+36)}{180(n+3)(n+5)}
     + \cdots . \]

Since \(\tau = 2l\) and \(E(u) = \operatorname{tr}(A^2)\),

\[ c = c_d = \frac{d(7d+22)}{2880\,(d+1)(d+3)} > 0, \qquad
   c_4 = \tfrac{1}{504}. \]

## 7. Restriction to the null cone

Suppose \(a_4(m,u) = 0\) for every unit timelike \(u\). The quartic form

\[ Q(v) = a\, C^2\, g(v,v)^2 - b\, K(v)\, g(v,v) + c\, E(v) \]

equals \(a_4\) on unit timelike vectors, vanishes on the open timelike
cone by homogeneity, and therefore vanishes identically. On a null
vector \(k\) this reads \(c\, E(k) = 0\), so \(E(k) = 0\).

The tensor \(S_{ab} = C_{akbk}\) is symmetric with \(S_{ab}k^b = 0\). In
a frame \((k, n, e_1, \dots, e_{d-2})\) with \(e_i\) orthonormal and
orthogonal to \(k\) and \(n\),

\[ E(k) = S_{ab}S^{ab} = \sum_{i,j} C(e_i, k, e_j, k)^2 . \]

So \(C(k,x,k,y) = 0\) for every null \(k\) and all \(x, y \perp k\).

## 8. Null lemma

**Lemma.** Let \(d \ge 4\) and let \(C\) be an algebraic Weyl tensor with
\(C(k,x,k,y) = 0\) for every null \(k\) and all \(x,y \perp k\). Then
\(C = 0\).

Proof. Fix a unit timelike \(u\) and write \(\mathcal{E}(x,y) = C(u,x,u,y)\),
\(H(x,y,z) = C(u,x,y,z)\) for spatial arguments. For a unit spatial
\(n\) and spatial \(x, y \perp n\), the vectors \(k = u \pm n\) are
null, and \(x,y \perp k\). Expanding the hypothesis for both signs gives

\[ \mathcal{E}(x,y) + C(n,x,n,y) = 0, \qquad H(x,n,y) + H(y,n,x) = 0. \]

The trace condition \(\sum_\mu C^\mu{}_{x\mu x} = 0\) reads
\(\sum_k C(e_k,x,e_k,x) = \mathcal{E}(x,x)\) on a spatial orthonormal frame with
\(e_1 = x\). The term \(k = 1\) vanishes, and each of the other \(d-2\)
terms equals \(-\mathcal{E}(x,x)\). So \((d-1)\mathcal{E}(x,x) = 0\), and \(\mathcal{E} = 0\).

Then \(C(n,x,n,x) = 0\) for orthonormal spatial \(n, x\). The spatial
block of \(C\) is an algebraic curvature tensor with vanishing sectional
curvatures, so it vanishes.

The tensor \(H\) is antisymmetric in its last two arguments. The second
relation with \(x = y\) gives \(H(x,n,x) = 0\). For orthonormal spatial
\(n, z\), the vectors
\(x' = (n-z)/\sqrt2\) and \(n' = (n+z)/\sqrt2\) are orthonormal.
Antisymmetry in the last two arguments gives
\(H(n-z, n+z, n-z) = -2H(n,n,z) + 2H(z,n,z)\), and \(H(z,n,z) = 0\)
because \(z \perp n\). So \(H(x',n',x') = 0\) forces \(H(n,n,z) = 0\).
On an orthonormal triple, \(H(x,n,y) = -H(y,n,x)\) and
\(H(x,n,y) = -H(x,y,n)\), so \(H\) is totally antisymmetric. The cyclic
identity gives \(3H(x,n,y) = 0\). So \(H = 0\).

All components of \(C\) vanish in the rest frame of \(u\).

In the language of Coley, Milson, Pravda and Pravdová, the hypothesis
says that every null direction is a Weyl aligned null direction. The
proof above does not use that classification.

## 9. Conclusion

Assume the hypothesis of (b). By (a), \(\operatorname{Ric} = 0\) on
\(M\). In dimension \(2\) and \(3\), Ricci-flatness is flatness. In
dimension \(d \ge 4\), sections 5 to 8 give \(C = 0\) at every point, so
\(g\) is flat. Conversely, a flat metric is \(\eta\) in normal
coordinates on a convex normal neighbourhood, so small diamonds have
exactly the Minkowski volume.

The proof uses three numbers, \(q \ne 0\), \(q - pd \ne 0\) and
\(c_d \ne 0\). It does not use the constants \(a\) and \(b\).

## 10. Checks

Checked by `scripts/check_diamond_volume.py` on 27 December 2026:

- the Einstein static and de Sitter values of \(a_2\), exact series,
  \(d = 2, \dots, 8\);
- \(c_d\) from the plane-wave integral, exact series in
  \(d = 4, \dots, 8\), and by quadrature without a series in \(A\) in
  \(d = 4, 5, 6\);
- the identities \(H^2 = K + 2E\), \(D^2 = C^2 + 4K + 4E\) on random
  Weyl tensors and boosted axes, \(d = 4, 5, 6\);
- \(C^2 = 0\), \(K = 0\), \(E = \operatorname{tr}(A^2)\) for the plane
  wave, \(d = 4, 5, 6\);
- \(E(k) = \sum C(e_i,k,e_j,k)^2\) on null vectors, \(d = 4, 5, 6\);
- the null lemma as a rank statement: the null constraints have full rank
  \(10\), \(35\), \(84\) on the Weyl space in \(d = 4, 5, 6\).

Additional checks on the same date, recorded here:

- the general-\(d\) expansions of the two model volumes reproduce the
  displayed formulae for \(a_2\);
- the averages \(\langle P\rangle\) and \(\langle P^2\rangle\) and the
  passage from the plane-wave integral to \(c_d\);
- the plane-wave Christoffel symbols in dimension \(4\), and the kernel
  \(k\coth(ks)\) from the geodesic equation;
- the magnetic contractions
  \(H_{ijk}H_{jki} = H_{ijk}H_{kij} = -\tfrac12 |H|^2\), dimensions
  \(4\) to \(7\);
- the Weyl contractions
  \(C_{abcd}C^{acbd} = \tfrac12 C^2\) and
  \(C_{abcd}C^{adbc} = -\tfrac12 C^2\), dimensions \(4\) to \(6\);
- in dimension \(4\), every complete contraction of two Weyl tensors
  with \(g\) and \(u\) lies in the span of \(C^2\), \(K(u)\) and
  \(E(u)\).

Comparison with the literature, on the plane wave only. Wang's Eq. (79)
has the form \(\delta V = \Omega_{d-2}\, l^{d+4}\, N /
\bigl(90(d-1)(d+1)(d+2)(d+3)(d+4)\bigr)\) with a numerator \(N\) quadratic
in \(E\), \(H\), \(D\), and \(V_{\mathrm{flat}} = 2\Omega_{d-2} l^d /
(d(d-1))\). With
\(E^2 = \operatorname{tr}A^2\), \(H^2 = 2E^2\), \(D^2 = 4E^2\), the
corrected numerator of Pellegrin gives
\(7d^3 + 64d^2 + 188d + 176 = (d+2)(d+4)(7d+22)\), which reproduces
\(c_d\) in every dimension. The printed numerator of Wang's Eq. (79) gives
\(7d^3 + 70d^2 + 236d + 240\), which differs.

## 11. Remaining before a freeze

The geometric proof above is written for every \(d \ge 2\). Two decisions
remain outside the proof.

- The formal statement has to be chosen. Mathlib has no Lorentzian
  manifold library, so a Lean statement of the geometric theorem would
  need its own definitions. The algebraic core — the Ricci step, the
  restriction to the null cone and the null lemma — is within reach of
  the library. The rule that the English theorem,
  `notes/candidate-theorem.md` and `Challenge.lean` have identical
  content then decides what the frozen theorem is.
- `notes/prior-art.md` still records the literature gaps: MathSciNet and
  zbMATH were not consulted, and an explicit statement of the null lemma
  was not located in the alignment papers. The proof does not depend on
  that statement.

A de Sitter and anti-de Sitter version looks reachable by the same
method. It is outside the working theorem.
