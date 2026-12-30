#!/usr/bin/env python3
"""Checks for causal-diamond volume rigidity.

Conventions: signature (-,+,...,+), spacetime dimension d, proper duration
tau between the tips of the diamond, unit timelike axis u with g(u,u) = -1.
The relative volume is

    V / V_flat = 1 + a_2 tau^2 + a_4 tau^4 + ...

The rigidity argument in notes/diamond-rigidity.md needs three numbers and
two pieces of linear algebra. This script checks each of them.

1. a_2 = p R + q Ric(u,u). The constants p, q are recomputed from the
   Einstein static universe and de Sitter space (exact series).
2. In vacuum a_4 = a C^2 + b K(u) + c E(u), where
       C^2  = C_abcd C^abcd,
       K(u) = C_ubcd C_u^bcd,
       E(u) = C_aubu C^a_u^b_u.
   The constant c is recomputed from the exact diamond volume of a vacuum
   plane wave, for which C^2 = 0 and K = 0. Closed form:
       c_d = d (7 d + 22) / (2880 (d + 1) (d + 3)).
3. The identities H^2 = K + 2 E and D^2 = C^2 + 4 K + 4 E that convert the
   electric, magnetic and spatial norms of the Weyl tensor into C^2, K, E.
4. For a null vector k, E(k) is a sum of squares of the components
   C(k, e_i, k, e_j) on the screen space of k.
5. A Weyl tensor with C(k, x, k, y) = 0 for all null k and all x, y
   orthogonal to k is zero (rank test on the space of Weyl tensors).

Needs numpy, sympy and mpmath.
"""

import math

import mpmath as mp
import numpy as np
import sympy as sp


# ---------------------------------------------------------------------------
# 1. Order tau^2: Einstein static universe and de Sitter space
# ---------------------------------------------------------------------------

def _poly_series(expr, var, order):
    """Taylor polynomial of expr in var through var**order."""
    return sp.series(expr, var, 0, order + 1).removeO()


def einstein_static_ratio(d, order=2):
    """(V / V_flat - 1) / tau^2 at tau -> 0 for R x S^{d-1}, radius 1."""
    tau, t, chi = sp.symbols("tau t chi", positive=True)
    m = d - 2
    # sin(chi)^m = chi^m (sin(chi)/chi)^m, expanded to relative order chi^2.
    factor = _poly_series((sp.sin(chi) / chi) ** m, chi, order)
    inner = sp.integrate(sp.expand(chi ** m * factor), (chi, 0, tau / 2 - t))
    volume = 2 * sp.integrate(sp.expand(inner), (t, 0, tau / 2))
    flat = sp.Rational(2, d * (d - 1)) * (tau / 2) ** d
    ratio = sp.series(sp.simplify(volume / flat), tau, 0, order + 1).removeO()
    return sp.nsimplify(sp.expand(ratio).coeff(tau, 2))


def de_sitter_ratio(d, order=2):
    """(V / V_flat - 1) / tau^2 at tau -> 0 for de Sitter space, radius 1."""
    tau, eta, chi, big_n = sp.symbols("tau eta chi N", positive=True)
    m = d - 2
    factor = _poly_series((sp.sin(chi) / chi) ** m, chi, order)
    inner = sp.integrate(sp.expand(chi ** m * factor), (chi, 0, big_n / 2 - eta))
    weight = _poly_series(sp.cos(eta) ** (-d), eta, order)
    volume = 2 * sp.integrate(sp.expand(weight * inner), (eta, 0, big_n / 2))
    # Conformal half-duration N/2 = gd(tau/2), gd the Gudermannian.
    half = _poly_series(2 * sp.atan(sp.tanh(tau / 4)), tau, order + 1)
    volume = sp.expand(volume.subs(big_n, 2 * half))
    flat = sp.Rational(2, d * (d - 1)) * (tau / 2) ** d
    ratio = sp.series(sp.expand(volume / flat), tau, 0, order + 1).removeO()
    return sp.nsimplify(sp.expand(ratio).coeff(tau, 2))


def check_order_two():
    rows = []
    for d in range(2, 9):
        p = sp.Rational(-d, 24 * (d + 1) * (d + 2))
        q = sp.Rational(d, 24 * (d + 1))
        # Einstein static: R = (d-1)(d-2), Ric(u,u) = 0.
        # de Sitter: R = d(d-1), Ric(u,u) = -(d-1).
        esu_expected = p * (d - 1) * (d - 2)
        ds_expected = p * d * (d - 1) - q * (d - 1)
        if d == 2:
            esu = sp.Integer(0)  # R x S^1 is flat
        else:
            esu = einstein_static_ratio(d)
        ds = de_sitter_ratio(d)
        rows.append(
            {
                "d": d,
                "einstein_static": esu,
                "einstein_static_ok": sp.simplify(esu - esu_expected) == 0,
                "de_sitter": ds,
                "de_sitter_ok": sp.simplify(ds - ds_expected) == 0,
                "q": q,
                "q_minus_p_d": sp.simplify(q - p * d),
            }
        )
    return rows


# ---------------------------------------------------------------------------
# 2. Order tau^4 in vacuum: the plane wave
# ---------------------------------------------------------------------------

def plane_wave_constant(d):
    """Closed form of c_d, the coefficient of E(u) in a_4."""
    return sp.Rational(d * (7 * d + 22), 2880 * (d + 1) * (d + 3))


def plane_wave_series_constant(d):
    """c_d from the exact volume integral, expanded to second order in A.

    Metric: ds^2 = -du dw + |dx|^2 + (x^T A x) du^2, x in R^{d-2}, tr A = 0.
    With the tips on the axis at u = -l and u = l (tau = 2 l),

        V = omega_n / (n + 2) * (2 l)^{1 + n/2}
            * integral_{-l}^{l} du / sqrt(prod_i c_i(u)),
        c_i(u) = C_i(l + u) + C_i(l - u),  C_i(s) = k_i coth(k_i s),

    where n = d - 2 and k_i^2 are the eigenvalues of A. The axis observer
    has E(u) = tr(A^2).
    """
    n = d - 2
    u = sp.symbols("u", real=True)
    eps = sp.symbols("epsilon", positive=True)
    eigen = sp.symbols(f"a1:{n}", real=True) if n > 1 else ()
    eigen = list(eigen) + [-sum(eigen)]  # trace zero

    def kernel(a, s):
        # k coth(k s) with a = k^2, through order a^2.
        return 1 / s + a * s / 3 - a ** 2 * s ** 3 / 45

    ell = sp.Integer(1)
    log_product = 0
    for a in eigen:
        a = eps * a
        c = kernel(a, ell + u) + kernel(a, ell - u)
        c0 = 2 * ell / (ell ** 2 - u ** 2)
        log_product += sp.series(sp.log(sp.simplify(c / c0)), eps, 0, 3).removeO()
    correction = sp.series(sp.exp(-log_product / 2), eps, 0, 3).removeO()
    correction = sp.expand(correction)
    weight = (ell ** 2 - u ** 2) ** sp.Rational(n, 2)
    flat = sp.integrate(weight, (u, -1, 1))
    second = sp.integrate(sp.expand(weight * correction.coeff(eps, 2)), (u, -1, 1))
    first = sp.integrate(sp.expand(weight * correction.coeff(eps, 1)), (u, -1, 1))
    trace_square = sum(a ** 2 for a in eigen)
    # Relative correction is (second/flat) l^4 = (second/flat) tau^4 / 16.
    constant = sp.simplify(second / flat / trace_square / 16)
    return sp.simplify(first), constant


def plane_wave_numeric_constant(d, scale):
    """(V / V_flat - 1) / (tr(A^2) tau^4) by quadrature, no series in A."""
    mp.mp.dps = 40
    n = d - 2
    base = [mp.mpf(i + 1) for i in range(n - 1)]
    eigen = [scale * b for b in base] + [-scale * sum(base)]
    ell = mp.mpf(1) / 2

    def kernel(a, s):
        if a > 0:
            k = mp.sqrt(a)
            return k * mp.coth(k * s)
        k = mp.sqrt(-a)
        return k * mp.cot(k * s)

    def integrand(u):
        product = mp.mpf(1)
        for a in eigen:
            product *= kernel(a, ell + u) + kernel(a, ell - u)
        return 1 / mp.sqrt(product)

    def flat_integrand(u):
        return ((ell ** 2 - u ** 2) / (2 * ell)) ** (mp.mpf(n) / 2)

    curved = mp.quad(integrand, [-ell, 0, ell])
    flat = mp.quad(flat_integrand, [-ell, 0, ell])
    tau = 2 * ell
    trace_square = sum(a ** 2 for a in eigen)
    return (curved / flat - 1) / (trace_square * tau ** 4)


def check_plane_wave():
    rows = []
    for d in range(4, 9):
        first, constant = plane_wave_series_constant(d)
        rows.append(
            {
                "d": d,
                "first_order": first,
                "series": constant,
                "closed_form": plane_wave_constant(d),
                "ok": sp.simplify(constant - plane_wave_constant(d)) == 0,
            }
        )
    numeric = []
    for d in (4, 5, 6):
        for scale in (mp.mpf("0.02"), mp.mpf("0.01")):
            value = plane_wave_numeric_constant(d, scale)
            numeric.append((d, float(scale), float(value), float(plane_wave_constant(d))))
    return rows, numeric


# ---------------------------------------------------------------------------
# 3-5. Linear algebra of the Weyl tensor
# ---------------------------------------------------------------------------

def minkowski(d):
    eta = np.eye(d)
    eta[0, 0] = -1.0
    return eta


def random_weyl(d, rng):
    """Random algebraic Weyl tensor (all indices down) for the metric eta."""
    eta = minkowski(d)
    raw = rng.normal(size=(d, d, d, d))
    riem = raw - raw.transpose(1, 0, 2, 3)
    riem = riem - riem.transpose(0, 1, 3, 2)
    riem = riem + riem.transpose(2, 3, 0, 1)
    # Remove the totally antisymmetric part: first Bianchi identity.
    cyclic = (riem + riem.transpose(0, 2, 3, 1) + riem.transpose(0, 3, 1, 2)) / 3.0
    riem = riem - cyclic
    ric = np.einsum("cadb,cd->ab", riem, eta)
    scalar = float(np.einsum("ab,ab", eta, ric))
    kn = (
        np.einsum("ac,bd->abcd", eta, ric)
        - np.einsum("ad,bc->abcd", eta, ric)
        - np.einsum("bc,ad->abcd", eta, ric)
        + np.einsum("bd,ac->abcd", eta, ric)
    )
    gg = np.einsum("ac,bd->abcd", eta, eta) - np.einsum("ad,bc->abcd", eta, eta)
    return riem - kn / (d - 2) + scalar * gg / ((d - 1) * (d - 2))


def weyl_defects(weyl, eta):
    ric = np.einsum("cadb,cd->ab", weyl, eta)
    cyclic = weyl + weyl.transpose(0, 2, 3, 1) + weyl.transpose(0, 3, 1, 2)
    return float(np.max(np.abs(ric))), float(np.max(np.abs(cyclic)))


def raise_all(weyl, eta):
    return np.einsum("ai,bj,ck,dl,ijkl->abcd", eta, eta, eta, eta, weyl)


def invariants(weyl, eta, v):
    """C^2, K(v), E(v) for an arbitrary vector v (components up)."""
    up = raise_all(weyl, eta)
    c2 = float(np.einsum("abcd,abcd", weyl, up))
    left = np.einsum("abcd,a->bcd", weyl, v)
    left_up = np.einsum("abcd,a->bcd", up, eta @ v)
    k = float(np.einsum("bcd,bcd", left, left_up))
    s = np.einsum("abcd,b,d->ac", weyl, v, v)
    s_up = np.einsum("ai,cj,ij->ac", eta, eta, s)
    e = float(np.einsum("ac,ac", s, s_up))
    return c2, k, e


def frame_for(u, eta, rng):
    """Orthonormal frame with first leg u (unit timelike)."""
    d = len(u)
    legs = [u]
    while len(legs) < d:
        v = rng.normal(size=d)
        for i, leg in enumerate(legs):
            sign = -1.0 if i == 0 else 1.0
            v = v - sign * (v @ eta @ leg) * leg
        norm = v @ eta @ v
        if norm > 1e-8:
            legs.append(v / math.sqrt(norm))
    return np.stack(legs, axis=1)


def random_unit_timelike(d, rng):
    direction = rng.normal(size=d - 1)
    direction /= np.linalg.norm(direction)
    speed = rng.uniform(0.0, 0.8)
    gamma = 1.0 / math.sqrt(1.0 - speed * speed)
    u = np.zeros(d)
    u[0] = gamma
    u[1:] = gamma * speed * direction
    return u


def check_decomposition(d, rng, trials=6):
    """H^2 = K + 2E and D^2 = C^2 + 4K + 4E in the rest frame of u."""
    eta = minkowski(d)
    worst = 0.0
    defects = 0.0
    for _ in range(trials):
        weyl = random_weyl(d, rng)
        defects = max(defects, *weyl_defects(weyl, eta))
        u = random_unit_timelike(d, rng)
        frame = frame_for(u, eta, rng)
        local = np.einsum("ia,jb,kc,ld,ijkl->abcd", frame, frame, frame, frame, weyl)
        e2 = float(np.sum(local[0, 1:, 0, 1:] ** 2))
        h2 = float(np.sum(local[0, 1:, 1:, 1:] ** 2))
        d2 = float(np.sum(local[1:, 1:, 1:, 1:] ** 2))
        c2, k, e = invariants(weyl, eta, u)
        scale = max(1.0, abs(c2), abs(k), abs(e))
        worst = max(worst, abs(e2 - e) / scale)
        worst = max(worst, abs(h2 - (k + 2.0 * e)) / scale)
        worst = max(worst, abs(d2 - (c2 + 4.0 * k + 4.0 * e)) / scale)
    return {"d": d, "weyl_defect": defects, "identity_defect": worst}


def plane_wave_weyl(d, rng):
    """Weyl tensor of the vacuum plane wave on its axis, and tr(A^2).

    R_{u i u j} = -A_ij in the coordinates (u, w, x), u = t - z. In the
    frame (t, x_1, ..., x_{d-2}, z) the one-form du is (1, 0, ..., 0, -1).
    """
    n = d - 2
    a = rng.normal(size=(n, n))
    a = 0.5 * (a + a.T)
    a -= np.trace(a) * np.eye(n) / n
    du = np.zeros(d)
    du[0] = 1.0
    du[-1] = -1.0
    big = np.zeros((d, d))
    big[1:-1, 1:-1] = -a
    # R_abcd = du_a du_c A_bd - du_a du_d A_bc - du_b du_c A_ad + du_b du_d A_ac
    weyl = (
        np.einsum("a,c,bd->abcd", du, du, big)
        - np.einsum("a,d,bc->abcd", du, du, big)
        - np.einsum("b,c,ad->abcd", du, du, big)
        + np.einsum("b,d,ac->abcd", du, du, big)
    )
    return weyl, float(np.sum(a * a))


def check_type_n(d, rng):
    eta = minkowski(d)
    weyl, trace_square = plane_wave_weyl(d, rng)
    defects = max(weyl_defects(weyl, eta))
    axis = np.zeros(d)
    axis[0] = 1.0
    c2, k_axis, e_axis = invariants(weyl, eta, axis)
    worst_k = abs(k_axis)
    for _ in range(5):
        u = random_unit_timelike(d, rng)
        _, k, _ = invariants(weyl, eta, u)
        worst_k = max(worst_k, abs(k))
    return {
        "d": d,
        "weyl_defect": defects,
        "C2": c2,
        "max_K": worst_k,
        "E_axis_minus_trA2": e_axis - trace_square,
    }


def null_frame(d, rng):
    """A null vector k and an orthonormal basis of its screen space."""
    direction = rng.normal(size=d - 1)
    direction /= np.linalg.norm(direction)
    k = np.zeros(d)
    k[0] = 1.0
    k[1:] = direction
    screen = []
    while len(screen) < d - 2:
        v = np.zeros(d)
        v[1:] = rng.normal(size=d - 1)
        v[1:] -= (v[1:] @ direction) * direction
        for s in screen:
            v -= (v @ s) * s
        norm = np.linalg.norm(v)
        if norm > 1e-8:
            screen.append(v / norm)
    return k, np.array(screen)


def check_null_square(d, rng, trials=6):
    """E(k) equals the sum of squares of C(k, e_i, k, e_j) for null k."""
    eta = minkowski(d)
    worst = 0.0
    smallest = float("inf")
    for _ in range(trials):
        weyl = random_weyl(d, rng)
        k, screen = null_frame(d, rng)
        _, _, e = invariants(weyl, eta, k)
        block = np.einsum("abcd,a,ib,c,jd->ij", weyl, k, screen, k, screen)
        total = float(np.sum(block * block))
        worst = max(worst, abs(e - total) / max(1.0, total))
        smallest = min(smallest, e)
    return {"d": d, "defect": worst, "smallest_E_null": smallest}


def check_null_lemma(d, rng):
    """Rank of C -> (C(k, x, k, y)) over many null k on the Weyl space."""
    expected = d * (d + 1) * (d + 2) * (d - 3) // 12
    samples = [random_weyl(d, rng) for _ in range(expected + 6)]
    flat = np.array([w.reshape(-1) for w in samples])
    dimension = int(np.linalg.matrix_rank(flat, tol=1e-8))
    # Orthonormal basis of the Weyl space.
    _, _, vt = np.linalg.svd(flat, full_matrices=False)
    basis = vt[:dimension].reshape(dimension, d, d, d, d)
    rows = []
    for _ in range(4 * expected + 20):
        k, screen = null_frame(d, rng)
        i, j = rng.integers(0, d - 2, size=2)
        rows.append(np.einsum("nabcd,a,b,c,d->n", basis, k, screen[i], k, screen[j]))
    rank = int(np.linalg.matrix_rank(np.array(rows), tol=1e-8))
    return {"d": d, "weyl_dimension": dimension, "expected": expected, "constraint_rank": rank}


def check_contraction_reduction(d, rng, trials=4):
    """Bianchi reduction of quadratic Weyl contractions, and the magnetic cyclic sums."""
    eta = minkowski(d)
    worst_weyl = 0.0
    worst_h = 0.0
    for _ in range(trials):
        weyl = random_weyl(d, rng)
        up = raise_all(weyl, eta)
        alpha = float(np.einsum("abcd,abcd", weyl, up))
        beta = float(np.einsum("abcd,acbd", weyl, up))
        gamma = float(np.einsum("abcd,adbc", weyl, up))
        scale = max(1.0, abs(alpha))
        worst_weyl = max(worst_weyl, abs(beta - 0.5 * alpha) / scale)
        worst_weyl = max(worst_weyl, abs(gamma + 0.5 * alpha) / scale)
        magnetic = weyl[0, 1:, 1:, 1:]
        norm = float(np.sum(magnetic * magnetic))
        cyclic = float(np.einsum("ijk,jki", magnetic, magnetic))
        worst_h = max(worst_h, abs(cyclic + 0.5 * norm) / max(1.0, norm))
    return {"d": d, "weyl_defect": worst_weyl, "magnetic_defect": worst_h}


def main():
    rng = np.random.default_rng(20261227)

    print("1. order tau^2: Einstein static universe and de Sitter space")
    for row in check_order_two():
        print("  ", row)

    print("2. order tau^4: vacuum plane wave, coefficient of E(u)")
    rows, numeric = check_plane_wave()
    for row in rows:
        print("  ", row)
    print("   quadrature (d, scale, computed, closed form):")
    for row in numeric:
        print("  ", row)

    print("3. H^2 = K + 2E and D^2 = C^2 + 4K + 4E")
    for d in (4, 5, 6):
        print("  ", check_decomposition(d, rng))

    print("   quadratic contractions reduce to the squared norms")
    for d in (4, 5, 6):
        print("  ", check_contraction_reduction(d, rng))

    print("   type N (plane wave): C^2 = 0, K = 0, E(axis) = tr(A^2)")
    for d in (4, 5, 6):
        print("  ", check_type_n(d, rng))

    print("4. E(k) on null vectors is a sum of squares")
    for d in (4, 5, 6):
        print("  ", check_null_square(d, rng))

    print("5. null lemma: rank of the null-direction constraints")
    for d in (4, 5, 6):
        print("  ", check_null_lemma(d, rng))


if __name__ == "__main__":
    main()
