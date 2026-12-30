/-
Copyright (c) 2026 Christoph Gackstatter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christoph Gackstatter
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Challenge: algebraic core of diamond-volume rigidity

This file states the theorem frozen in `notes/candidate-theorem.md`. It imports Mathlib only.
Every proof is `sorry`; the proofs are in `Solution.lean`.

Let `W` be a finite-dimensional real inner product space, and let `d` be the dimension of
`ℝ × W`. Minkowski space is `ℝ × W` with the Lorentz form
`g((s,x),(t,y)) = -(s * t) + ⟪x,y⟫`.

An algebraic Weyl tensor is a quadrilinear form `C` with the pair symmetries of a
curvature tensor, the first Bianchi identity, and vanishing Lorentz trace. Write
`C² = C_abcd C^abcd`, `K(v) = C_vbcd C_v^bcd` and `E(v) = C_avbv C^a_v^b_v`.

(a) Let `Ric` be a symmetric bilinear form, and write `R` for its Lorentz trace. Let
`p, q : ℝ` with `q ≠ 0` and `q ≠ p * d`. If `p * R + q * Ric u u = 0` for every unit
timelike `u`, then `Ric = 0`.

(b) Let `a, b, c : ℝ` with `c ≠ 0`, and let `C` be an algebraic Weyl tensor. If
`a * C² + b * K(u) + c * E(u) = 0` for every unit timelike `u`, then `E(k) = 0` for
every null vector `k`. In that case `C(k, x, k, y) = 0` for every null `k` and all
`x, y` orthogonal to `k`.

(c) If `d ≥ 4` and `C` is an algebraic Weyl tensor with `C(k, x, k, y) = 0` for every
null `k` and all `x, y` orthogonal to `k`, then `C = 0`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace DiamondRigidity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι]

/-- The Lorentz form `-(s * t) + ⟪x, y⟫` on `ℝ × W`. -/
noncomputable def lorentz (v w : ℝ × W) : ℝ := -(v.1 * w.1) + ⟪v.2, w.2⟫

/-- The frame of `ℝ × W` made of the time axis `(1, 0)` and the vectors `(0, b i)`. -/
noncomputable def frame (b : OrthonormalBasis ι ℝ W) : Option ι → ℝ × W
  | none => (1, 0)
  | some i => (0, b i)

/-- The sign `lorentz (frame b a) (frame b a)` of a frame vector. -/
def sign : Option ι → ℝ
  | none => -1
  | some _ => 1

/-- Bilinear forms on `ℝ × W`. -/
abbrev Tensor₂ (W : Type*) [AddCommGroup W] [Module ℝ W] : Type _ :=
  (ℝ × W) →ₗ[ℝ] (ℝ × W) →ₗ[ℝ] ℝ

/-- Quadrilinear forms on `ℝ × W`. -/
abbrev Tensor₄ (W : Type*) [AddCommGroup W] [Module ℝ W] : Type _ :=
  (ℝ × W) →ₗ[ℝ] (ℝ × W) →ₗ[ℝ] (ℝ × W) →ₗ[ℝ] (ℝ × W) →ₗ[ℝ] ℝ

/-- An algebraic Weyl tensor on `ℝ × W`: a quadrilinear form with the symmetries of a
curvature tensor and vanishing trace. -/
structure IsWeyl (b : OrthonormalBasis ι ℝ W) (C : Tensor₄ W) : Prop where
  /-- Antisymmetry in the first pair. -/
  antisymm : ∀ v w x y, C v w x y = -C w v x y
  /-- Antisymmetry in the second pair. -/
  antisymm₂ : ∀ v w x y, C v w x y = -C v w y x
  /-- Symmetry under exchange of the two pairs. -/
  pair : ∀ v w x y, C v w x y = C x y v w
  /-- The first Bianchi identity. -/
  cyclic : ∀ v w x y, C v w x y + C v x y w + C v y w x = 0
  /-- The trace over the first and third arguments vanishes. -/
  trace : ∀ x y, ∑ a, sign a * C (frame b a) x (frame b a) y = 0

/-- The full contraction `C_{abcd} C^{abcd}`. -/
noncomputable def weylSq (b : OrthonormalBasis ι ℝ W) (C : Tensor₄ W) : ℝ :=
  ∑ a, ∑ c, ∑ d, ∑ e,
    sign a * sign c * sign d * sign e * C (frame b a) (frame b c) (frame b d) (frame b e) ^ 2

/-- The contraction `K(v) = C_{vbcd} C_v^{bcd}`. -/
noncomputable def weylK (b : OrthonormalBasis ι ℝ W) (C : Tensor₄ W) (v : ℝ × W) : ℝ :=
  ∑ c, ∑ d, ∑ e, sign c * sign d * sign e * C v (frame b c) (frame b d) (frame b e) ^ 2

/-- The contraction `E(v) = C_{avbv} C^a_v^b_v`. -/
noncomputable def weylE (b : OrthonormalBasis ι ℝ W) (C : Tensor₄ W) (v : ℝ × W) : ℝ :=
  ∑ a, ∑ c, sign a * sign c * C (frame b a) v (frame b c) v ^ 2

variable (b : OrthonormalBasis ι ℝ W)

/-- (a) The Ricci step: a symmetric form `Ric` with `p * R + q * Ric u u = 0` for every
unit timelike `u` vanishes, provided `q ≠ 0` and `q ≠ p * d`. -/
theorem ricci_eq_zero_of_timelike (Ric : Tensor₂ W) (hsymm : ∀ v w, Ric v w = Ric w v)
    {p q : ℝ} (hq : q ≠ 0) (hpq : q ≠ p * (Fintype.card ι + 1))
    (h : ∀ u, lorentz u u = -1 →
      p * ∑ a, sign a * Ric (frame b a) (frame b a) + q * Ric u u = 0) :
    Ric = 0 := by
  sorry

/-- (b) Restriction to the null cone: if a vacuum quartic vanishes on unit timelike
vectors, then `E` vanishes on null vectors. -/
theorem weylE_eq_zero_of_timelike (C : Tensor₄ W) {a coeffB c : ℝ} (hc : c ≠ 0)
    (h : ∀ u, lorentz u u = -1 → a * weylSq b C + coeffB * weylK b C u + c * weylE b C u = 0)
    (k : ℝ × W) (hk : lorentz k k = 0) : weylE b C k = 0 := by
  sorry

/-- (b) Vanishing of `E(k)` for null `k` is vanishing of `C(x, k, y, k)` on the screen
of `k`. -/
theorem weyl_eq_zero_on_screen_of_weylE (C : Tensor₄ W) (hC : IsWeyl b C)
    (k : ℝ × W) (hk : lorentz k k = 0) (hE : weylE b C k = 0)
    (x y : ℝ × W) (hx : lorentz k x = 0) (hy : lorentz k y = 0) : C x k y k = 0 := by
  sorry

/-- (c) Null lemma: a Weyl tensor with `C(k, x, k, y) = 0` for every null `k` and all
`x, y` orthogonal to `k` vanishes in dimension at least 4. -/
theorem weyl_eq_zero_of_null (C : Tensor₄ W) (hC : IsWeyl b C)
    (hd : 3 ≤ Fintype.card ι)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0) :
    C = 0 := by
  sorry

end DiamondRigidity
