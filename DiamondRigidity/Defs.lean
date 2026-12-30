/-
Copyright (c) 2026 Christoph Gackstatter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christoph Gackstatter
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Minkowski space, algebraic Weyl tensors and their quadratic invariants

Let `W` be a real inner product space with an orthonormal basis `b`. Minkowski space is
`ℝ × W` with the Lorentz form `lorentz (s, x) (t, y) = -(s * t) + ⟪x, y⟫`. The frame
`frame b : Option ι → ℝ × W` consists of the time axis `(1, 0)` and the vectors `(0, b i)`,
with signs `sign none = -1` and `sign (some i) = 1`.

## Main definitions

* `DiamondRigidity.lorentz`: the Lorentz form on `ℝ × W`.
* `DiamondRigidity.frame`, `DiamondRigidity.sign`: the orthonormal frame and its signs.
* `DiamondRigidity.Tensor₂`, `DiamondRigidity.Tensor₄`: bilinear and quadrilinear forms.
* `DiamondRigidity.IsWeyl`: the symmetries of a Weyl tensor, including vanishing trace.
* `DiamondRigidity.weylSq`: the full contraction `C_{abcd} C^{abcd}`.
* `DiamondRigidity.weylK`: the contraction `K(v) = C_{vbcd} C_v^{bcd}`.
* `DiamondRigidity.weylE`: the contraction `E(v) = C_{avbv} C^a_v^b_v`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace DiamondRigidity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι]

/-- The Lorentz form `-(s * t) + ⟪x, y⟫` on `ℝ × W`. -/
noncomputable def lorentz (v w : ℝ × W) : ℝ := -(v.1 * w.1) + ⟪v.2, w.2⟫

/-- The time axis `(1, 0)` of Minkowski space. -/
noncomputable def timeAxis : ℝ × W := ((1 : ℝ), (0 : W))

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

theorem lorentz_smul_smul (r : ℝ) (v : ℝ × W) :
    lorentz (r • v) (r • v) = r ^ 2 * lorentz v v := by
  simp only [lorentz, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem lorentz_smul_left (r : ℝ) (v w : ℝ × W) :
    lorentz (r • v) w = r * lorentz v w := by
  simp only [lorentz, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]
  ring

theorem lorentz_smul_right (r : ℝ) (v w : ℝ × W) :
    lorentz v (r • w) = r * lorentz v w := by
  simp only [lorentz, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right]
  ring

theorem lorentz_add_left (u v w : ℝ × W) :
    lorentz (u + v) w = lorentz u w + lorentz v w := by
  simp [lorentz, inner_add_left]
  ring

theorem lorentz_add_right (u v w : ℝ × W) :
    lorentz u (v + w) = lorentz u v + lorentz u w := by
  simp [lorentz, inner_add_right]
  ring

theorem lorentz_comb (x v : ℝ × W) (r c : ℝ) :
    lorentz (r • x + c • v) (r • x + c • v) =
      r ^ 2 * lorentz x x + 2 * r * c * lorentz x v + c ^ 2 * lorentz v v := by
  simp only [lorentz, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x.2 v.2]
  ring

theorem lorentz_symm (v w : ℝ × W) : lorentz v w = lorentz w v := by
  simp [lorentz, real_inner_comm, mul_comm]

theorem lorentz_neg_left (v w : ℝ × W) : lorentz (-v) w = -lorentz v w := by
  simpa using lorentz_smul_left (-1) v w

theorem lorentz_neg_right (v w : ℝ × W) : lorentz v (-w) = -lorentz v w := by
  simpa using lorentz_smul_right (-1) v w

theorem lorentz_frame (b : OrthonormalBasis ι ℝ W) (a : Option ι) :
    lorentz (frame b a) (frame b a) = sign a := by
  rcases a with _ | i
  · simp [lorentz, frame, sign]
  · simp [lorentz, frame, sign]

theorem lorentz_frame_eq [DecidableEq ι] (b : OrthonormalBasis ι ℝ W) (a c : Option ι) :
    lorentz (frame b a) (frame b c) = if a = c then sign a else 0 := by
  rcases a with _ | i <;> rcases c with _ | j
  · simp [lorentz, frame, sign]
  · simp [lorentz, frame]
  · simp [lorentz, frame]
  · simp [lorentz, frame, b.inner_eq_ite, sign]

omit [Fintype ι] in
theorem sign_mul_self (a : Option ι) : sign a * sign a = 1 := by
  rcases a with _ | _ <;> simp [sign]

theorem lorentz_timeAxis : lorentz (timeAxis : ℝ × W) timeAxis = -1 := by
  simp [lorentz, timeAxis]

theorem IsWeyl.apply_eq_zero_of_eq_left {b : OrthonormalBasis ι ℝ W} {C : Tensor₄ W}
    (hC : IsWeyl b C) (v x y : ℝ × W) : C v v x y = 0 := by
  have h := hC.antisymm v v x y
  have : 2 * C v v x y = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

theorem IsWeyl.apply_eq_zero_of_eq_right {b : OrthonormalBasis ι ℝ W} {C : Tensor₄ W}
    (hC : IsWeyl b C) (v w x : ℝ × W) : C v w x x = 0 := by
  have h := hC.antisymm₂ v w x x
  have : 2 * C v w x x = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

theorem IsWeyl.pair_screen {b : OrthonormalBasis ι ℝ W} {C : Tensor₄ W} (hC : IsWeyl b C)
    (x k y : ℝ × W) : C x k y k = C k x k y := by
  calc
    C x k y k = C y k x k := hC.pair x k y k
    _ = -C k y x k := hC.antisymm y k x k
    _ = C k y k x := by
        rw [hC.antisymm₂ k y x k]
        ring
    _ = C k x k y := hC.pair k y k x

/-- Coordinates of a vector in the orthonormal frame `frame b`. -/
noncomputable def coord (b : OrthonormalBasis ι ℝ W) (v : ℝ × W) : Option ι → ℝ
  | none => v.1
  | some i => ⟪v.2, b i⟫

theorem eq_sum_frame (b : OrthonormalBasis ι ℝ W) (v : ℝ × W) :
    v = ∑ a, coord b v a • frame b a := by
  refine Prod.ext ?_ ?_
  · simp [coord, frame, Fintype.sum_option, Prod.fst_sum]
  · have hx : v.2 = ∑ i, ⟪v.2, b i⟫ • b i := by
      simpa [real_inner_comm] using (b.sum_repr' v.2).symm
    simpa [coord, frame, Fintype.sum_option, Prod.snd_sum, Prod.smul_snd] using hx

theorem weylE_smul (b : OrthonormalBasis ι ℝ W) (C : Tensor₄ W) (r : ℝ) (v : ℝ × W) :
    weylE b C (r • v) = r ^ 4 * weylE b C v := by
  unfold weylE
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hterm (a c : Option ι) :
      sign a * sign c * (r * (r * C (frame b a) v (frame b c) v)) ^ 2 =
        r ^ 4 * (sign a * sign c * C (frame b a) v (frame b c) v ^ 2) := by ring
  simp_rw [hterm]
  trans r ^ 4 * ∑ a, ∑ c, sign a * sign c * C (frame b a) v (frame b c) v ^ 2
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  · rfl

theorem weylK_smul (b : OrthonormalBasis ι ℝ W) (C : Tensor₄ W) (r : ℝ) (v : ℝ × W) :
    weylK b C (r • v) = r ^ 2 * weylK b C v := by
  unfold weylK
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hterm (c d e : Option ι) :
      sign c * sign d * sign e * (r * C v (frame b c) (frame b d) (frame b e)) ^ 2 =
        r ^ 2 * (sign c * sign d * sign e * C v (frame b c) (frame b d) (frame b e) ^ 2) := by
    ring
  simp_rw [hterm]
  trans r ^ 2 * ∑ c, ∑ d, ∑ e,
      sign c * sign d * sign e * C v (frame b c) (frame b d) (frame b e) ^ 2
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
  · rfl

end DiamondRigidity
