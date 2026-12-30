/-
Copyright (c) 2026 Christoph Gackstatter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christoph Gackstatter
-/
module

public import DiamondRigidity.Defs

/-!
# The Ricci step

If `p * R + q * Ric u u = 0` for every unit timelike `u`, with `q ≠ 0` and `q ≠ p * d`, then
the symmetric form `Ric` vanishes. Here `R` is the trace of `Ric` and `d` is the dimension of
`ℝ × W`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace DiamondRigidity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι]

/-- The Ricci step: a symmetric form `Ric` with `p * R + q * Ric u u = 0` for every unit
timelike `u` vanishes, provided `q ≠ 0` and `q ≠ p * d`. -/
theorem ricci_eq_zero_of_timelike (b : OrthonormalBasis ι ℝ W) (Ric : Tensor₂ W)
    (hsymm : ∀ v w, Ric v w = Ric w v) {p q : ℝ} (hq : q ≠ 0)
    (hpq : q ≠ p * (Fintype.card ι + 1))
    (h : ∀ u, lorentz u u = -1 →
      p * ∑ a, sign a * Ric (frame b a) (frame b a) + q * Ric u u = 0) :
    Ric = 0 := by
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ a, sign a * Ric (frame b a) (frame b a) := ⟨_, rfl⟩
  rw [← hR] at h
  -- Timelike vectors.
  have h1 : ∀ v : ℝ × W, lorentz v v < 0 → q * Ric v v = p * R * lorentz v v := by
    intro v hv
    have hs0 : 0 < Real.sqrt (-lorentz v v) := Real.sqrt_pos.mpr (by linarith)
    have hs2 : Real.sqrt (-lorentz v v) ^ 2 = -lorentz v v := Real.sq_sqrt (by linarith)
    have hu : lorentz ((Real.sqrt (-lorentz v v))⁻¹ • v) ((Real.sqrt (-lorentz v v))⁻¹ • v)
        = -1 := by
      have hne : lorentz v v ≠ 0 := hv.ne
      rw [lorentz_smul_smul, inv_pow, hs2]
      field_simp
    have key := h _ hu
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at key
    have key2 : p * R * Real.sqrt (-lorentz v v) ^ 2 + q * Ric v v = 0 := by
      have hne : Real.sqrt (-lorentz v v) ≠ 0 := hs0.ne'
      field_simp at key
      linear_combination key
    linear_combination key2 - p * R * hs2
  -- All vectors, by a sum and a difference of timelike vectors.
  have h2 : ∀ v : ℝ × W, q * Ric v v = p * R * lorentz v v := by
    intro v
    obtain ⟨s, x⟩ := v
    have e0 := h1 ((1 : ℝ), (0 : W)) (by simp [lorentz])
    have hT : ∀ c : ℝ, c = 1 ∨ c = -1 →
        lorentz ((|s| + ‖x‖ + 1) • ((1 : ℝ), (0 : W)) + c • (s, x))
          ((|s| + ‖x‖ + 1) • ((1 : ℝ), (0 : W)) + c • (s, x)) < 0 := by
      intro c hc
      have hx := norm_nonneg x
      have h1s := neg_abs_le s
      have h2s := le_abs_self s
      have hxx : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
      rcases hc with rfl | rfl
      · simp only [lorentz, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, smul_zero, zero_add, one_smul, mul_one]
        rw [hxx]
        nlinarith
      · simp only [lorentz, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, smul_zero, zero_add, neg_smul, one_smul, mul_one, Prod.fst_neg,
          Prod.snd_neg, inner_neg_neg]
        rw [hxx]
        nlinarith
    have e1 := h1 _ (hT 1 (Or.inl rfl))
    have e2 := h1 _ (hT (-1) (Or.inr rfl))
    rw [lorentz_comb] at e1 e2
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      at e1 e2
    linear_combination (1 / 2) * e1 + (1 / 2) * e2 - (|s| + ‖x‖ + 1) ^ 2 * e0
  -- Polarization.
  have h3 : ∀ v w : ℝ × W, q * Ric v w = p * R * lorentz v w := by
    intro v w
    have e := h2 ((1 : ℝ) • v + (1 : ℝ) • w)
    rw [lorentz_comb] at e
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at e
    linear_combination (1 / 2) * e - (1 / 2) * h2 v - (1 / 2) * h2 w + (q / 2) * hsymm v w
  -- The trace.
  have h4 : q * R = p * R * (Fintype.card ι + 1) := by
    calc q * R = ∑ a, sign a * (q * Ric (frame b a) (frame b a)) := by
          rw [hR, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Option ι, p * R * (sign a * sign a) :=
          Finset.sum_congr rfl fun a _ => by rw [h2, lorentz_frame]; ring
      _ = p * R * ∑ a : Option ι, sign a * sign a := by rw [Finset.mul_sum]
      _ = p * R * (Fintype.card ι + 1) := by
          congr 1
          simp [Fintype.sum_option, sign]
          ring
  have hR0 : R = 0 := by
    have h5 : (q - p * (Fintype.card ι + 1)) * R = 0 := by linear_combination h4
    exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hpq)
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  have h6 := h3 v w
  rw [hR0, mul_zero, zero_mul] at h6
  simpa [hq] using h6

end DiamondRigidity
