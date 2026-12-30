/-
Copyright (c) 2026 Christoph Gackstatter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christoph Gackstatter
-/
module

public import DiamondRigidity.Defs

/-!
# Screen vanishing from `E(k) = 0`

For a null vector `k`, the Lorentz Frobenius square `E(k)` equals the Euclidean
Frobenius square of the bilinear form `(x, y) ↦ C x k y k` on a screen of
`k^⊥ / ℝ k`. Hence `E(k) = 0` implies that this form vanishes on `k^⊥`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace DiamondRigidity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι]

variable (b : OrthonormalBasis ι ℝ W)

theorem sum_sum_mul_mul (f g : ι → ℝ) :
    ∑ i, ∑ j, f i * g j = (∑ i, f i) * (∑ j, g j) := by
  simp_rw [← mul_sum]
  rw [← sum_mul]

theorem sum_sum_const_mul (c : ℝ) (f : ι → ι → ℝ) :
    ∑ i, ∑ j, c * f i j = c * ∑ i, ∑ j, f i j := by
  have hinner (i : ι) : ∑ j, c * f i j = c * ∑ j, f i j := by rw [← mul_sum]
  simp_rw [hinner, ← mul_sum]

theorem projected_frobenius_identity (A : ι → ι → ℝ) (hA : ∀ i j, A i j = A j i)
    (ν w : ι → ℝ) (hw : ∀ j, w j = ∑ i, ν i * A i j)
    (lam : ℝ) (hlam : lam = ∑ i, ∑ j, ν i * ν j * A i j)
    (hν : ∑ i, ν i ^ 2 = 1) :
    lam ^ 2 - 2 * ∑ i, w i ^ 2 + ∑ i, ∑ j, A i j ^ 2 =
      ∑ i, ∑ j, (A i j - ν i * w j - ν j * w i + lam * ν i * ν j) ^ 2 := by
  have hνw : ∑ i, ν i * w i = lam := by
    have hterm (i : ι) : ν i * w i = ∑ j, ν i * ν j * A j i := by
      rw [hw, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    calc
      ∑ i, ν i * w i = ∑ i, ∑ j, ν i * ν j * A j i := by
        simp_rw [hterm]
      _ = ∑ i, ∑ j, ν i * ν j * A i j := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [hA]
      _ = lam := hlam.symm
  have hAνw : ∑ i, ∑ j, A i j * ν i * w j = ∑ j, w j ^ 2 := by
    have hterm (i j : ι) : A i j * ν i * w j = w j * (ν i * A i j) := by ring
    simp_rw [hterm]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, ← hw, pow_two]
  have hAνw' : ∑ i, ∑ j, A i j * ν j * w i = ∑ i, w i ^ 2 := by
    have hterm (i j : ι) : A i j * ν j * w i = w i * (ν j * A j i) := by
      rw [hA i j]
      ring
    simp_rw [hterm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, ← hw i, pow_two]
  have hAνν : ∑ i, ∑ j, A i j * ν i * ν j = lam := by
    have hterm (i j : ι) : A i j * ν i * ν j = ν i * ν j * A i j := by ring
    simp_rw [hterm, hlam]
  have hνwνw : ∑ i, ∑ j, ν i * w j * ν j * w i = lam ^ 2 := by
    have hterm (i j : ι) : ν i * w j * ν j * w i = (ν i * w i) * (ν j * w j) := by ring
    simp_rw [hterm, sum_sum_mul_mul, hνw, pow_two]
  have hν2w2 : ∑ i, ∑ j, ν i ^ 2 * w j ^ 2 = ∑ j, w j ^ 2 := by
    rw [sum_sum_mul_mul (fun i => ν i ^ 2) (fun j => w j ^ 2), hν, one_mul]
  have hν2w2' : ∑ i, ∑ j, ν j ^ 2 * w i ^ 2 = ∑ i, w i ^ 2 := by
    have hterm (i j : ι) : ν j ^ 2 * w i ^ 2 = w i ^ 2 * ν j ^ 2 := by ring
    simp_rw [hterm, sum_sum_mul_mul, hν, mul_one]
  have hlamν2 : ∑ i, ∑ j, (lam * ν i * ν j) ^ 2 = lam ^ 2 := by
    have hterm (i j : ι) : (lam * ν i * ν j) ^ 2 = lam ^ 2 * (ν i ^ 2 * ν j ^ 2) := by ring
    simp_rw [hterm]
    rw [sum_sum_const_mul, sum_sum_mul_mul (fun i => ν i ^ 2) (fun j => ν j ^ 2), hν, mul_one,
      mul_one]
  have hcross1 : ∑ i, ∑ j, ν i * w j * (lam * ν i * ν j) = lam ^ 2 := by
    have hterm (i j : ι) : ν i * w j * (lam * ν i * ν j) = (lam * ν i ^ 2) * (ν j * w j) := by ring
    simp_rw [hterm]
    rw [sum_sum_mul_mul (fun i => lam * ν i ^ 2) (fun j => ν j * w j)]
    have hleft : ∑ i, lam * ν i ^ 2 = lam := by
      have h1 : ∑ i, lam * ν i ^ 2 = lam * ∑ i, ν i ^ 2 := by rw [← mul_sum]
      rw [h1, hν, mul_one]
    rw [hleft, hνw, pow_two]
  have hcross2 : ∑ i, ∑ j, ν j * w i * (lam * ν i * ν j) = lam ^ 2 := by
    have hterm (i j : ι) : ν j * w i * (lam * ν i * ν j) = (ν i * w i) * (lam * ν j ^ 2) := by
      ring
    simp_rw [hterm]
    rw [sum_sum_mul_mul (fun i => ν i * w i) (fun j => lam * ν j ^ 2)]
    have hleft : ∑ j, lam * ν j ^ 2 = lam := by
      have h1 : ∑ j, lam * ν j ^ 2 = lam * ∑ j, ν j ^ 2 := by rw [← mul_sum]
      rw [h1, hν, mul_one]
    rw [hνw, hleft, pow_two]
  have hAlamsum : ∑ i, ∑ j, A i j * ν i * ν j * lam = lam * lam := by
    have hterm (i j : ι) : A i j * ν i * ν j * lam = lam * (A i j * ν i * ν j) := by ring
    simp_rw [hterm, ← mul_sum, hAνν]
  have hsum :
      ∑ i, ∑ j, (A i j - ν i * w j - ν j * w i + lam * ν i * ν j) ^ 2 =
        ∑ i, ∑ j,
          (A i j ^ 2 + ν i ^ 2 * w j ^ 2 + ν j ^ 2 * w i ^ 2 + (lam * ν i * ν j) ^ 2
            - 2 * (A i j * ν i * w j) - 2 * (A i j * ν j * w i)
            + 2 * (A i j * ν i * ν j * lam)
            + 2 * (ν i * w j * ν j * w i)
            - 2 * (ν i * w j * (lam * ν i * ν j))
            - 2 * (ν j * w i * (lam * ν i * ν j))) := by
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hsum]
  simp only [sum_add_distrib, sum_sub_distrib]
  simp_rw [sum_sum_const_mul]
  rw [hν2w2, hν2w2', hlamν2, hAνw, hAνw', hAlamsum, hνwνw, hcross1, hcross2]
  ring

theorem spatial_eq_sum_frame (x : W) :
    ((0 : ℝ), x) = ∑ i, ⟪x, b i⟫ • frame b (some i) := by
  have hx := eq_sum_frame b ((0 : ℝ), x)
  rw [Fintype.sum_option, coord] at hx
  simpa [coord, zero_smul, zero_add] using hx

theorem weylE_unfold (C : Tensor₄ W) (v : ℝ × W) :
    weylE b C v =
      C (frame b none) v (frame b none) v ^ 2
        - ∑ j, C (frame b none) v (frame b (some j)) v ^ 2
        - ∑ i, C (frame b (some i)) v (frame b none) v ^ 2
        + ∑ i, ∑ j, C (frame b (some i)) v (frame b (some j)) v ^ 2 := by
  unfold weylE
  simp [Fintype.sum_option, sign, sum_add_distrib]
  abel

theorem weylE_of_null_unit (C : Tensor₄ W) (hC : IsWeyl b C) {ν : W}
    (hν : ⟪ν, ν⟫ = 1) :
    weylE b C (timeAxis + ((0 : ℝ), ν)) =
      ∑ i, ∑ j,
        C ((0 : ℝ), b i - ⟪ν, b i⟫ • ν) (timeAxis + ((0 : ℝ), ν))
          ((0 : ℝ), b j - ⟪ν, b j⟫ • ν) (timeAxis + ((0 : ℝ), ν)) ^ 2 := by
  set û : ℝ × W := timeAxis + ((0 : ℝ), ν)
  set n : ℝ × W := ((0 : ℝ), ν)
  have hû : û = timeAxis + n := rfl
  change weylE b C û = ∑ i, ∑ j,
      C ((0 : ℝ), b i - ⟪ν, b i⟫ • ν) û ((0 : ℝ), b j - ⟪ν, b j⟫ • ν) û ^ 2
  have hn : n = ∑ i, ⟪ν, b i⟫ • frame b (some i) := spatial_eq_sum_frame b ν
  have hMt' (w : ℝ × W) : C timeAxis û w û = -C n û w û := by
    have hexp : C (timeAxis + n) û w û = C timeAxis û w û + C n û w û := by
      simp [map_add, LinearMap.add_apply]
    have : C û û w û = 0 := hC.apply_eq_zero_of_eq_left û w û
    rw [show û = timeAxis + n from hû, hexp] at this
    linarith
  have hMtt : C timeAxis û timeAxis û = C n û n û := by
    have h1 := hMt' timeAxis
    have hexp : C (timeAxis + n) û n û = C timeAxis û n û + C n û n û := by
      simp [map_add, LinearMap.add_apply]
    have : C û û n û = 0 := hC.apply_eq_zero_of_eq_left û n û
    rw [show û = timeAxis + n from hû, hexp] at this
    have htn : C timeAxis û n û = -C n û n û := by linarith
    have : C timeAxis û timeAxis û = -C n û timeAxis û := hMt' timeAxis
    have hpair : C n û timeAxis û = C timeAxis û n û := hC.pair n û timeAxis û
    linarith
  set A : ι → ι → ℝ := fun i j =>
    C (frame b (some i)) û (frame b (some j)) û
  set νc : ι → ℝ := fun i => ⟪ν, b i⟫
  set wv : ι → ℝ := fun j => ∑ i, νc i * A i j
  set lam : ℝ := ∑ i, ∑ j, νc i * νc j * A i j
  have hA : ∀ i j, A i j = A j i := fun i j => hC.pair _ _ _ _
  have hw : ∀ j, wv j = ∑ i, νc i * A i j := fun _ => rfl
  have hlam : lam = ∑ i, ∑ j, νc i * νc j * A i j := rfl
  have hνc : ∑ i, νc i ^ 2 = 1 := by
    have : ∑ i, ⟪ν, b i⟫ * ⟪b i, ν⟫ = ⟪ν, ν⟫ := b.sum_inner_mul_inner ν ν
    have hcomm (i : ι) : ⟪b i, ν⟫ = ⟪ν, b i⟫ := real_inner_comm _ _
    simp_rw [hcomm] at this
    simp_rw [← pow_two] at this
    simpa [νc] using this.trans hν
  have hCn : C n û n û = lam := by
    have h1 : C n û n û = ∑ i, νc i * C (frame b (some i)) û n û := by
      nth_rw 1 [hn]
      simp only [νc, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h2 (i : ι) :
        C (frame b (some i)) û n û = ∑ j, νc j * A i j := by
      nth_rw 1 [hn]
      simp only [νc, A, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [h1, h2, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have hCw (j : ι) : C n û (frame b (some j)) û = wv j := by
    nth_rw 1 [hn]
    simp only [νc, A, wv, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hE :
      weylE b C û = lam ^ 2 - 2 * ∑ i, wv i ^ 2 + ∑ i, ∑ j, A i j ^ 2 := by
    have hunfold := weylE_unfold b C û
    have hnone : frame b none = timeAxis := rfl
    rw [hnone] at hunfold
    have hmid1 : ∑ j, C timeAxis û (frame b (some j)) û ^ 2 = ∑ j, wv j ^ 2 := by
      refine sum_congr rfl fun j _ => ?_
      rw [hMt' (frame b (some j)), hCw, neg_sq]
    have hmid2 : ∑ i, C (frame b (some i)) û timeAxis û ^ 2 = ∑ i, wv i ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      have : C (frame b (some i)) û timeAxis û = C timeAxis û (frame b (some i)) û :=
        hC.pair _ _ _ _
      rw [this, hMt' (frame b (some i)), hCw, neg_sq]
    have htt' : C timeAxis û timeAxis û = lam := by
      simpa [hCn] using hMtt
    simp_rw [hunfold, htt', hmid1, hmid2, A]
    ring
  have hB (i j : ι) :
      C ((0 : ℝ), b i - ⟪ν, b i⟫ • ν) û ((0 : ℝ), b j - ⟪ν, b j⟫ • ν) û =
        A i j - νc i * wv j - νc j * wv i + lam * νc i * νc j := by
    have hi : ((0 : ℝ), b i - ⟪ν, b i⟫ • ν) =
        frame b (some i) - νc i • n := by
      simp [frame, n, νc]
    have hj : ((0 : ℝ), b j - ⟪ν, b j⟫ • ν) =
        frame b (some j) - νc j • n := by
      simp [frame, n, νc]
    rw [hi, hj]
    have hexp :
        C (frame b (some i) - νc i • n) û (frame b (some j) - νc j • n) û =
          C (frame b (some i)) û (frame b (some j)) û
            - C (frame b (some i)) û (νc j • n) û
            - C (νc i • n) û (frame b (some j)) û
            + C (νc i • n) û (νc j • n) û := by
      have hL (z : ℝ × W) :
          C (frame b (some i) - νc i • n) û z û =
            C (frame b (some i)) û z û - C (νc i • n) û z û := by
        rw [sub_eq_add_neg, ← neg_one_smul (R := ℝ) (νc i • n)]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hL]
      have hR (v : ℝ × W) :
          C v û (frame b (some j) - νc j • n) û =
            C v û (frame b (some j)) û - C v û (νc j • n) û := by
        rw [sub_eq_add_neg, ← neg_one_smul (R := ℝ) (νc j • n)]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hR, hR]
      ring
    rw [hexp]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, A]
    have hpair_in : C (frame b (some i)) û n û = wv i := by
      have : C (frame b (some i)) û n û = C n û (frame b (some i)) û := hC.pair _ _ _ _
      rw [this, hCw]
    rw [hpair_in, hCw, hCn]
    ring
  rw [hE, projected_frobenius_identity A hA νc wv hw lam hlam hνc]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hB]

theorem orthogonal_eq_sum_projected {ν ξ : W} (_hν : ⟪ν, ν⟫ = 1) (hξ : ⟪ξ, ν⟫ = 0) :
    ξ = ∑ i, ⟪ξ, b i⟫ • (b i - ⟪ν, b i⟫ • ν) := by
  have hξb : ξ = ∑ i, ⟪ξ, b i⟫ • b i := by
    simpa [real_inner_comm] using (b.sum_repr' ξ).symm
  have hrest : ∑ i, ⟪ξ, b i⟫ • (⟪ν, b i⟫ • ν) = (0 : W) := by
    have h1 : ∑ i, ⟪ξ, b i⟫ • (⟪ν, b i⟫ • ν) = ∑ i, (⟪ξ, b i⟫ * ⟪ν, b i⟫) • ν :=
      sum_congr rfl fun i _ => smul_smul _ _ _
    have h3 : ∑ i, ⟪ξ, b i⟫ * ⟪ν, b i⟫ = ⟪ξ, ν⟫ := by
      calc
        ∑ i, ⟪ξ, b i⟫ * ⟪ν, b i⟫ = ∑ i, ⟪ξ, b i⟫ * ⟪b i, ν⟫ :=
          sum_congr rfl fun i _ => congrArg _ (real_inner_comm (b i) ν)
        _ = ⟪ξ, ν⟫ := b.sum_inner_mul_inner ξ ν
    rw [h1, ← sum_smul, h3, hξ, zero_smul]
  calc
    ξ = ∑ i, ⟪ξ, b i⟫ • b i := hξb
    _ = ∑ i, ⟪ξ, b i⟫ • (b i - ⟪ν, b i⟫ • ν) + ∑ i, ⟪ξ, b i⟫ • (⟪ν, b i⟫ • ν) := by
      simp_rw [smul_sub, sum_sub_distrib]
      abel
    _ = ∑ i, ⟪ξ, b i⟫ • (b i - ⟪ν, b i⟫ • ν) := by rw [hrest, add_zero]

theorem spatial_eq_sum_projected {ν ξ : W} (hν : ⟪ν, ν⟫ = 1) (hξ : ⟪ξ, ν⟫ = 0) :
    ((0 : ℝ), ξ) = ∑ i, ⟪ξ, b i⟫ • ((0 : ℝ), b i - ⟪ν, b i⟫ • ν) := by
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simpa [Prod.snd_sum, Prod.smul_snd] using orthogonal_eq_sum_projected b hν hξ

/-- Vanishing of `E(k)` for null `k` is vanishing of `C(x, k, y, k)` on the screen
of `k`. -/
theorem weyl_eq_zero_on_screen_of_weylE (C : Tensor₄ W) (hC : IsWeyl b C)
    (k : ℝ × W) (hk : lorentz k k = 0) (hE : weylE b C k = 0)
    (x y : ℝ × W) (hx : lorentz k x = 0) (hy : lorentz k y = 0) : C x k y k = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  have hk1 : k.1 ≠ 0 := by
    intro h0
    have hk2 : k.2 = 0 := by
      have hinter : ⟪k.2, k.2⟫ = 0 := by
        simp only [lorentz, h0, mul_zero, neg_zero, zero_add] at hk
        exact hk
      exact inner_self_eq_zero.mp hinter
    exact hk0 (Prod.ext h0 hk2)
  set ν : W := (k.1)⁻¹ • k.2
  have hkk : ⟪k.2, k.2⟫ = k.1 * k.1 := by
    simp only [lorentz] at hk
    linarith
  have hν : ⟪ν, ν⟫ = 1 := by
    simp only [ν, real_inner_smul_left, real_inner_smul_right, hkk]
    field_simp
  set n : ℝ × W := ((0 : ℝ), ν)
  set û : ℝ × W := timeAxis + n
  have hkû : k = k.1 • û := by
    refine Prod.ext ?_ ?_
    · simp [û, n, timeAxis]
    · calc
        k.2 = k.1 • ((k.1)⁻¹ • k.2) := by
          rw [smul_smul, mul_inv_cancel₀ hk1, one_smul]
        _ = (k.1 • û).2 := by
          simp [û, n, timeAxis, ν]
  have hEû : weylE b C û = 0 := by
    have hscale := weylE_smul b C k.1 û
    rw [← hkû] at hscale
    rw [hscale] at hE
    exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero 4 hk1)
  have hûν : û = timeAxis + ((0 : ℝ), ν) := rfl
  have hscreen :
      ∀ i j : ι,
        C ((0 : ℝ), b i - ⟪ν, b i⟫ • ν) û ((0 : ℝ), b j - ⟪ν, b j⟫ • ν) û = 0 := by
    have hsum := weylE_of_null_unit (b := b) C hC hν
    rw [← hûν, hEû] at hsum
    have hnn : ∀ i ∈ univ,
        0 ≤ ∑ j, C ((0 : ℝ), b i - ⟪ν, b i⟫ • ν) û
          ((0 : ℝ), b j - ⟪ν, b j⟫ • ν) û ^ 2 :=
      fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    intro i j
    have hinter := (sum_eq_zero_iff_of_nonneg hnn).mp hsum.symm i (mem_univ i)
    have hnnj : ∀ j ∈ univ,
        0 ≤ C ((0 : ℝ), b i - ⟪ν, b i⟫ • ν) û ((0 : ℝ), b j - ⟪ν, b j⟫ • ν) û ^ 2 :=
      fun _ _ => sq_nonneg _
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg hnnj).mp hinter j (mem_univ j))
  have hux : lorentz û x = 0 := by
    have hx' : lorentz (k.1 • û) x = 0 := by rwa [← hkû]
    rw [lorentz_smul_left] at hx'
    exact (mul_eq_zero.mp hx').resolve_left hk1
  have huy : lorentz û y = 0 := by
    have hy' : lorentz (k.1 • û) y = 0 := by rwa [← hkû]
    rw [lorentz_smul_left] at hy'
    exact (mul_eq_zero.mp hy').resolve_left hk1
  have hx1 : x.1 = ⟪ν, x.2⟫ := by
    have : lorentz û x = -x.1 + ⟪ν, x.2⟫ := by
      simp [lorentz, û, n, timeAxis]
    linarith
  have hy1 : y.1 = ⟪ν, y.2⟫ := by
    have : lorentz û y = -y.1 + ⟪ν, y.2⟫ := by
      simp [lorentz, û, n, timeAxis]
    linarith
  set ξ : W := x.2 - x.1 • ν
  set η : W := y.2 - y.1 • ν
  have hξν : ⟪ξ, ν⟫ = 0 := by
    simp only [ξ, inner_sub_left, real_inner_smul_left, hx1]
    rw [real_inner_comm x.2, hν]
    ring
  have hην : ⟪η, ν⟫ = 0 := by
    simp only [η, inner_sub_left, real_inner_smul_left, hy1]
    rw [real_inner_comm y.2, hν]
    ring
  have hxsplit : x = x.1 • û + ((0 : ℝ), ξ) := by
    refine Prod.ext ?_ ?_
    · simp [û, n, timeAxis, ξ]
    · simp [û, n, timeAxis, ξ]
  have hysplit : y = y.1 • û + ((0 : ℝ), η) := by
    refine Prod.ext ?_ ?_
    · simp [û, n, timeAxis, η]
    · simp [û, n, timeAxis, η]
  have hξsum := spatial_eq_sum_projected (b := b) hν hξν
  have hηsum := spatial_eq_sum_projected (b := b) hν hην
  have hspat : C ((0 : ℝ), ξ) û ((0 : ℝ), η) û = 0 := by
    rw [hξsum, hηsum]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine sum_eq_zero fun _ _ => ?_
    rw [mul_eq_zero]; right
    refine sum_eq_zero fun _ _ => ?_
    rw [mul_eq_zero]; right
    simp [hscreen]
  have hCxy : C x û y û = 0 := by
    rw [hxsplit, hysplit]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have h1 : C û û û û = 0 := hC.apply_eq_zero_of_eq_left û û û
    have h2 : C û û ((0 : ℝ), η) û = 0 := hC.apply_eq_zero_of_eq_left û _ _
    have h3 : C ((0 : ℝ), ξ) û û û = 0 := hC.apply_eq_zero_of_eq_right _ _ û
    simp [hspat, h1, h2, h3]
  rw [hkû]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hCxy, mul_zero]

end DiamondRigidity
