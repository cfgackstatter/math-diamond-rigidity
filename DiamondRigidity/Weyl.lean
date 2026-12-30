/-
Copyright (c) 2026 Christoph Gackstatter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christoph Gackstatter
-/
module

public import DiamondRigidity.Defs

/-!
# Screen vanishing and the null lemma

Vanishing of `E(k)` on a null vector is vanishing of `C` on the screen of `k`. An algebraic
Weyl tensor that vanishes on every screen is zero in dimension at least 4.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace DiamondRigidity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι]

variable (b : OrthonormalBasis ι ℝ W)

theorem inner_basis_self (i : ι) : ⟪b i, b i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]

theorem inner_basis_ortho {i j : ι} (hij : i ≠ j) : ⟪b i, b j⟫ = 0 :=
  b.orthonormal.2 hij

theorem time_add_unit_spatial_null (i : ι) :
    lorentz (timeAxis + frame b (some i)) (timeAxis + frame b (some i)) = 0 := by
  simp [lorentz, timeAxis, frame]

theorem time_sub_unit_spatial_null (i : ι) :
    lorentz (timeAxis - frame b (some i)) (timeAxis - frame b (some i)) = 0 := by
  simp [lorentz, timeAxis, frame, sub_eq_add_neg]

theorem lorentz_time_add_spatial {i j : ι} (hij : i ≠ j) :
    lorentz (timeAxis + frame b (some i)) (frame b (some j)) = 0 := by
  simp [lorentz, timeAxis, frame, inner_basis_ortho b hij]

theorem lorentz_time_sub_spatial {i j : ι} (hij : i ≠ j) :
    lorentz (timeAxis - frame b (some i)) (frame b (some j)) = 0 := by
  simp [lorentz, timeAxis, frame, sub_eq_add_neg, inner_basis_ortho b hij]

theorem weyl_add_expand (C : Tensor₄ W) (t n x y : ℝ × W) :
    C (t + n) x (t + n) y =
      C t x t y + C t x n y + C n x t y + C n x n y := by
  simp [map_add, LinearMap.add_apply]
  abel

theorem weyl_sub_expand (C : Tensor₄ W) (t n x y : ℝ × W) :
    C (t - n) x (t - n) y =
      C t x t y - C t x n y - C n x t y + C n x n y := by
  simp only [sub_eq_add_neg]
  rw [weyl_add_expand, ← neg_one_smul (R := ℝ) n]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- For a unit spatial basis vector `n = e_k` and spatial basis vectors `x, y ⊥ n`,
`C(t,x,t,y) + C(n,x,n,y) = 0`. -/
theorem electric_plus_spatial (C : Tensor₄ W)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0)
    (k : ι) {p q : ι} (hp : p ≠ k) (hq : q ≠ k) :
    C timeAxis (frame b (some p)) timeAxis (frame b (some q)) +
        C (frame b (some k)) (frame b (some p)) (frame b (some k)) (frame b (some q)) = 0 := by
  have hP := h _ (time_add_unit_spatial_null b k) _ _
    (lorentz_time_add_spatial (i := k) (j := p) b (Ne.symm hp))
    (lorentz_time_add_spatial (i := k) (j := q) b (Ne.symm hq))
  have hM := h _ (time_sub_unit_spatial_null b k) _ _
    (lorentz_time_sub_spatial (i := k) (j := p) b (Ne.symm hp))
    (lorentz_time_sub_spatial (i := k) (j := q) b (Ne.symm hq))
  rw [weyl_add_expand] at hP
  rw [weyl_sub_expand] at hM
  linear_combination (1 / 2) * hP + (1 / 2) * hM

/-- The electric part `C(t, e_i, t, e_j)` vanishes. -/
theorem electric_basis_eq_zero (C : Tensor₄ W) (hC : IsWeyl b C)
    (hd : 3 ≤ Fintype.card ι)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0)
    (i j : ι) : C timeAxis (frame b (some i)) timeAxis (frame b (some j)) = 0 := by
  classical
  set Eij := C timeAxis (frame b (some i)) timeAxis (frame b (some j))
  have htr := hC.trace (frame b (some i)) (frame b (some j))
  have hsum : -Eij + ∑ k, C (frame b (some k)) (frame b (some i)) (frame b (some k))
        (frame b (some j)) = 0 := by
    simpa [sign, frame, Fintype.sum_option, timeAxis, Eij] using htr
  have hii : C (frame b (some i)) (frame b (some i)) (frame b (some i)) (frame b (some j)) = 0 :=
    hC.apply_eq_zero_of_eq_left _ _ _
  have hjj : C (frame b (some j)) (frame b (some i)) (frame b (some j)) (frame b (some j)) = 0 :=
    hC.apply_eq_zero_of_eq_right _ _ _
  have hterm (k : ι) (hk : k ≠ i) (hkj : k ≠ j) :
      C (frame b (some k)) (frame b (some i)) (frame b (some k)) (frame b (some j)) = -Eij := by
    have := electric_plus_spatial b C h k (p := i) (q := j) (Ne.symm hk) (Ne.symm hkj)
    linarith
  by_cases hij : i = j
  · subst hij
    have hcount :
        ∑ k, C (frame b (some k)) (frame b (some i)) (frame b (some k)) (frame b (some i)) =
          ∑ k ∈ Finset.univ.erase i, -Eij := by
      rw [← Finset.add_sum_erase (a := i) Finset.univ _ (Finset.mem_univ i)]
      simp only [hii, zero_add]
      exact Finset.sum_congr rfl fun k hk =>
        hterm k (Finset.ne_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
    have hcard : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      have : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
        simp [Finset.card_erase_of_mem]
      have hpos : 1 ≤ Fintype.card ι := le_trans (by decide : 1 ≤ 3) hd
      rw [this, Nat.cast_sub hpos]
      simp
    rw [hcount, Finset.sum_const, nsmul_eq_mul, hcard] at hsum
    have hN : (Fintype.card ι : ℝ) ≠ 0 := by
      have : (0 : ℕ) < Fintype.card ι := Nat.lt_of_succ_le (le_trans (by decide : 1 ≤ 3) hd)
      exact_mod_cast this.ne'
    have : -((Fintype.card ι : ℝ) * Eij) = 0 := by
      convert hsum using 1
      ring
    exact (mul_eq_zero.mp (by nlinarith)).resolve_left hN
  · have hj : j ∈ Finset.univ.erase i := by
      simp [Finset.mem_erase, Ne.symm hij]
    have hcount :
        ∑ k, C (frame b (some k)) (frame b (some i)) (frame b (some k)) (frame b (some j)) =
          ∑ k ∈ (Finset.univ.erase i).erase j, -Eij := by
      rw [← Finset.add_sum_erase (a := i) Finset.univ _ (Finset.mem_univ i)]
      simp only [hii, zero_add]
      rw [← Finset.add_sum_erase (a := j) (Finset.univ.erase i) _ hj]
      simp only [hjj, zero_add]
      exact Finset.sum_congr rfl fun k hk =>
        hterm k ((Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1)
          (Finset.ne_of_mem_erase hk)
    have hcard : (((Finset.univ.erase i).erase j).card : ℝ) = (Fintype.card ι : ℝ) - 2 := by
      have hi : i ∈ Finset.univ := Finset.mem_univ _
      have h2 : 2 ≤ Fintype.card ι := le_trans (by decide : 2 ≤ 3) hd
      have : ((Finset.univ.erase i).erase j).card = Fintype.card ι - 2 := by
        simp [Finset.card_erase_of_mem, hi, hj]
        omega
      rw [this, Nat.cast_sub h2]
      simp
    rw [hcount, Finset.sum_const, nsmul_eq_mul, hcard] at hsum
    have hN : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
      have : (2 : ℕ) ≤ Fintype.card ι := le_trans (by decide : 2 ≤ 3) hd
      have : (1 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.lt_of_succ_le this
      linarith
    have : -(((Fintype.card ι : ℝ) - 1) * Eij) = 0 := by
      convert hsum using 1
      ring
    exact (mul_eq_zero.mp (by nlinarith)).resolve_left hN

/-- The electric part vanishes on all spatial vectors. -/
theorem electric_spatial_eq_zero (C : Tensor₄ W) (hC : IsWeyl b C)
    (hd : 3 ≤ Fintype.card ι)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0)
    {x y : ℝ × W} (hx : x.1 = 0) (hy : y.1 = 0) :
    C timeAxis x timeAxis y = 0 := by
  have hx' : x = ∑ i, coord b x (some i) • frame b (some i) := by
    have hxsum := eq_sum_frame b x
    rw [Fintype.sum_option, coord, hx, zero_smul, zero_add] at hxsum
    simpa [coord] using hxsum
  have hy' : y = ∑ j, coord b y (some j) • frame b (some j) := by
    have hysum := eq_sum_frame b y
    rw [Fintype.sum_option, coord, hy, zero_smul, zero_add] at hysum
    simpa [coord] using hysum
  rw [hx', hy']
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun _ _ => ?_
  rw [mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun _ _ => ?_
  simp [electric_basis_eq_zero b C hC hd h]

theorem time_add_spatial_null {n : ℝ × W} (hn : n.1 = 0) (hnn : ⟪n.2, n.2⟫ = 1) :
    lorentz (timeAxis + n) (timeAxis + n) = 0 := by
  simp [lorentz, timeAxis, hn]
  rw [← real_inner_self_eq_norm_sq, hnn]
  ring

theorem time_sub_spatial_null {n : ℝ × W} (hn : n.1 = 0) (hnn : ⟪n.2, n.2⟫ = 1) :
    lorentz (timeAxis - n) (timeAxis - n) = 0 := by
  simp [lorentz, timeAxis, sub_eq_add_neg, hn]
  rw [← real_inner_self_eq_norm_sq, hnn]
  ring

theorem lorentz_time_add_of_spatial_ortho {n x : ℝ × W}
    (hn : n.1 = 0) (hx : x.1 = 0) (hxn : ⟪n.2, x.2⟫ = 0) :
    lorentz (timeAxis + n) x = 0 := by
  simp [lorentz, timeAxis, hn, hx, hxn]

theorem lorentz_time_sub_of_spatial_ortho {n x : ℝ × W}
    (hn : n.1 = 0) (hx : x.1 = 0) (hxn : ⟪n.2, x.2⟫ = 0) :
    lorentz (timeAxis - n) x = 0 := by
  simp [lorentz, timeAxis, sub_eq_add_neg, hn, hx, hxn]

/-- `C(t,x,t,y) + C(n,x,n,y) = 0` for a unit spatial `n` and spatial `x, y ⊥ n`. -/
theorem electric_plus_spatial_vec (C : Tensor₄ W)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0)
    {n x y : ℝ × W} (hn : n.1 = 0) (hnn : ⟪n.2, n.2⟫ = 1)
    (hx : x.1 = 0) (hy : y.1 = 0) (hxn : ⟪n.2, x.2⟫ = 0) (hyn : ⟪n.2, y.2⟫ = 0) :
    C timeAxis x timeAxis y + C n x n y = 0 := by
  have hP := h _ (time_add_spatial_null hn hnn) _ _
    (lorentz_time_add_of_spatial_ortho hn hx hxn)
    (lorentz_time_add_of_spatial_ortho hn hy hyn)
  have hM := h _ (time_sub_spatial_null hn hnn) _ _
    (lorentz_time_sub_of_spatial_ortho hn hx hxn)
    (lorentz_time_sub_of_spatial_ortho hn hy hyn)
  rw [weyl_add_expand] at hP
  rw [weyl_sub_expand] at hM
  linear_combination (1 / 2) * hP + (1 / 2) * hM

theorem spatial_sectional_eq_zero (C : Tensor₄ W) (hC : IsWeyl b C)
    (hd : 3 ≤ Fintype.card ι)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0)
    {n x y : ℝ × W} (hn : n.1 = 0) (hnn : ⟪n.2, n.2⟫ = 1)
    (hx : x.1 = 0) (hy : y.1 = 0) (hxn : ⟪n.2, x.2⟫ = 0) (hyn : ⟪n.2, y.2⟫ = 0) :
    C n x n y = 0 := by
  have := electric_plus_spatial_vec C h hn hnn hx hy hxn hyn
  have hE := electric_spatial_eq_zero b C hC hd h hx hy
  linarith

/-- `C(n, x, n, z) = 0` for a unit spatial `n` and all spatial `x, z`. -/
theorem spatial_C_n_eq_zero (C : Tensor₄ W) (hC : IsWeyl b C)
    (hd : 3 ≤ Fintype.card ι)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0)
    {n x z : ℝ × W} (hn : n.1 = 0) (hnn : ⟪n.2, n.2⟫ = 1)
    (hx : x.1 = 0) (hz : z.1 = 0) : C n x n z = 0 := by
  set xp := x - ⟪n.2, x.2⟫ • n
  set zp := z - ⟪n.2, z.2⟫ • n
  have hx' : x = ⟪n.2, x.2⟫ • n + xp := by simp [xp]
  have hz' : z = ⟪n.2, z.2⟫ • n + zp := by simp [zp]
  have hxp0 : xp.1 = 0 := by simp [xp, hx, hn, Prod.fst_sub, Prod.smul_fst]
  have hzp0 : zp.1 = 0 := by simp [zp, hz, hn, Prod.fst_sub, Prod.smul_fst]
  have hxpn : ⟪n.2, xp.2⟫ = 0 := by
    simp [xp, Prod.snd_sub, Prod.smul_snd, inner_sub_right, real_inner_smul_right]
    rw [← real_inner_self_eq_norm_sq, hnn]
    ring
  have hzpn : ⟪n.2, zp.2⟫ = 0 := by
    simp [zp, Prod.snd_sub, Prod.smul_snd, inner_sub_right, real_inner_smul_right]
    rw [← real_inner_self_eq_norm_sq, hnn]
    ring
  have hsec : C n xp n zp = 0 :=
    spatial_sectional_eq_zero b C hC hd h hn hnn hxp0 hzp0 hxpn hzpn
  have hn1 : C n n n n = 0 := hC.apply_eq_zero_of_eq_left n n n
  have hn2 : C n n n zp = 0 := hC.apply_eq_zero_of_eq_left n n zp
  have hn3 : C n xp n n = 0 := hC.apply_eq_zero_of_eq_right n xp n
  rw [hx', hz']
  simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hn1, hn2, hn3,
    hsec]

/-- `C(x,y,z,y) = 0` for spatial vectors. -/
theorem spatial_repeat_eq_zero (C : Tensor₄ W) (hC : IsWeyl b C)
    (hd : 3 ≤ Fintype.card ι)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0)
    {x y z : ℝ × W} (hx : x.1 = 0) (hy : y.1 = 0) (hz : z.1 = 0) :
    C x y z y = 0 := by
  rw [hC.pair_screen]
  by_cases hy0 : y.2 = 0
  · have : y = 0 := Prod.ext hy hy0
    simp [this, map_zero]
  have hy2 : 0 < ⟪y.2, y.2⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy0))
  set n : ℝ × W := (Real.sqrt ⟪y.2, y.2⟫)⁻¹ • y
  have hn0 : n.1 = 0 := by simp [n, hy, Prod.smul_fst]
  have hspos : 0 < Real.sqrt ⟪y.2, y.2⟫ := Real.sqrt_pos.mpr hy2
  have hnn : ⟪n.2, n.2⟫ = 1 := by
    have hn2 : n.2 = (Real.sqrt ⟪y.2, y.2⟫)⁻¹ • y.2 := by simp [n, Prod.smul_snd]
    rw [hn2, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two, inv_pow,
      Real.sq_sqrt hy2.le]
    field_simp
  have hy_eq : y = Real.sqrt ⟪y.2, y.2⟫ • n := by
    simp only [n, smul_smul]
    field_simp
    simp
  rw [hy_eq]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have := spatial_C_n_eq_zero b C hC hd h hn0 hnn hx hz
  simp [this]

/-- Spatial components of a Weyl tensor vanish. -/
theorem spatial_weyl_eq_zero (C : Tensor₄ W) (hC : IsWeyl b C)
    (hd : 3 ≤ Fintype.card ι)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0)
    {x y z w : ℝ × W} (hx : x.1 = 0) (hy : y.1 = 0) (hz : z.1 = 0) (hw : w.1 = 0) :
    C x y z w = 0 := by
  have polar (v0 v1 v2 v3 : ℝ × W) (h0 : v0.1 = 0) (h1 : v1.1 = 0) (h2 : v2.1 = 0)
      (h3 : v3.1 = 0) : C v0 v1 v2 v3 + C v0 v3 v2 v1 = 0 := by
    have hsum := spatial_repeat_eq_zero (b := b) C hC hd h h0
      (show (v1 + v3).1 = 0 by simp [h1, h3]) h2
    simp only [map_add, LinearMap.add_apply] at hsum
    have hb2 := spatial_repeat_eq_zero (b := b) C hC hd h h0 h1 h2
    have hd2 := spatial_repeat_eq_zero (b := b) C hC hd h h0 h3 h2
    linarith
  have hrel : C x y z w = -C x w z y := by linarith [polar x y z w hx hy hz hw]
  have h2 : C x z w y = C x y z w := by
    have hr : C x z w y = -C x y w z := by linarith [polar x z w y hx hz hw hy]
    rw [hr, hC.antisymm₂ x y w z]
    ring
  have h3 : C x w y z = C x y z w := by
    have hr : C x w y z = -C x z y w := by linarith [polar x w y z hx hw hy hz]
    rw [hr, hC.antisymm₂ x z y w, h2]
    ring
  have hcyc := hC.cyclic x y z w
  have : 3 * C x y z w = 0 := by linear_combination hcyc + h2.symm + h3.symm
  exact (mul_eq_zero.mp this).resolve_left three_ne_zero

/-- `C(t,x,n,y) + C(t,y,n,x) = 0` for a unit spatial `n` and spatial `x, y ⊥ n`. -/
theorem magnetic_sym (C : Tensor₄ W) (hC : IsWeyl b C)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0)
    {n x y : ℝ × W} (hn : n.1 = 0) (hnn : ⟪n.2, n.2⟫ = 1)
    (hx : x.1 = 0) (hy : y.1 = 0) (hxn : ⟪n.2, x.2⟫ = 0) (hyn : ⟪n.2, y.2⟫ = 0) :
    C timeAxis x n y + C timeAxis y n x = 0 := by
  have hP := h _ (time_add_spatial_null hn hnn) _ _
    (lorentz_time_add_of_spatial_ortho hn hx hxn)
    (lorentz_time_add_of_spatial_ortho hn hy hyn)
  have hM := h _ (time_sub_spatial_null hn hnn) _ _
    (lorentz_time_sub_of_spatial_ortho hn hx hxn)
    (lorentz_time_sub_of_spatial_ortho hn hy hyn)
  rw [weyl_add_expand] at hP
  rw [weyl_sub_expand] at hM
  have hdiff : C timeAxis x n y + C n x timeAxis y = 0 := by
    linear_combination (1 / 2) * hP - (1 / 2) * hM
  rw [hC.pair n x timeAxis y] at hdiff
  exact hdiff

theorem frame_spatial_fst (i : ι) : (frame b (some i)).1 = 0 := by
  simp [frame]

theorem inner_frame_spatial {i j : ι} (hij : i ≠ j) :
    ⟪(frame b (some i)).2, (frame b (some j)).2⟫ = 0 := by
  simp [frame, inner_basis_ortho b hij]

theorem magnetic_swap {C : Tensor₄ W} (hC : IsWeyl b C)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0)
    {p q r : ι} (hp : p ≠ r) (hq : q ≠ r) :
    C timeAxis (frame b (some p)) (frame b (some r)) (frame b (some q)) +
        C timeAxis (frame b (some q)) (frame b (some r)) (frame b (some p)) = 0 :=
  magnetic_sym (b := b) C hC h (hn := frame_spatial_fst b r) (inner_basis_self b r)
    (frame_spatial_fst b p) (frame_spatial_fst b q)
    (inner_frame_spatial b hp.symm) (inner_frame_spatial b hq.symm)

theorem magnetic_basis_eq_zero (C : Tensor₄ W) (hC : IsWeyl b C)
    (_hd : 3 ≤ Fintype.card ι)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0)
    (i j k : ι) : C timeAxis (frame b (some i)) (frame b (some j)) (frame b (some k)) = 0 := by
  classical
  by_cases hjk : j = k
  · subst hjk
    exact hC.apply_eq_zero_of_eq_right _ _ _
  by_cases hij : i = j
  · subst hij
    -- `C(t, e_i, e_i, e_k) = -C(t, e_i, e_k, e_i)`, and the latter vanishes by `magnetic_swap`.
    have := magnetic_swap (b := b) hC h (p := i) (q := i) (r := k) hjk hjk
    have : 2 * C timeAxis (frame b (some i)) (frame b (some k)) (frame b (some i)) = 0 := by
      linarith
    have hki : C timeAxis (frame b (some i)) (frame b (some k)) (frame b (some i)) = 0 :=
      (mul_eq_zero.mp this).resolve_left two_ne_zero
    rw [hC.antisymm₂]
    simpa using hki
  by_cases hik : i = k
  · subst hik
    have := magnetic_swap (b := b) hC h (p := i) (q := i) (r := j) hij hij
    have : 2 * C timeAxis (frame b (some i)) (frame b (some j)) (frame b (some i)) = 0 := by
      linarith
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  -- Distinct indices: cyclic identity plus two swaps.
  have h1 := magnetic_swap (b := b) hC h (p := i) (q := k) (r := j) hij (Ne.symm hjk)
  have h2 := magnetic_swap (b := b) hC h (p := i) (q := j) (r := k) hik hjk
  have h3 := hC.antisymm₂ timeAxis (frame b (some i)) (frame b (some j)) (frame b (some k))
  have hcyc := hC.cyclic timeAxis (frame b (some i)) (frame b (some j)) (frame b (some k))
  -- From `h2`: `H_ijk + H_kji = 0` wait: magnetic_swap p=i q=j r=k is
  -- `C(t, e_i, e_k, e_j) + C(t, e_j, e_k, e_i) = 0`.
  -- From `h3`: `H_ijk = -C(t, e_i, e_k, e_j)`.
  have hA : C timeAxis (frame b (some j)) (frame b (some k)) (frame b (some i)) =
      C timeAxis (frame b (some i)) (frame b (some j)) (frame b (some k)) := by
    have : C timeAxis (frame b (some i)) (frame b (some k)) (frame b (some j)) =
        -C timeAxis (frame b (some i)) (frame b (some j)) (frame b (some k)) :=
      (neg_eq_iff_eq_neg.mp h3.symm)
    linarith
  have hB : C timeAxis (frame b (some k)) (frame b (some i)) (frame b (some j)) =
      C timeAxis (frame b (some i)) (frame b (some j)) (frame b (some k)) := by
    -- `h1`: C(t,e_i,e_j,e_k)+C(t,e_k,e_j,e_i)=0 so C(t,e_k,e_j,e_i)=-H_ijk
    -- antisymm₂: C(t,e_k,e_i,e_j)=-C(t,e_k,e_j,e_i)=H_ijk
    have h1' : C timeAxis (frame b (some k)) (frame b (some j)) (frame b (some i)) =
        -C timeAxis (frame b (some i)) (frame b (some j)) (frame b (some k)) := by linarith
    rw [hC.antisymm₂, h1']
    ring
  have : 3 * C timeAxis (frame b (some i)) (frame b (some j)) (frame b (some k)) = 0 := by
    linear_combination hcyc + hA.symm + hB.symm
  exact (mul_eq_zero.mp this).resolve_left three_ne_zero

theorem magnetic_spatial_eq_zero (C : Tensor₄ W) (hC : IsWeyl b C)
    (hd : 3 ≤ Fintype.card ι)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0)
    {x y z : ℝ × W} (hx : x.1 = 0) (hy : y.1 = 0) (hz : z.1 = 0) :
    C timeAxis x y z = 0 := by
  have hx' : x = ∑ i, coord b x (some i) • frame b (some i) := by
    have hxsum := eq_sum_frame b x
    rw [Fintype.sum_option, coord, hx, zero_smul, zero_add] at hxsum
    simpa [coord] using hxsum
  have hy' : y = ∑ j, coord b y (some j) • frame b (some j) := by
    have hysum := eq_sum_frame b y
    rw [Fintype.sum_option, coord, hy, zero_smul, zero_add] at hysum
    simpa [coord] using hysum
  have hz' : z = ∑ k, coord b z (some k) • frame b (some k) := by
    have hzsum := eq_sum_frame b z
    rw [Fintype.sum_option, coord, hz, zero_smul, zero_add] at hzsum
    simpa [coord] using hzsum
  rw [hx', hy', hz']
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun _ _ => ?_
  rw [mul_eq_zero]; right
  refine Finset.sum_eq_zero fun _ _ => ?_
  rw [mul_eq_zero]; right
  refine Finset.sum_eq_zero fun _ _ => ?_
  simp [magnetic_basis_eq_zero b C hC hd h]

theorem split_time_spatial (p : ℝ × W) : p = p.1 • timeAxis + ((0 : ℝ), p.2) := by
  simp [timeAxis]

/-- Null lemma: a Weyl tensor vanishing on every screen is zero in dimension at least 4. -/
theorem weyl_eq_zero_of_null (C : Tensor₄ W) (hC : IsWeyl b C)
    (hd : 3 ≤ Fintype.card ι)
    (h : ∀ k, lorentz k k = 0 → ∀ x y, lorentz k x = 0 → lorentz k y = 0 → C k x k y = 0) :
    C = 0 := by
  refine LinearMap.ext fun v => LinearMap.ext fun w => LinearMap.ext fun x =>
    LinearMap.ext fun y => ?_
  have sp {p q r s : ℝ × W} (hp : p.1 = 0) (hq : q.1 = 0) (hr : r.1 = 0) (hs : s.1 = 0) :
      C p q r s = 0 := spatial_weyl_eq_zero b C hC hd h hp hq hr hs
  have el {p q : ℝ × W} (hp : p.1 = 0) (hq : q.1 = 0) :
      C timeAxis p timeAxis q = 0 := electric_spatial_eq_zero b C hC hd h hp hq
  have mag {p q r : ℝ × W} (hp : p.1 = 0) (hq : q.1 = 0) (hr : r.1 = 0) :
      C timeAxis p q r = 0 := magnetic_spatial_eq_zero b C hC hd h hp hq hr
  set vs : ℝ × W := ((0 : ℝ), v.2)
  set ws : ℝ × W := ((0 : ℝ), w.2)
  set xs : ℝ × W := ((0 : ℝ), x.2)
  set ys : ℝ × W := ((0 : ℝ), y.2)
  have hvs : vs.1 = 0 := rfl
  have hws : ws.1 = 0 := rfl
  have hxs : xs.1 = 0 := rfl
  have hys : ys.1 = 0 := rfl
  have hssss : C vs ws xs ys = 0 := sp hvs hws hxs hys
  have hTsss : C timeAxis ws xs ys = 0 := mag hws hxs hys
  have hsTss : C vs timeAxis xs ys = 0 := by
    rw [hC.antisymm vs timeAxis xs ys, mag hvs hxs hys]
    ring
  have hssTs : C vs ws timeAxis ys = 0 := by
    rw [hC.pair vs ws timeAxis ys, mag hys hvs hws]
  have hsssT : C vs ws xs timeAxis = 0 := by
    rw [hC.antisymm₂ vs ws xs timeAxis, hC.pair vs ws timeAxis xs, mag hxs hvs hws]
    ring
  have hTTss : C timeAxis timeAxis xs ys = 0 := hC.apply_eq_zero_of_eq_left timeAxis xs ys
  have hTsTs : C timeAxis ws timeAxis ys = 0 := el hws hys
  have hTssT : C timeAxis ws xs timeAxis = 0 := by
    rw [hC.antisymm₂ timeAxis ws xs timeAxis, el hws hxs]
    ring
  have hsTTs : C vs timeAxis timeAxis ys = 0 := by
    rw [hC.antisymm vs timeAxis timeAxis ys, el hvs hys]
    ring
  have hsTsT : C vs timeAxis xs timeAxis = 0 := by
    rw [hC.pair_screen vs timeAxis xs, el hvs hxs]
  have hssTT : C vs ws timeAxis timeAxis = 0 := hC.apply_eq_zero_of_eq_right vs ws timeAxis
  have hTTTs : C timeAxis timeAxis timeAxis ys = 0 :=
    hC.apply_eq_zero_of_eq_left timeAxis timeAxis ys
  have hTTST : C timeAxis timeAxis xs timeAxis = 0 :=
    hC.apply_eq_zero_of_eq_left timeAxis xs timeAxis
  have hTSTT : C timeAxis ws timeAxis timeAxis = 0 :=
    hC.apply_eq_zero_of_eq_right timeAxis ws timeAxis
  have hsTTT : C vs timeAxis timeAxis timeAxis = 0 :=
    hC.apply_eq_zero_of_eq_right vs timeAxis timeAxis
  have hTTTT : C timeAxis timeAxis timeAxis timeAxis = 0 :=
    hC.apply_eq_zero_of_eq_left timeAxis timeAxis timeAxis
  have hv : v = v.1 • timeAxis + vs := split_time_spatial v
  have hw : w = w.1 • timeAxis + ws := split_time_spatial w
  have hx : x = x.1 • timeAxis + xs := split_time_spatial x
  have hy : y = y.1 • timeAxis + ys := split_time_spatial y
  rw [hv, hw, hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  simp [hssss, hTsss, hsTss, hssTs, hsssT, hTTss, hTsTs, hTssT, hsTTs, hsTsT, hssTT, hTTTs, hTTST,
    hTSTT, hsTTT, hTTTT]

end DiamondRigidity



