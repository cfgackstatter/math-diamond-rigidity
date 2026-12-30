/-
Copyright (c) 2026 Christoph Gackstatter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christoph Gackstatter
-/
module

public import DiamondRigidity.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Restriction to the null cone

If a vacuum quartic `a C² + b K(u) + c E(u)` vanishes for every unit timelike `u`, then
`E` vanishes on null vectors.
-/

@[expose] public section

open scoped RealInnerProductSpace Polynomial

namespace DiamondRigidity

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι]

variable (b : OrthonormalBasis ι ℝ W)

/-- Homogeneous form of the vacuum quartic. -/
noncomputable def vacuumQuartic (C : Tensor₄ W) (a coeffB c : ℝ) (v : ℝ × W) : ℝ :=
  a * weylSq b C * lorentz v v ^ 2 - coeffB * weylK b C v * lorentz v v + c * weylE b C v

theorem vacuumQuartic_smul (C : Tensor₄ W) (a coeffB c r : ℝ) (v : ℝ × W) :
    vacuumQuartic b C a coeffB c (r • v) = r ^ 4 * vacuumQuartic b C a coeffB c v := by
  simp only [vacuumQuartic, weylK_smul, weylE_smul, lorentz_smul_smul]
  ring

theorem vacuumQuartic_of_unit (C : Tensor₄ W) (a coeffB c : ℝ) {u : ℝ × W}
    (hu : lorentz u u = -1) :
    vacuumQuartic b C a coeffB c u =
      a * weylSq b C + coeffB * weylK b C u + c * weylE b C u := by
  unfold vacuumQuartic
  rw [hu]
  ring

theorem vacuumQuartic_eq_zero_of_timelike (C : Tensor₄ W) {a coeffB c : ℝ}
    (h : ∀ u, lorentz u u = -1 → a * weylSq b C + coeffB * weylK b C u + c * weylE b C u = 0)
    {v : ℝ × W} (hv : lorentz v v < 0) : vacuumQuartic b C a coeffB c v = 0 := by
  have hs0 : 0 < Real.sqrt (-lorentz v v) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : Real.sqrt (-lorentz v v) ^ 2 = -lorentz v v := Real.sq_sqrt (by linarith)
  have hu : lorentz ((Real.sqrt (-lorentz v v))⁻¹ • v) ((Real.sqrt (-lorentz v v))⁻¹ • v)
      = -1 := by
    have hne : lorentz v v ≠ 0 := hv.ne
    rw [lorentz_smul_smul, inv_pow, hs2]
    field_simp
  have key := h _ hu
  rw [← vacuumQuartic_of_unit (b := b) (C := C) (a := a) (coeffB := coeffB) (c := c) hu] at key
  have hscale := vacuumQuartic_smul b C a coeffB c (Real.sqrt (-lorentz v v))⁻¹ v
  rw [hscale] at key
  have hpow : (Real.sqrt (-lorentz v v))⁻¹ ^ 4 ≠ 0 := by positivity
  exact (mul_eq_zero.mp key).resolve_left hpow

theorem exists_timelike_shift (k : ℝ × W) (hk : lorentz k k = 0) {ε : ℝ} (hε : ε ≠ 0) :
    lorentz (k + ε • timeAxis) (k + ε • timeAxis) < 0 ∨
      lorentz (k + (-ε) • timeAxis) (k + (-ε) • timeAxis) < 0 := by
  have hform (δ : ℝ) :
      lorentz (k + δ • timeAxis) (k + δ • timeAxis) =
        2 * δ * lorentz k timeAxis - δ ^ 2 := by
    have h := lorentz_comb (timeAxis : ℝ × W) k δ 1
    simp only [one_smul] at h
    rw [add_comm k, h, hk, lorentz_timeAxis, one_pow, mul_one, lorentz_symm]
    ring
  have s1 := hform ε
  have s2 := hform (-ε)
  have hsum :
      (2 * ε * lorentz k timeAxis - ε ^ 2)
        + (2 * (-ε) * lorentz k timeAxis - (-ε) ^ 2) = -2 * ε ^ 2 := by
    ring
  have hneg : -2 * ε ^ 2 < 0 := by nlinarith [sq_pos_of_ne_zero hε]
  rw [s1, s2]
  have hlt :
      (2 * ε * lorentz k timeAxis - ε ^ 2)
        + (2 * (-ε) * lorentz k timeAxis - (-ε) ^ 2) < 0 := by
    rw [hsum]; exact hneg
  by_cases hA : 2 * ε * lorentz k timeAxis - ε ^ 2 < 0
  · exact Or.inl hA
  · right
    nlinarith

/-- The two endpoints of the segment from `v₀` to `v₀ + ε v₁`. -/
noncomputable def lineVec (v0 v1 : ℝ × W) (i : Fin 2) : ℝ × W :=
  if i = 0 then v0 else v1

theorem add_eq_sum_lineVec (v0 v1 : ℝ × W) (ε : ℝ) :
    v0 + ε • v1 = ∑ i : Fin 2, ε ^ (i : ℕ) • lineVec v0 v1 i := by
  simp [Fin.sum_univ_two, lineVec, pow_zero, pow_one, one_smul]

/-- The polynomial `ε ↦ C(x₀ + ε x₁, y₀ + ε y₁, z₀ + ε z₁, w₀ + ε w₁)`. -/
noncomputable def linePoly (C : Tensor₄ W) (x0 x1 y0 y1 z0 z1 w0 w1 : ℝ × W) : ℝ[X] :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
    Polynomial.C (C (lineVec x0 x1 i) (lineVec y0 y1 j) (lineVec z0 z1 k) (lineVec w0 w1 l)) *
      Polynomial.X ^ ((i : ℕ) + (j : ℕ) + (k : ℕ) + (l : ℕ))

theorem eval_linePoly (C : Tensor₄ W) (x0 x1 y0 y1 z0 z1 w0 w1 : ℝ × W) (ε : ℝ) :
    (linePoly C x0 x1 y0 y1 z0 z1 w0 w1).eval ε =
      C (x0 + ε • x1) (y0 + ε • y1) (z0 + ε • z1) (w0 + ε • w1) := by
  have hsum :
      (linePoly C x0 x1 y0 y1 z0 z1 w0 w1).eval ε =
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
          C (lineVec x0 x1 i) (lineVec y0 y1 j) (lineVec z0 z1 k) (lineVec w0 w1 l) *
            ε ^ ((i : ℕ) + (j : ℕ) + (k : ℕ) + (l : ℕ)) := by
    unfold linePoly
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hexp :
      C (x0 + ε • x1) (y0 + ε • y1) (z0 + ε • z1) (w0 + ε • w1) =
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
          ε ^ ((i : ℕ) + (j : ℕ) + (k : ℕ) + (l : ℕ)) *
            C (lineVec x0 x1 i) (lineVec y0 y1 j) (lineVec z0 z1 k) (lineVec w0 w1 l) := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, lineVec, hne, ite_true, ite_false, Fin.val_zero, Fin.val_one,
      Nat.zero_add, Nat.add_zero, pow_zero, pow_one, one_mul]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hsum, hexp]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _

noncomputable def weylEPoly (C : Tensor₄ W) (k t : ℝ × W) : ℝ[X] :=
  ∑ a, ∑ c,
    Polynomial.C (sign a * sign c) *
      linePoly C (frame b a) 0 k t (frame b c) 0 k t ^ 2

theorem eval_weylEPoly (C : Tensor₄ W) (k t : ℝ × W) (ε : ℝ) :
    (weylEPoly b C k t).eval ε = weylE b C (k + ε • t) := by
  unfold weylEPoly weylE
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    eval_linePoly, add_zero, smul_zero]

noncomputable def weylKPoly (C : Tensor₄ W) (k t : ℝ × W) : ℝ[X] :=
  ∑ c, ∑ d, ∑ e,
    Polynomial.C (sign c * sign d * sign e) *
      linePoly C k t (frame b c) 0 (frame b d) 0 (frame b e) 0 ^ 2

theorem eval_weylKPoly (C : Tensor₄ W) (k t : ℝ × W) (ε : ℝ) :
    (weylKPoly b C k t).eval ε = weylK b C (k + ε • t) := by
  unfold weylKPoly weylK
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    eval_linePoly, add_zero, smul_zero]

noncomputable def lorentzPoly (k t : ℝ × W) : ℝ[X] :=
  Polynomial.C (lorentz k k) + Polynomial.C (2 * lorentz k t) * Polynomial.X +
    Polynomial.C (lorentz t t) * Polynomial.X ^ 2

theorem eval_lorentzPoly (k t : ℝ × W) (ε : ℝ) :
    (lorentzPoly k t).eval ε = lorentz (k + ε • t) (k + ε • t) := by
  have h := lorentz_comb k t 1 ε
  simp only [one_smul] at h
  rw [lorentzPoly, h]
  simp [pow_two]
  ring

noncomputable def vacuumQuarticPoly (C : Tensor₄ W) (a coeffB c : ℝ) (k t : ℝ × W) : ℝ[X] :=
  Polynomial.C (a * weylSq b C) * lorentzPoly k t ^ 2
    - Polynomial.C coeffB * weylKPoly b C k t * lorentzPoly k t
    + Polynomial.C c * weylEPoly b C k t

theorem eval_vacuumQuarticPoly (C : Tensor₄ W) (a coeffB c : ℝ) (k t : ℝ × W) (ε : ℝ) :
    (vacuumQuarticPoly b C a coeffB c k t).eval ε =
      vacuumQuartic b C a coeffB c (k + ε • t) := by
  unfold vacuumQuarticPoly vacuumQuartic
  simp [eval_lorentzPoly, eval_weylKPoly, eval_weylEPoly, Polynomial.eval_sub]

/-- Restriction: a vacuum quartic that vanishes on the unit timelike hyperboloid vanishes
on the null cone, in the `E` term. -/
theorem weylE_eq_zero_of_timelike (C : Tensor₄ W) {a coeffB c : ℝ} (hc : c ≠ 0)
    (h : ∀ u, lorentz u u = -1 → a * weylSq b C + coeffB * weylK b C u + c * weylE b C u = 0)
    (k : ℝ × W) (hk : lorentz k k = 0) : weylE b C k = 0 := by
  set t : ℝ × W := timeAxis
  set p : ℝ[X] := vacuumQuarticPoly b C a coeffB c k t
  set q : ℝ[X] := p * p.comp (-Polynomial.X)
  have hp (ε : ℝ) : p.eval ε = vacuumQuartic b C a coeffB c (k + ε • t) :=
    eval_vacuumQuarticPoly b C a coeffB c k t ε
  have hroot (n : ℕ) : q.IsRoot (n + 1 : ℝ) := by
    have hε : (n + 1 : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hQ : p.IsRoot (n + 1 : ℝ) ∨ p.IsRoot (-(n + 1 : ℝ)) := by
      rcases exists_timelike_shift k hk hε with ht | ht
      · exact Or.inl <| (Polynomial.IsRoot.def).2 <| by
          rw [hp]
          exact vacuumQuartic_eq_zero_of_timelike b C h ht
      · exact Or.inr <| (Polynomial.IsRoot.def).2 <| by
          rw [hp]
          exact vacuumQuartic_eq_zero_of_timelike b C h ht
    have hz : p.eval (n + 1 : ℝ) * p.eval (-(n + 1 : ℝ)) = 0 := mul_eq_zero.mpr hQ
    rw [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_comp]
    convert hz using 2
    simp
  have hq0 : q = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot q <|
      Set.infinite_of_injective_forall_mem
        (fun n m hnm => by
          have : n + 1 = m + 1 := by exact_mod_cast hnm
          omega)
        fun n => hroot n
  have hp0 : p.eval 0 = 0 := by
    have : q.eval 0 = 0 := by simp [hq0]
    rw [Polynomial.eval_mul, Polynomial.eval_comp] at this
    have hx : (-Polynomial.X).eval (0 : ℝ) = 0 := by simp
    rw [hx] at this
    nlinarith
  have hQ0 : vacuumQuartic b C a coeffB c k = 0 := by
    simpa [hp, add_zero, zero_smul] using hp0
  have hE : c * weylE b C k = 0 := by
    simpa [vacuumQuartic, hk] using hQ0
  exact (mul_eq_zero.mp hE).resolve_left hc

end DiamondRigidity
