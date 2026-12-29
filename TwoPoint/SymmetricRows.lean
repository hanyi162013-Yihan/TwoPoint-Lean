import TwoPoint.BlockLaw

/-! Lemma 9.1, symmetric case. Work in unscaled coordinates and
square the two sides. The event for a single row also admits a trivial
bound with a uniform prefactor. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B : ℝ} (s : Sample B)

def blockShift (I : Finset (Fin s.n)) (u y : Fin s.n → ℝ) (X : I × I → ℝ) (i : I) :=
  y i.val - ∑ k : I, u k.val * X (min i k,max i k)

theorem partial_energy (I : Finset (Fin s.n)) (u y : Fin s.n → ℝ) (ω : s.Ω) :
    rowEnergy (fun j : ↥Iᶜ => u j.val)
      (blockShift s I u y (fun p => ω (p.1.val,p.2.val)))
      (fun i j => s.matrix ω i.val j.val) ≤
    rowEnergy u y (fun i j => s.matrix ω i j) := by
  let f := fun i => (rowForm u (fun j => s.matrix ω i j)-y i)^2
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s := I) (f := f) fun i => sq_nonneg _)
  rw [← sum_coe_sort]
  apply sum_le_sum
  intro i _
  have hd : ∀ k : I, ω ((min i k).val,(max i k).val) = s.matrix ω i.val k.val :=
    fun k => rfl
  unfold f rowForm blockShift
  simp only [hd]
  rw [sum_coe_sort Iᶜ (fun j => u j*s.matrix ω i.val j),
    sum_coe_sort I (fun k => u k*s.matrix ω i.val k),
    ← sum_compl_add_sum I (fun j => u j*s.matrix ω i.val j)]
  exact le_of_eq (by ring)

theorem symmetric_rows_large (hn : 2 ≤ s.n) {u : Fin s.n → ℝ}
    (hu : 0 < ∑ i, (u i)^2) (y : Fin s.n → ℝ) :
    s.μ.real {ω | rowEnergy u y (fun i j => s.matrix ω i j) ≤
      smallConst B/96 * s.N * ∑ i, (u i)^2} ≤ err (smallConst B/12) s.N := by
  obtain ⟨I,hI,hhalf⟩ := choose_half u hn
  let v := fun j : ↥Iᶜ => u j.val
  have hv : ∑ i, (u i)^2 ≤ 2*∑ j, (v j)^2 := by
    unfold v
    rw [sum_coe_sort Iᶜ (fun i => (u i)^2)]
    exact hhalf
  have hv' : 0 < ∑ j, (v j)^2 := by linarith
  let M : ℝ := Fintype.card I
  have hm : s.N ≤ 3*M := by
    unfold M
    rw [Fintype.card_coe]
    exact_mod_cast hI
  have hc := (smallConst_bounds B).1
  let P := iid s.law (I × I)
  let Q := rows s.law I ↥Iᶜ
  let S : Set ((I × I → ℝ) × (I → ↥Iᶜ → ℝ)) :=
    {z | rowEnergy v (blockShift s I u y z.1) z.2 ≤ smallConst B/16 * M * ∑ j, (v j)^2}
  have hs : MeasurableSet S := by
    unfold S rowEnergy rowForm blockShift
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hp : (P.prod Q).real S ≤ err (smallConst B/4) M :=
    product_probability hs (err_pos _ _).le (fun X => independent_rows s.law hv' (blockShift s I u y X))
  apply le_trans _ (hp.trans (exp_le_exp.mpr (by nlinarith)))
  apply le_trans _ (preimage_prob (block_independence s I) S (measure_ne_top (P.prod Q) S))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  apply (partial_energy s I u y ω).trans
  apply le_trans (show rowEnergy u y (fun i j => s.matrix ω i j) ≤
    smallConst B/96 * s.N * ∑ i, (u i)^2 from hω)
  have hm' : 0 ≤ M := by unfold M; positivity
  have hmul := mul_le_mul hm hv hu.le (by positivity)
  linarith [mul_le_mul_of_nonneg_left hmul hc.le]

theorem symmetric_rows {u : Fin s.n → ℝ} (hu : 0 < ∑ i, (u i)^2) (y : Fin s.n → ℝ) :
    s.μ.real {ω | rowEnergy u y (fun i j => s.matrix ω i j) ≤
      smallConst B/96 * s.N * ∑ i, (u i)^2} ≤ 2*err (smallConst B/12) s.N := by
  by_cases hn : 2 ≤ s.n
  · exact (symmetric_rows_large s hn hu y).trans
      (le_mul_of_one_le_left (err_pos _ _).le (by norm_num))
  have h1 : s.N = 1 := by exact_mod_cast (show s.n = 1 by have := s.pos; omega)
  apply measureReal_le_one.trans
  rw [h1]
  unfold err
  linarith [(smallConst_bounds B).2, Real.add_one_le_exp (-(smallConst B/12)*1)]

end TwoPoint
