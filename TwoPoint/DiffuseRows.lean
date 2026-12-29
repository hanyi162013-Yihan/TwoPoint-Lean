import TwoPoint.DiffuseBall
import TwoPoint.SymmetricRows
import TwoPoint.AveragePhase

/-! Expose the rectangle from almost all rows into a small set of
coordinates. The unrevealed part of each row is independent of its shift. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint
variable {B a t M : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem diffuse_rows (ν : EntryLaw B) {v : ι → ℝ} (ha : 0 < a) (hv : a ≤ ∑ i, (v i)^2)
    (ht : 0 < t) (hd : ∀ i, upperScale B * |v i| ≤ t) (y : κ → ℝ) (M : ℝ) :
    (rows ν κ ι).real {X | rowEnergy v y X ≤ M*t^2} ≤
      exp M*(diffuseMoment B a*t)^(Fintype.card κ) := by
  let P := rows ν κ ι
  let F := fun X : κ → ι → ℝ => exp (-1*(t⁻¹)^2*rowEnergy v y X)
  let f := fun i ω => exp (-1*(t⁻¹)^2*(rowForm v ω-y i)^2)
  have he : F = (fun X => ∏ i, f i (X i)) := by
    funext X
    simp only [F,f,rowEnergy,mul_sum,Real.exp_sum]
  have hi : Integrable F P := by
    rw [he]
    apply Integrable.fintype_prod
    intro i
    apply bounded_integrable (by unfold f rowForm; fun_prop)
    intro ω
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by
      rw [neg_mul,neg_mul]; exact neg_nonpos.mpr (by positivity))⟩
  have hu : (∫ X, F X ∂P) ≤ (diffuseMoment B a*t)^(Fintype.card κ) := by
    unfold P rows
    rw [he,integral_fintype_prod_eq_prod f]
    apply (prod_le_prod₀ (s := univ) (fun _ _ => integral_nonneg fun _ => (exp_pos _).le)
      (fun i _ => diffuse_laplace ν ha hv ht hd (y i))).trans
    rw [prod_const,card_univ]
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le) hi (exp (-M))
  rw [mul_comm (exp M),← div_inv_eq_mul _ (exp M),← exp_neg,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ (hm.trans hu)
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) (exp_pos _).le
  intro X hX
  apply exp_le_exp.mpr
  apply le_trans _ (mul_le_mul_of_nonpos_left hX (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))
  exact le_of_eq (by field_simp)

theorem diffuse_symmetric (s : Sample B) (I : Finset (Fin s.n)) {v : Fin s.n → ℝ}
    (ha : 0 < a) (hv : a ≤ ∑ i ∈ Iᶜ, (v i)^2)
    (ht : 0 < t) (hd : ∀ i ∈ Iᶜ, upperScale B * |v i| ≤ t) (y : Fin s.n → ℝ) :
    s.μ.real {ω | rowEnergy v y (fun i j => s.matrix ω i j) ≤ s.N*t^2} ≤
      exp s.N*(diffuseMoment B a*t)^I.card := by
  let u := fun j : ↥Iᶜ => v j.val
  have hv' : a ≤ ∑ i, (u i)^2 := by
    unfold u
    rw [sum_coe_sort Iᶜ (fun i => (v i)^2)]
    exact hv
  let P := iid s.law (I × I)
  let Q := rows s.law I ↥Iᶜ
  let S : Set ((I × I → ℝ) × (I → ↥Iᶜ → ℝ)) :=
    {z | rowEnergy u (blockShift s I v y z.1) z.2 ≤ s.N*t^2}
  have hs : MeasurableSet S := by
    unfold S rowEnergy rowForm blockShift
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hc := diffuseMoment_pos B a
  have hp : (P.prod Q).real S ≤ exp s.N*(diffuseMoment B a*t)^I.card :=
    product_probability hs (by positivity) (fun X => by
      have hh := diffuse_rows s.law ha hv' ht
        (fun i => hd _ i.property) (blockShift s I v y X) s.N
      rw [Fintype.card_coe] at hh
      exact hh)
  apply le_trans _ (hp)
  apply le_trans _ (preimage_prob (block_independence s I) S (measure_ne_top (P.prod Q) S))
  exact measureReal_mono (fun ω hω => (partial_energy s I v y ω).trans hω) (measure_ne_top _ _)
end TwoPoint
