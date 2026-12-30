import TwoPoint.BoxGaussian
/-! Widths larger than one can be omitted. Enlarging all remaining
widths to at least ε adds at most ε to the entire product. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {p : ℕ} {z : ℂ} {m : Sample B} {W : m.Ω}
  {F : Col m.n → ℂ} {A S : Finset (Fin m.n)} {i : Fin m.n}
variable {T : Operator m.n} {g d r C L : ℝ}
variable {q : ℕ} {ε : ℝ}

def projBox (m : Sample B) (W : m.Ω) (A : Finset (Fin m.n)) (y t : Fin m.n → ℝ) :=
  {X : Col m.n | ∀ i ∈ A, |pick (m.basis W i) X-y i| ≤ t i}

theorem projBox_measurable (m : Sample B) (W : m.Ω) (A : Finset (Fin m.n))
    (y t : Fin m.n → ℝ) : MeasurableSet (projBox m W A y t) := by
  unfold projBox
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (((pick_cont _).sub continuous_const).abs.measurable) measurable_const

def widths {ι : Type*} (A : Finset ι) (t : ι → ℝ) := ∏ i ∈ A, min 1 (t i)

theorem clip {t : Fin m.n → ℝ} (ht : ∀ i ∈ A, 0 ≤ t i)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ (S : Finset (Fin m.n)) (u : Fin m.n → ℝ), S ⊆ A ∧
      (∀ i ∈ S, 1 ≤ u i ∧ 2*u i ≤ 2/ε) ∧ (∀ i ∈ S, u i*t i ≤ 1) ∧
      (∏ i ∈ S, (u i)⁻¹) ≤ widths A t+ε := by
  let S := A.filter (fun i => t i ≤ 1)
  let u := fun i => (max (t i) ε)⁻¹
  have hh (i) (hi : i ∈ S) : max (t i) ε ≤ 1 :=
    max_le (mem_filter.mp hi).2 he'
  have hp (i) : 0 < max (t i) ε := he.trans_le (le_max_right _ _)
  have heq : widths A t = ∏ i ∈ S, t i := by
    unfold widths S
    rw [prod_filter]
    refine prod_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact min_eq_right hi
    exact min_eq_left (not_le.mp hi).le
  refine ⟨S,u,filter_subset _ _,?_,?_,?_⟩
  · intro i hi
    unfold u
    rw [← one_div,← mul_div_assoc,mul_one]
    exact ⟨(one_le_div (hp _)).mpr (hh _ hi),div_le_div_of_nonneg_left
      (by norm_num) he (le_max_right _ _)⟩
  · intro i _
    exact (inv_mul_le_iff₀ (hp i)).mpr (by rw [mul_one]; exact le_max_left _ _)
  simp only [u,inv_inv]
  by_cases h : ∃ i ∈ S, t i < ε
  · obtain ⟨i,hi,hi'⟩ := h
    have h₁ := prod_le_one₀ (s := S.erase i) (f := fun j => max (t j) ε)
      (fun j _ => (hp j).le) (fun j hj => hh j (mem_erase.mp hj).2)
    rw [← mul_prod_erase _ _ hi,max_eq_right hi'.le]
    exact (mul_le_of_le_one_right he.le h₁).trans (le_add_of_nonneg_left
      (prod_nonneg fun j hj => le_min zero_le_one (ht j hj)))
  push Not at h
  rw [heq,prod_congr (s₂ := S) (g := t) rfl (fun i hi => max_eq_left (h i hi))]
  exact le_add_of_nonneg_right he.le

theorem bell_lower {t y u : Fin m.n → ℝ} {X : Col m.n}
    (hS : S ⊆ A) (hu : ∀ i ∈ S, 1 ≤ u i ∧ 2*u i ≤ D)
    (ht : ∀ i ∈ S, u i*t i ≤ 1) (hX : X ∈ projBox m W A y t) :
    1 ≤ exp S.card * bell m W S u y X := by
  have he : exp (-1)^S.card ≤ bell m W S u y X := by
    rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    intro i hi
    have hp := zero_le_one.trans (hu i hi).1
    rw [exp_le_exp,neg_le_neg_iff,← sq_abs,abs_mul,abs_of_nonneg hp]
    exact pow_le_one₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (hX i (hS hi)) hp).trans (ht i hi))
  rw [← exp_nat_mul,mul_neg,mul_one,exp_neg] at he
  exact (inv_le_iff_one_le_mul₀' (exp_pos _)).mp he
end TwoPoint.Uniform.Fresnel
