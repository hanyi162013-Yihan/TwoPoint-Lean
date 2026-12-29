import TwoPoint.RightSingular

/-! The rectangular estimate on the singular-value event, in the
Gaussian convention of Theorem 11.2. -/
noncomputable section
open Real MeasureTheory Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B t M C s α : ℝ} {l n k p : ℕ}

theorem hsEnergy_continuous (l n : ℕ) : Continuous (hsEnergy (l := l) (n := n)) := by
  unfold hsEnergy
  fun_prop

theorem rectEvent_measurable (C s : ℝ) (l n k : ℕ) : MeasurableSet (RectEvent C s l n k) := by
  let Z := (Fin l → Col n) × (Fin n → Vec k)
  let W := {z : Z | IsFrame z.2 ∧ testLoss z.2 z.1 ≤ s*l*k}
  have h₁ : IsClosed {z : Z | IsFrame z.2} := by
    unfold IsFrame
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    exact isClosed_eq (show Continuous (fun z : (Fin l → Col n) × (Fin n → Vec k) =>
      ∑ i, ⟪z.2 i,x⟫^2) by fun_prop) continuous_const
  have h₂ : IsClosed W :=
    h₁.inter (isClosed_le (show Continuous (fun z : (Fin l → Col n) × (Fin n → Vec k) =>
      testLoss z.2 z.1) by unfold testLoss synthesis; fun_prop) continuous_const)
  have he : RectEvent C s l n k = {P | hsEnergy P ≤ C*l*n} ∩ Prod.fst '' W := by
    ext P
    constructor
    · rintro ⟨hp,V,hv,ht⟩
      exact ⟨hp,(P,V),⟨hv,ht⟩,rfl⟩
    · rintro ⟨hp,⟨P,V⟩,h,rfl⟩
      exact ⟨hp,V,h⟩
  rw [he]
  exact (measurableSet_le (hsEnergy_continuous _ _).measurable measurable_const).inter
    (measurable_projection h₂.isLocallyClosed continuous_fst)

theorem rowLoss_integrable {μ : Measure (Fin l → Col n)} [IsFiniteMeasure μ]
    (Y : Fin n → Vec p) (Q : Fin l → Vec p) (t : ℝ) :
    Integrable (fun P => exp (-rowLoss Y Q t P)) μ := by
  apply bounded_integrable
  · unfold rowLoss synthesis
    fun_prop
  exact fun _ => ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr
    (sum_nonneg fun _ _ => sq_nonneg _))⟩

structure RectangleControl (B C s α : ℝ) : Prop where
  positive : 0 < C ∧ 0 < s ∧ 0 < α
  cutoff : ∀ (ν : EntryLaw B) (l n : ℕ),
    (LazyMatrix ν l n).real {P | C*l*n < hsEnergy P} ≤ err 1 ((l:ℝ)*n)
  tested : ∀ (ν : EntryLaw B) (l n k p : ℕ), (n:ℝ) ≤ α*l → k ≤ n →
    ∀ (Y : Fin n → Vec p) (Q : Fin l → Vec p) (t M : ℝ), TorusBudget B Y t M →
    (∫ X, (RectEvent C s l n k).indicator (fun X => exp (-rowLoss Y Q t X)) X
      ∂LazyMatrix ν l n) ≤ exp (-(jointRate B)*l*k/2)*M^l

theorem rectangle_control (B : ℝ) : ∃ C s α : ℝ, RectangleControl B C s α := by
  obtain ⟨C,s,α,h₁,h₂,h₃,h₄,h₅⟩ := proposition113 B
  exact ⟨C,s,α,⟨h₁,h₂,h₃⟩,h₄,h₅⟩

theorem RectangleControl.singular (H : RectangleControl B C s α)
    (ν : EntryLaw B) (htall : (n:ℝ) ≤ α*l) (hk : k ≤ n)
    (Y : Fin n → Vec p) (Q : Fin l → Vec p) (hM : TorusBudget B Y t M) :
    (∫ X, {P | hsEnergy P ≤ C*l*n ∧ k ≤ (singularDeficit P s).card}.indicator
      (fun X => exp (-rowLoss Y Q t X)) X ∂LazyMatrix ν l n) ≤
      exp (-(jointRate B)*l*k/2)*M^l := by
  apply le_trans _ (H.tested ν l n k p htall hk Y Q t M hM)
  refine integral_mono_of_nonneg ?_ ((rowLoss_integrable Y Q t).indicator
    (rectEvent_measurable C s l n k)) ?_
  · exact Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
  · filter_upwards with P
    by_cases h : hsEnergy P ≤ C*l*n ∧ k ≤ (singularDeficit P s).card
    · rw [Set.indicator_of_mem (show P ∈ {P | hsEnergy P ≤ C*l*n ∧
        k ≤ (singularDeficit P s).card} from h),Set.indicator_of_mem
          (show P ∈ RectEvent C s l n k from ⟨h.1,singular_frame P s h.2⟩)]
    · rw [Set.indicator_of_notMem (show P ∉ {P | hsEnergy P ≤ C*l*n ∧
        k ≤ (singularDeficit P s).card} from h)]
      exact Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
end TwoPoint
