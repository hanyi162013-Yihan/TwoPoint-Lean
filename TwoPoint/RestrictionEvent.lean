import TwoPoint.ShortSpan
/-! Joint measurability for the prescribed right side and multipliers.
The open failure condition is intersected with the closed trial
equations before projecting away the trials. -/
noncomputable section
open MeasureTheory Real Finset Filter Set
namespace TwoPoint.Uniform
variable {B : ℝ} (m : Sample B)

abbrev Data (n : ℕ) := Vec n × (Fin n → ℝ)

theorem restriction_borel (K : ℝ) (q : ℕ) (I : Finset (Fin m.n)) (b c : ℝ) :
    MeasurableSet {x : m.Ω × Data m.n |
      ¬ Restrictions (m.normalized x.1) x.2.1 K q I x.2.2 b c} := by
  let X := (m.Ω × Data m.n) × (Fin q → Vec m.n) × (Fin q → ℝ) × (Fin q → ℝ)
  let V := fun x : X => ∑ i, x.2.1 i
  let C := {x : X | (∀ i, |x.2.2.1 i| ≤ K ∧
    m.normalized x.1.1 (x.2.1 i) = x.2.2.1 i • x.2.1 i + x.2.2.2 i • x.1.2.1) ∧
    ‖V x‖ ≤ exp (b*m.n)}
  let U := {x : X | latticeCost I x.1.2.2 (V x) < c*min (‖V x‖^2) m.n}
  have hV : Continuous V := by unfold V; fun_prop
  have hC : IsClosed C := by
    unfold C
    rw [ofPred_and,ofPred_forall]
    refine (isClosed_iInter (fun i => ?_)).inter (isClosed_le hV.norm continuous_const)
    have he : Continuous (fun x : X => m.normalized x.1.1 (x.2.1 i)) :=
      (m.continuous_op_apply (by fun_prop) (by fun_prop)).const_smul (√m.N)⁻¹
    rw [ofPred_and]
    exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_eq he (by fun_prop))
  have hU : IsOpen U := isOpen_lt
    ((cost_continuous I).comp (Continuous.prodMk (by fun_prop) hV)) (by fun_prop)
  have he : {x : m.Ω × Data m.n | ¬ Restrictions (m.normalized x.1) x.2.1 K q I x.2.2 b c} =
      Prod.fst '' (C ∩ U) := by
    ext x
    constructor
    · intro h
      change ¬ Restrictions _ _ _ _ _ _ _ _ at h
      unfold Restrictions at h
      push Not at h
      obtain ⟨u,⟨f,hf,rfl⟩,hn,hl⟩ := h
      unfold Summand at hf
      choose a t ht using hf
      exact ⟨(x,f,a,t),⟨⟨ht,hn⟩,hl⟩,rfl⟩
    · rintro ⟨⟨x,f,a,t⟩,⟨⟨hf,hn⟩,hl⟩,rfl⟩ h
      exact not_lt.mpr (h _ ⟨f,fun i => ⟨a i,t i,hf i⟩,rfl⟩ hn) hl
  rw [he]
  exact measurable_projection (hC.isLocallyClosed.inter hU.isLocallyClosed) continuous_fst

/-- Probability assertion of (2.2). Scaling the prescribed right-hand
side has no effect on nonzero solution spans. At zero only eigenvectors
are allowed. -/
def WeightedRestriction (B K p l L : ℝ) (q : ℕ) :=
  ∃ b c C a : ℝ, 0 < b ∧ 0 < c ∧ 1 ≤ C ∧ 0 < a ∧
  ∀ (s : Sample B) (I : Finset (Fin s.n)) (w : Vec s.n) (d : Fin s.n → ℝ),
    p*s.N ≤ I.card → (∀ i ∈ I, l ≤ d i ∧ d i ≤ L) →
    s.μ.real {W | ¬ Restrictions (s.normalized W) w K q I d b c} ≤ C*err a s.N
end TwoPoint.Uniform
