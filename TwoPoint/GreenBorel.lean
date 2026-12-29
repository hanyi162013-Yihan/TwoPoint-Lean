import TwoPoint.GreenSystem

/-! Joint Borel measurability with no measurable choice of eigenbasis. -/
noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace TwoPoint.Sample
variable {B v : ℝ} (s : Sample B) (L x : ℝ)

theorem green_pair_measurable (hv : 0 < v) : Measurable (s.greenPair L x v) := by
  apply measurable_of_isClosed
  intro S hS
  let Z := (s.Ω × Vec s.n) × (Vec s.n × Vec s.n)
  let T := {z : Z | L • s.op z.1.1 z.2.1 - x • z.2.1 + v • z.2.2 = z.1.2 ∧
      L • s.op z.1.1 z.2.2 - x • z.2.2 - v • z.2.1 = 0}
  have hT : IsClosed T := by
    have hW : Continuous (fun z : Z => z.1.1) := continuous_fst.comp continuous_fst
    have hX : Continuous (fun z : Z => z.1.2) := continuous_snd.comp continuous_fst
    have hu : Continuous (fun z : Z => z.2.1) := continuous_fst.comp continuous_snd
    have hw : Continuous (fun z : Z => z.2.2) := continuous_snd.comp continuous_snd
    exact (isClosed_eq ((((s.continuous_op_apply hW hu).const_smul L).sub
      (hu.const_smul x)).add (hw.const_smul v)) hX).inter
      (isClosed_eq ((((s.continuous_op_apply hW hw).const_smul L).sub
        (hw.const_smul x)).sub (hu.const_smul v)) continuous_const)
  have he : s.greenPair L x v ⁻¹' S = Prod.fst '' (T ∩ Prod.snd ⁻¹' S) := by
    ext p
    constructor
    · intro hp
      exact ⟨(p,s.greenPair L x v p),⟨(s.green_pair_iff L x hv _ _ _ _).mpr rfl,hp⟩,rfl⟩
    · rintro ⟨⟨⟨W,X⟩,u,w⟩,⟨h,h'⟩,rfl⟩
      change s.greenPair L x v (W,X) ∈ S
      rw [← (s.green_pair_iff L x hv W X u w).mp h]
      exact h'
  rw [he]
  exact measurable_projection (hT.inter (hS.preimage continuous_snd)).isLocallyClosed continuous_fst

theorem form_measurable (hv : 0 < v) :
    Measurable (fun p : s.Ω × Vec s.n =>
      resolventForm (s.basis p.1) (s.levels p.1 L x) v p.2) := by
  simp_rw [s.green_pair_value L x v]
  have h := s.green_pair_measurable L x hv
  exact (Complex.measurable_ofReal.comp (measurable_snd.inner (𝕜 := ℝ) h.fst)).add
    ((Complex.measurable_ofReal.comp (measurable_snd.inner (𝕜 := ℝ) h.snd)).mul measurable_const)

set_option maxHeartbeats 600000 in
theorem transform_measurable (hv : 0 < v) :
    Measurable (fun W => transform (s.levels W L x) v) := by
  have he : (fun W => transform (s.levels W L x) v) =
      fun W => ∑ i, resolventForm (s.basis W) (s.levels W L x) v (axis i) := by
    funext W
    exact (form_trace _ _ _).symm
  rw [he]
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have hp : Measurable (fun W : s.Ω => (W,axis i)) := measurable_id.prodMk measurable_const
  have h := (s.form_measurable L x hv).comp hp
  simp only [Function.comp_def] at h
  exact h

end TwoPoint.Sample
