import TwoPoint.ActualTests
import TwoPoint.Averaging

/-! Spectral hits as projections of closed witness sets. This provides
measurable distances for the averaging argument without an ordering or
a measurable enumeration of eigenvectors. -/
noncomputable section
open Real MeasureTheory Set
namespace TwoPoint.Sample
variable {B : ℝ} (s : Sample B)

theorem eigen_witness (ω : s.Ω) {v : Vec s.n} {a : ℝ} (hv : ‖v‖ = 1)
    (he : s.op ω v = a • v) : ∃ i, s.ev ω i = a := by
  have hn := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [hv]; norm_num)
  obtain ⟨i,hi⟩ := s.residual_eigenvalue ω (a := a) (e := 0) hn (by simp [he])
  exact ⟨i,sub_eq_zero.mp (abs_nonpos_iff.mp hi)⟩

theorem hit_measurable (a t : ℝ) : MeasurableSet (s.hit a t) := by
  let X := s.Ω × ℝ × Vec s.n
  let S := {z : X | ‖z.2.2‖ = 1 ∧ s.op z.1 z.2.2 = z.2.1 • z.2.2 ∧ |√s.N*z.2.1-a| ≤ t}
  have he : s.hit a t = Prod.fst '' S := by
    ext ω
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨(ω,s.ev ω i,s.basis ω i),⟨(s.basis ω).norm_eq_one i,s.op_basis _ _,hi⟩,rfl⟩
    · rintro ⟨⟨ω,c,v⟩,⟨hv,he,h⟩,rfl⟩
      obtain ⟨i,rfl⟩ := s.eigen_witness ω hv he
      exact ⟨i,h⟩
  have hS : IsClosed S := by
    have hm : Continuous (fun z : X => z.1) := continuous_fst
    have hx : Continuous (fun z : X => z.2.2) := continuous_snd.comp continuous_snd
    have ha : Continuous (fun z : X => z.2.1) := continuous_fst.comp continuous_snd
    exact (isClosed_eq hx.norm continuous_const).inter
      ((isClosed_eq (s.continuous_op_apply hm hx) (ha.smul hx)).inter
      (isClosed_le ((continuous_const.mul ha).sub continuous_const).abs continuous_const))
  rw [he]
  exact measurable_projection hS.isLocallyClosed continuous_fst

theorem distance_measurable (a : ℝ) : Measurable (fun ω => s.poleDistance ω a) := by
  apply measurable_of_Iic
  intro t
  have he : (fun ω => s.poleDistance ω a) ⁻¹' Iic t = s.hit a t :=
    Set.ext fun ω => s.distance_hit ω a t
  rw [he]
  exact s.hit_measurable _ _

theorem distance_tracks (a : ℝ) : Tracks s (fun ω => min 1 (s.poleDistance ω a)) a := by
  intro ω t _ ht h
  exact (s.distance_hit ω a t).mp ((min_le_iff.mp h).resolve_left (not_le.mpr ht))

theorem poleScale_measurable (a : ℝ) : Measurable (fun ω => s.poleScale ω a) :=
  measurable_const.max (s.distance_measurable a).inv
end TwoPoint.Sample
