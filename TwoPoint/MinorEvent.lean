import TwoPoint.MinorSpectral

/-! Closed joint event for conditioning on a principal minor. A witness
consists of a trial eigenvalue, a forced solution and an approximate
eigenvector, all in bounded closed sets. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint

theorem closed_exists_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set Y} (hs : IsCompact S) {P : X → Y → Prop}
    (h : IsClosed {w : X × Y | P w.1 w.2}) :
    IsClosed {x | ∃ y ∈ S, P x y} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs
  have hm : Continuous (fun w : X × S => (w.1,w.2.val)) := by fun_prop
  have he : {x | ∃ y ∈ S, P x y} =
      Prod.fst '' {w : X × S | P w.1 w.2.val} := by
    ext x
    constructor
    · rintro ⟨y,hy,hp⟩
      exact ⟨(x,⟨y,hy⟩),hp,rfl⟩
    · rintro ⟨⟨z,⟨y,hy⟩⟩,hp,rfl⟩
      exact ⟨y,hy,hp⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (h.preimage hm)

namespace Sample
variable {B : ℝ} (s : Sample B)

theorem continuous_op_apply {X : Type*} [TopologicalSpace X] {f : X → s.Ω} {g : X → Vec s.n}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => s.op (f x) (g x)) := by
  have h := continuous_symmetric (n := 1) hf hg
  simp only [symmetricBlock,scaledBlock,sqrt_one,inv_one,one_smul] at h
  exact h

def minorEvent (L M e : ℝ) : Set (s.Ω × (Fin s.n → ℝ)) :=
  {w | ∃ (a : ℝ) (x z : Vec s.n), |a| ≤ L ∧ ‖x‖ ≤ M ∧ ‖z‖ ≤ 1+M ∧ 1 ≤ ‖z‖ ∧
    ‖s.op w.1 z-a • z‖ ≤ e ∧ s.op w.1 x + WithLp.toLp 2 w.2 = a • x}

theorem minorEvent_closed (L M e : ℝ) : IsClosed (s.minorEvent L M e) := by
  let X := s.Ω × (Fin s.n → ℝ)
  let Y := ℝ × Vec s.n × Vec s.n
  let S : Set Y := Icc (-L) L ×ˢ Metric.closedBall 0 M ×ˢ Metric.closedBall 0 (1+M)
  let P := fun (w : X) (q : Y) => 1 ≤ ‖q.2.2‖ ∧ ‖s.op w.1 q.2.2-q.1 • q.2.2‖ ≤ e ∧
    s.op w.1 q.2.1 + WithLp.toLp 2 w.2 = q.1 • q.2.1
  have he : s.minorEvent L M e = {w | ∃ q ∈ S, P w q} := by
    ext w
    constructor
    · rintro ⟨a,x,z,ha,hx,hz,h⟩
      exact ⟨(a,x,z),⟨abs_le.mp ha,by simpa [Metric.mem_closedBall] using hx,
        by simpa [Metric.mem_closedBall] using hz⟩,h⟩
    · rintro ⟨⟨a,x,z⟩,⟨ha,hx,hz⟩,h⟩
      exact ⟨a,x,z,abs_le.mpr ha,by simpa [Metric.mem_closedBall] using hx,
        by simpa [Metric.mem_closedBall] using hz,h⟩
  rw [he]
  have hs : IsCompact S := isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  apply closed_exists_compact hs
  have hf : Continuous (fun w : X × Y => w.1.1) := continuous_fst.comp continuous_fst
  have hx : Continuous (fun w : X × Y => w.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hz : Continuous (fun w : X × Y => w.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have ha : Continuous (fun w : X × Y => w.2.1) := continuous_fst.comp continuous_snd
  have ht : Continuous (fun w : X × Y => WithLp.toLp 2 w.1.2 : X × Y → Vec s.n) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin s.n => ℝ)).comp (continuous_snd.comp continuous_fst)
  exact (isClosed_le continuous_const hz.norm).inter
    ((isClosed_le ((s.continuous_op_apply hf hz).sub (ha.smul hz)).norm continuous_const).inter
      (isClosed_eq ((s.continuous_op_apply hf hx).add ht) (ha.smul hx)))

theorem minorEvent_fiber {L M e : ℝ} (he : 0 ≤ e) (ω : s.Ω) :
    Prod.mk ω ⁻¹' s.minorEvent L M e ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin s.n)), {X | |rowForm (s.basis ω i) X| ≤ e*M} := by
  rintro X ⟨a,x,z,_,hx,_,hz,h,heq⟩
  obtain ⟨i,hi⟩ := s.forced_linear ω hx (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz))
    (h.trans (le_mul_of_one_le_right he hz)) heq
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩
end Sample
end TwoPoint
