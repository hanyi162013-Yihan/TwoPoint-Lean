import TwoPoint.NetEquation
import TwoPoint.FrameCover

/-! A class of frames with an internal cover and a common upper test,
as used for both ranges of thresholds in §13. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {B L K M t R : ℝ} {n r : ℕ}

def frameConcentration (ν : EntryLaw B) (D : Finset (Fin n)) (V : Fin n → Vec r) (t : ℝ) :=
  rawWeight ν n t (splitFrame D V)

def ThinAt (ν : EntryLaw B) (D : Finset (Fin n)) (L u : ℝ) (V : Fin n → Vec r) :=
  frameConcentration ν D V u ≤ (L*u)^(r*n)

def FrameNet (S : Set (Fin n → Vec r)) (t R : ℝ) :=
  ∃ J : Finset S, (J.card:ℝ) ≤ R ∧ ∀ V : S, ∃ W ∈ J, energy (V.val-W.val) ≤ (8*t)^2

def equationFactor (K M : ℝ) := exp 1 * stepWidth K M

theorem equationFactor_pos (hK : 0 < K) (hM : 0 < M) : 0 < equationFactor K M :=
  mul_pos (exp_pos _) (by linarith [stepWidth_large hK hM])

namespace Sample
variable (s : Sample B) {w : Vec s.n}

def classEvent (w : Vec s.n) (K M : ℝ) (S : Set (Fin s.n → Vec r)) :=
  {ω | ‖s.op ω‖ ≤ K*√s.N ∧ ∃ V ∈ S, FrameEquation (s.normalized ω) w M V}

theorem equation_at_center (hw : ‖w‖ = 1) (hK : 0 < K) (hM : 0 < M) (hL : 0 < L)
    (ht : 0 < t) (ht' : t ≤ 1) (hr₀ : 0 < r) (hr : r ≤ 2)
    {W : Fin s.n → Vec r} (hW : IsFrame W) {D : Finset (Fin s.n)}
    (hh : ThinAt s.law D L (stepWidth K M*t) W) :
    s.μ.real (s.nearEquation w K M t W) ≤
      paramCount M t * (equationFactor K M * L * t)^(r*s.n) := by
  have hp : 0 < stepWidth K M := by linarith [stepWidth_large hK hM]
  apply (s.near_equation_bound hw hK hM ht ht' hr hW D).trans
  apply mul_le_mul_of_nonneg_left _ (by unfold paramCount; positivity)
  apply (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans
  unfold equationFactor
  rw [show exp 1*stepWidth K M*L*t = exp 1*(L*(stepWidth K M*t)) by ring,mul_pow (exp 1)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← exp_nat_mul,exp_le_exp,mul_one]
  exact_mod_cast (show s.n ≤ r*s.n from Nat.le_mul_of_pos_left s.n hr₀)

theorem test_class (hw : ‖w‖ = 1) (hK : 0 < K) (hM : 0 < M) (hL : 0 < L)
    (ht : 0 < t) (ht' : t ≤ 1) (hr₀ : 0 < r) (hr : r ≤ 2)
    {S : Set (Fin s.n → Vec r)} {D : Finset (Fin s.n)}
    (hS : ∀ W ∈ S, IsFrame W ∧ ThinAt s.law D L (stepWidth K M*t) W)
    (hnet : FrameNet S t R) :
    s.μ.real (s.classEvent w K M S) ≤ R *
      (paramCount M t * (equationFactor K M * L * t)^(r*s.n)) := by
  obtain ⟨J,hJ,hn⟩ := hnet
  let A := fun W : S => s.nearEquation w K M t W.val
  have hs : s.classEvent w K M S ⊆ ⋃ W ∈ J, A W := by
    rintro ω ⟨ho,V,hv,h⟩
    obtain ⟨W,hw',hd⟩ := hn ⟨V,hv⟩
    exact Set.mem_iUnion₂.mpr ⟨W,hw',ho,V,h,hd⟩
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (finite_event_bound J A fun W _ => s.equation_at_center hw hK hM hL ht ht' hr₀ hr
    (hS _ W.property).1 (hS _ W.property).2).trans
  have := equationFactor_pos hK hM
  exact mul_le_mul_of_nonneg_right hJ (by unfold paramCount; positivity)
end Sample
end TwoPoint
