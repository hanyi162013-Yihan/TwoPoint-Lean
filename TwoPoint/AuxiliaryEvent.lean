import TwoPoint.ForcingUpper
import TwoPoint.MaskTails

/-! Simultaneous control of the forcing event in (3.2). The equation
used here applies to any two nonzero responses, including resolvent
images with arbitrary nonzero normalization. -/
noncomputable section
open MeasureTheory Real Finset Submodule
namespace TwoPoint
variable {B q : ℝ} {n : ℕ}

def Responses (H : Vec n →ₗ[ℝ] Vec n) (K : ℝ) (z v : Vec n) :=
  v ≠ 0 ∧ ∃ a t : ℝ, |a| ≤ K ∧ H v = a • v + t • z

def RegularResponses (p : Tolerances) (H : Vec n →ₗ[ℝ] Vec n) (K : ℝ) (z : Vec n) :=
  ∀ u v, Responses H K z u → Responses H K z v → Regular p (span ℝ ({u,v} : Set (Vec n)))

theorem regular_responses {H : Vec n →ₗ[ℝ] Vec n} {z : Vec n} {K : ℝ} {p : Tolerances}
    (hz : z ≠ 0) (h : GoodSpans p H (unitDirection z) K) : RegularResponses p H K z := by
  rintro u v ⟨hu,a,t,ha,he⟩ ⟨hv,b,r,hb,hf⟩
  have hr := h _ _ (normalized_solution hu hz ha he) (normalized_solution hv hz hb hf)
  intro x hx
  apply hr x
  obtain ⟨A,D,rfl⟩ := mem_span_pair.mp hx
  exact mem_span_pair.mpr ⟨A*‖u‖,D*‖v‖,by
    rw [smul_smul,smul_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu),
      mul_one,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),mul_one]⟩

def Sample.auxGood (s : Sample B) (ω : s.Ω) (p : Tolerances) (K q : ℝ) (y : Masks s.n) :=
  ((maskSet y).card:ℝ) ≤ 2*q*s.N ∧ 0 < ‖forcing y‖ ∧
    ‖forcing y‖ ≤ 4*threshold B*√s.N ∧ RegularResponses p (s.normalized ω) K (forcing y)

theorem auxiliary_bound (s : Sample B) (ω : s.Ω) (p : Tolerances) (K : ℝ)
    (hq : 0 < q) (hq' : q ≤ 1) :
    (s.law.auxiliary q s.n).real {y | ¬ s.auxGood ω p K q y} ≤
      err (maskRate q) s.N + (err (q*smallConst B) s.N + (4*err 4 s.N +
        (s.law.auxiliary q s.n).real {y | s.badForcing p K ω (forcing y)})) := by
  let := mask_probability hq.le hq'
  let μ := s.law.auxiliary q s.n
  let A := {y : Masks s.n | 2*q*s.N < ((maskSet y).card:ℝ)}
  let Z := {y : Masks s.n | forcing y = 0}
  let O := {y : Masks s.n | 4*threshold B*√s.N < ‖forcing y‖}
  let E := {y : Masks s.n | s.badForcing p K ω (forcing y)}
  have hs : {y | ¬ s.auxGood ω p K q y} ⊆ A ∪ (Z ∪ (O ∪ E)) := by
    intro y hy
    by_contra hh
    have hz : forcing y ≠ 0 := fun h => hh (Or.inr (Or.inl h))
    have hg : GoodSpans p (s.normalized ω) (unitDirection (forcing y)) K :=
      not_not.mp (fun h => hh (Or.inr (Or.inr (Or.inr ⟨hz,h⟩))))
    exact hy ⟨le_of_not_gt (fun h => hh (Or.inl h)),norm_pos_iff.mpr hz,
      le_of_not_gt (fun h => hh (Or.inr (Or.inr (Or.inl h)))),regular_responses hz hg⟩
  have hA : μ.real A ≤ err (maskRate q) s.N :=
    (preimage_prob (s.law.mask_marginal (q := q) s.n) _ (measure_ne_top _ _)).trans
      (mask_tail hq.le hq' s.n)
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add hA
  apply (measureReal_union_le _ _).trans
  apply add_le_add (s.law.forcing_zero hq.le hq' _)
  exact (measureReal_union_le _ _).trans (add_le_add (s.law.forcing_upper s.pos) le_rfl)
end TwoPoint
