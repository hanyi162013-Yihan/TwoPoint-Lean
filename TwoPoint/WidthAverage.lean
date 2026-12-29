import TwoPoint.SpectralWidths

/-! Eliminate the random widths in either dimension. The same positive
weight is used for the two tests when taking each frequency integral. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.Sample
variable {B b δ ε H J M l r : ℝ} (s : Sample B) (ω : s.Ω)

def binTest (a b l δ H : ℝ) (j : ℕ) :=
  test (s.resolvent ω (√s.N*l)) ((√s.N)⁻¹*(a-l)) (binWidth b δ H j)

def FixedEstimate (D : ℕ → Set (Col s.n)) (M : ℝ) :=
  ∀ j : ℕ, ∀ v : Vec s.n, ‖v‖ ≤ 1 →
    (∫ x in D j, weight v x ∂s.law.cols s.n) ≤ (1+(j:ℝ)^2)*M

theorem fixed_zero {D : ℕ → Set (Col s.n)} (hd : MeasurableSet (D 0))
    (hM : 0 ≤ M) (h : s.FixedEstimate D M) : (s.law.cols s.n).real (D 0) ≤ 2*M := by
  have h₀ := h 0 0 (by simp)
  rw [← integral_indicator_one hd,integral_indicator hd]
  simp only [weight,inner_zero_left,exp_zero,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero,one_mul] at h₀
  exact h₀.trans (by linarith)

theorem fixed_tilt {D : ℕ → Set (Col s.n)} (h : s.FixedEstimate D M) (j : ℕ) (i : Fin s.n) :
    (∫ x in D j, tilt (s.basisTest ω i x) ∂s.law.cols s.n) ≤ (1+(j:ℝ)^2)*(2*M) := by
  simp_rw [s.basisTest_tilt]
  rw [integral_add (s.law.weight_integrable _).integrableOn (s.law.weight_integrable _).integrableOn]
  have hu := (s.basis ω).norm_eq_one i
  have hv : ‖-s.basis ω i‖ ≤ 1 := by rw [norm_neg,hu]
  exact (add_le_add (h j _ hu.le) (h j _ hv)).trans (le_of_eq (by ring))

theorem widths_two (a : ℝ) (hb : 0 < b) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hH : s.Width ω (√s.N*l) H) (hJ : s.Width ω (√s.N*r) J)
    (h : s.FixedEstimate (fun j => s.binTest ω a b l δ H j ∩ s.binTest ω a b r ε J j) M) :
    (s.law.cols s.n).real (s.quadraticEvent ω l b δ a ∩ s.quadraticEvent ω r b ε a) ≤
      widthCost*(2*M) := by
  let L := √s.N*l
  let R := √s.N*r
  let D := fun j => s.binTest ω a b l δ H j ∩ s.binTest ω a b r ε J j
  let V := fun x => max (s.relativeWidth ω L H x) (s.relativeWidth ω R J x)
  let P := fun i : Bool => if i then s.probWeight ω L H else s.probWeight ω R J
  have hd : ∀ j, MeasurableSet (D j) := fun _ =>
    (test_measurable _ _ _).inter (test_measurable _ _ _)
  have hp : ∀ i k, 0 ≤ P i k := by
    intro i k
    cases i <;> simp only [P,probWeight,Bool.false_eq_true,ite_false,ite_true] <;> positivity
  have hm : ∀ i, ∑ k, P i k ≤ 1 := by
    intro i
    cases i
    · exact s.probWeight_sum ω hJ
    · exact s.probWeight_sum ω hH
  apply random_widths (s.law.cols s.n) (by decide : Fintype.card Bool ≤ 2)
    _ D V (s.basisTest ω) P (by positivity) hp hm
    (s.tilt_basis_integrable ω) (s.basisTest_measurable ω) hd _ _ (s.fixed_zero (hd 0) hM h)
    (fun j _ i => s.fixed_tilt ω h j i)
  · intro x _
    have hH' := hH.one
    have hpos : 0 ≤ s.relativeWidth ω L H x := by
      unfold relativeWidth
      exact div_nonneg (norm_nonneg _) (by linarith)
    refine ⟨hpos.trans (le_max_left _ _),?_⟩
    unfold V
    rcases le_total (s.relativeWidth ω L H x) (s.relativeWidth ω R J x) with hle|hle
    · rw [max_eq_right hle]
      exact ⟨false,s.relativeWidth_sq _ _ _ _⟩
    · rw [max_eq_left hle]
      exact ⟨true,s.relativeWidth_sq _ _ _ _⟩
  · intro x hx j hj
    have h₁ := max_lt_iff.mp hj
    exact ⟨s.relativeWidth_cover ω hb hδ hH hx.1 j h₁.1,
      s.relativeWidth_cover ω hb hε hJ hx.2 j h₁.2⟩

theorem widths_one (a : ℝ) (hb : 0 < b) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hH : s.Width ω (√s.N*l) H) (h : s.FixedEstimate (s.binTest ω a b l δ H) M) :
    (s.law.cols s.n).real (s.quadraticEvent ω l b δ a) ≤ widthCost*(2*M) := by
  simpa only [Set.inter_self] using
    s.widths_two ω a hb hδ hδ hM hH hH (by simpa only [Set.inter_self] using h)
end TwoPoint.Sample
