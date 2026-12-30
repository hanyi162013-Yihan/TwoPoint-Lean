import TwoPoint.UniformTheorems
/-! Exact interval counts in the unscaled spectral coordinates.
All endpoints are included, and different labels can have equal values. -/
noncomputable section
open MeasureTheory Real Metric Set
namespace TwoPoint.Uniform
open Paper
variable {B : ℝ} (s : Sample B)

open Classical in
def intervalCount (ω : s.Ω) (a t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => eigen s ω i ∈ interval s a t).card

theorem interval_eq (ω : s.Ω) (i : Fin s.n) (a t : ℝ) :
    eigen s ω i ∈ interval s a t ↔ |s.eig ω i-√s.N*a| ≤ t := by
  have hs := sqrt_pos.mpr s.positive
  change _ ↔ |√s.N*eigen s ω i-√s.N*a| ≤ t
  rw [← mul_sub,abs_mul,abs_of_pos hs,mul_comm,← le_div_iff₀ hs,abs_le]
  simp only [interval,mem_Icc]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem intervalCount_eq (ω : s.Ω) (a t : ℝ) :
    intervalCount s ω a t = pointCount (s.eig ω) (√s.N*a) t := by
  simp_rw [intervalCount,interval_eq,pointCount]

theorem count_event (ω : s.Ω) (a t : ℝ) :
    1 ≤ intervalCount s ω a t ↔ d s ω a ≤ t := by
  rw [intervalCount_eq]
  change _ ↔ ω ∈ {z | d s z a ≤ t}
  rw [← atShift_eq_d,atShift_eq]
  simp [Sample.hit,pointCount,Nat.one_le_iff_ne_zero]

theorem hit_two (a b t u : ℝ) :
    {ω | 1 ≤ intervalCount s ω a t ∧ 1 ≤ intervalCount s ω b u} =
    {ω | least s ω a ≤ t/√s.N ∧ least s ω b ≤ u/√s.N} := by
  ext ω
  have hs := sqrt_pos.mpr s.positive
  simp only [mem_ofPred_eq,count_event,d,le_div_iff₀ hs,mul_comm (√s.N)]

theorem labelled_eq (a b t u : ℝ) :
    {ω | ∃ i j, i ≠ j ∧ eigen s ω i ∈ interval s a t ∧ eigen s ω j ∈ interval s b u} =
      distinctHit s (√s.N*a) (√s.N*b) t u := by
  ext ω
  simp only [mem_ofPred_eq,distinctHit,interval_eq]

theorem coincident (ω : s.Ω) (a t : ℝ) :
    ω ∈ distinctHit s (√s.N*a) (√s.N*a) t t ↔ 2 ≤ intervalCount s ω a t := by
  rw [← labelled_eq,intervalCount,show (2:ℕ) = 1+1 by rfl, Nat.succ_le_iff,Finset.one_lt_card]
  simp only [mem_ofPred_eq,Finset.mem_filter,Finset.mem_univ,true_and]
  grind
end TwoPoint.Uniform
