import TwoPoint.JointIdentity
import TwoPoint.Arithmetic
/-! From coordinate signs to the squared weighted restriction (2.2). -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {n : ℕ} {B c : ℝ}

def latticeCost (I : Finset (Fin n)) (d : Fin n → ℝ) (u : Vec n) :=
  ∑ i ∈ I, tor (d i*u i)^2

def weight (z : Col n × Col n) (i : Fin n) := 2*|mismatch z i|

def cosineProduct (z : Col n × Col n) (u : Vec n) :=
  ∏ i, cos (2*π*mismatch z i*u i)

theorem swap_cos (a t : ℝ) :
    |cos (2*π*a*t)| ≤ 1-tor (2*|a| *t)^2 := by
  have h := (tor_cos (2*|a| *t)).1
  rw [show 2*π*(2*|a| *t) = 2*(2*π*|a| *t) by ring,cos_two_mul] at h
  have he : cos (2*π*|a| *t) = cos (2*π*a*t) := by
    rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg ha]
    rw [abs_of_nonpos ha,mul_neg,neg_mul,cos_neg]
  rw [he] at h
  nlinarith [sq_abs (cos (2*π*a*t)),sq_nonneg (1-|cos (2*π*a*t)|),
    sq_nonneg (tor (2*|a| *t))]

theorem cosine_le (I : Finset (Fin n)) (z : Col n × Col n) (u : Vec n) :
    cosineProduct z u ≤ exp (-latticeCost I (weight z) u) := by
  apply (le_abs_self _).trans
  rw [cosineProduct,Finset.abs_prod]
  apply (majorant_product (f := fun i => |cos (2*π*mismatch z i*u i)|) (fun i => abs_nonneg _) (fun i => swap_cos (mismatch z i) (u i))).trans
  rw [exp_le_exp,neg_le_neg_iff]
  exact sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

theorem cos_bound (z : Col n × Col n) (u : Vec n) : |cosineProduct z u| ≤ 1 := by
  rw [cosineProduct,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)

theorem split_decay {r s t : ℝ} {I : Finset (Fin n)} {z : Col n × Col n} {u : Vec n}
    (h : c*min (r+s) t ≤
    latticeCost I (weight z) u) :
    cosineProduct z u ≤ exp (-c*s)*exp (-c*r)+exp (-c*t) := by
  apply (cosine_le I z u).trans
  rw [← exp_add,show -c*s+-c*r = -(c*(r+s)) by ring, neg_mul]
  rcases le_total (r+s) t with ht|ht
  · rw [min_eq_left ht] at h
    exact (exp_le_exp.mpr (neg_le_neg h)).trans (le_add_of_nonneg_right (exp_pos _).le)
  rw [min_eq_right ht] at h
  exact (exp_le_exp.mpr (neg_le_neg h)).trans (le_add_of_nonneg_left (exp_pos _).le)
end TwoPoint.Uniform
