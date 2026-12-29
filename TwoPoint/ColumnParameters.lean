import TwoPoint.KernelBoxes

/-! Constants independent of dimension, minor, shifts and radii. -/
noncomputable section
open Real MeasureTheory
namespace TwoPoint

structure ColumnParameters where
  p : Tolerances
  q : ℝ
  C : ℝ
  c : ℝ
  b : ℝ
  hq : 0 < q
  hq' : q ≤ 1
  hμ : q ≤ p.μ
  hC : 0 ≤ C
  hc : 0 < c
  hb : 0 < b

theorem widthCost_pos : 0 < widthCost := by
  unfold widthCost
  exact add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))

namespace ColumnParameters
variable (P : ColumnParameters) {B d m x : ℝ}

def price (B d : ℝ) (k : ℕ) :=
  widthFactor P.b^k*boxMain B P.q P.p d k

def cost (B d : ℝ) (k : ℕ) :=
  1+widthCost*(2*(512*tiltBound B*(P.price B d k+boxLoss B P.q P.p k)+4*phaseCost B P.C))

def rate (B d : ℝ) := min (boxRate B P.q P.p d) (phaseRate B P.c P.p)

theorem price_nonneg (B d : ℝ) (k : ℕ) : 0 ≤ P.price B d k :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (widthFactor_one P.hb)) _) (boxMain_nonneg _ _ _ _ _)

theorem cost_one (B d : ℝ) (k : ℕ) : 1 ≤ P.cost B d k := by
  have := P.price_nonneg B d k
  have := boxLoss_pos B P.q P.p k
  have := widthCost_pos
  have := tiltBound_pos B
  have := phaseCost_pos B P.hC
  exact le_add_of_nonneg_right (by positivity)

theorem rate_pos (B : ℝ) (hd : 0 < d) : 0 < P.rate B d :=
  lt_min (boxRate_pos B P.hq P.p hd) (phaseRate_pos B P.hc _)

theorem collect (hm : 0 ≤ m) (hx : 0 ≤ x) (k : ℕ) :
    widthCost * (2*fixedCost B P.p P.C P.c m (P.price B d k*x)
      (boxLoss B P.q P.p k*err (boxRate B P.q P.p d) m)) ≤
      P.cost B d k*(x+err (P.rate B d) m) := by
  let e := err (P.rate B d) m
  have he : 0 < e := err_pos _ _
  have hz : 0 ≤ x+e := by positivity
  have h₁ : err (boxRate B P.q P.p d) m ≤ x+e :=
    (err_mono (min_le_left _ _) hm).trans (le_add_of_nonneg_left hx)
  have h₂ : err (phaseRate B P.c P.p) m ≤ x+e :=
    (err_mono (min_le_right _ _) hm).trans (le_add_of_nonneg_left hx)
  have ht := tiltBound_pos B
  have hp := phaseCost_pos B P.hC
  have hw := widthCost_pos
  have hl := boxLoss_pos B P.q P.p k
  have hr := P.price_nonneg B d k
  unfold fixedCost cost
  rw [add_mul 1,one_mul]
  refine le_add_of_nonneg_of_le hz ?_
  rw [mul_assoc widthCost,mul_assoc (2:ℝ),add_mul,mul_assoc (512*tiltBound B),add_mul]
  gcongr
  exact le_add_of_nonneg_right he.le
end ColumnParameters
end TwoPoint
