import TwoPoint.ProductLower
import TwoPoint.CubeLaw

/-! Density comparison for each translated cube in Lemma 12.5. All
coordinates are in the unnormalized frame space. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal
namespace TwoPoint
variable {n d l r : ℕ} {t : ℝ}

def cubeVector (n : ℕ) : Measure (Vec n) := (productLaw cubeLaw (Fin n)).map column

instance cubeVector_probability : IsProbabilityMeasure (cubeVector n) :=
  by
    constructor
    rw [cubeVector,Measure.map_apply column_continuous.measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]

abbrev cubeRows (d n : ℕ) := Measure.pi (fun _ : Fin d => cubeVector n)
abbrev cubeNoise (d l r : ℕ) := (cubeRows d r).prod (cubeRows r l)

def frameSize (Z : RawFrame d l r) := energy Z.1 + energy Z.2

theorem cubeVector_preserving (n : ℕ) :
    MeasurePreserving column (productLaw cubeLaw (Fin n)) (cubeVector n) :=
  ⟨column_continuous.measurable,rfl⟩

theorem cubeVector_lower (ht : 0 < t) (ht' : t ≤ 1) (v : Vec n) :
    ENNReal.ofReal ((cubePrice*t)^n*exp (-‖v‖^2)) •
      (cubeVector n).map (fun y => v+t • y) ≤ stdGaussian (Vec n) := by
  have hc := cubePrice_pos
  let f := fun i : Fin n => fun y : ℝ => v i+t*y
  have hf (i) : Measurable (f i) := by unfold f; fun_prop
  have hp := pi_lower (c := fun i => cubePrice*t*exp (-(v i^2)))
    (μ := fun i => cubeLaw.map (f i)) (ν := fun _ => gaussianReal 0 1)
    (fun _ => by positivity) (fun i => shifted_cube ht ht' (v i))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_sum,sum_neg_distrib,
    coord_energy,← Measure.pi_map_pi (μ := fun _ => cubeLaw) (fun i => (hf i).aemeasurable)] at hp
  have hh := map_lower hp (column_continuous (n := n)).measurable
  rw [← (column_gaussian n).map_eq,cubeVector,Measure.map_map (by fun_prop)
      column_continuous.measurable]
  rw [Measure.map_map column_continuous.measurable (by unfold f; fun_prop)] at hh
  exact hh

theorem cubeRows_lower (ht : 0 < t) (ht' : t ≤ 1) (V : Fin d → Vec n) :
    ENNReal.ofReal ((cubePrice*t)^(n*d)*exp (-energy V)) •
      (cubeRows d n).map (fun y => V+t • y) ≤ gaussianColumns d n := by
  have hc := cubePrice_pos
  let f := fun i : Fin d => fun y : Vec n => V i+t • y
  have hf (i) : Measurable (f i) := by unfold f; fun_prop
  have hp := pi_lower (c := fun i => (cubePrice*t)^n*exp (-‖V i‖^2))
    (μ := fun i => (cubeVector n).map (f i)) (ν := fun _ => stdGaussian (Vec n))
    (fun _ => by positivity) (fun i => cubeVector_lower ht ht' (V i))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_sum,sum_neg_distrib,
    ← pow_mul,← Measure.pi_map_pi (μ := fun _ => cubeVector n) (fun i => (hf i).aemeasurable)] at hp
  exact hp

theorem cubeNoise_lower (ht : 0 < t) (ht' : t ≤ 1) (Z : RawFrame d l r) :
    ENNReal.ofReal ((cubePrice*t)^(r*(d+l))*exp (-frameSize Z)) •
      (cubeNoise d l r).map (fun y => Z+t • y) ≤ frameLaw d l r := by
  have hc := cubePrice_pos
  have hh := prod_lower (by positivity) (cubeRows_lower ht ht' Z.1) (cubeRows_lower ht ht' Z.2)
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),mul_mul_mul_comm,← pow_add,
    ← exp_add,← neg_add,Nat.mul_comm l r,← Nat.mul_add] at hh
  exact hh

theorem cube_mass (ht : 0 < t) (ht' : t ≤ 1) (Z : RawFrame d l r)
    (hZ : frameSize Z ≤ (r:ℝ)*(d+l)) {S : Set (RawFrame d l r)} (hS : MeasurableSet S)
    (hm : 1/2 ≤ (cubeNoise d l r).real {y | Z+t • y ∈ S}) :
    (cubePrice*exp (-1)*t)^(r*(d+l))/2 ≤ (frameLaw d l r).real S := by
  have hc := cubePrice_pos
  apply le_trans _ (real_lower (by positivity) (cubeNoise_lower ht ht' Z) S)
  rw [Measure.real_def,Measure.map_apply (Continuous.measurable (by fun_prop)) hS]
  rw [show cubePrice*exp (-1)*t = cubePrice*t*exp (-1) by ring,mul_pow,← exp_nat_mul,
    div_eq_mul_one_div]
  apply mul_le_mul _ hm (by norm_num) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  push_cast
  linarith
end TwoPoint
