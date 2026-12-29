import TwoPoint.Esseen
import TwoPoint.Translation

/-! Scalar small balls modulo one for a Gaussian projection. We test
the torus distance with a finite progression of Fourier frequencies. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {r m : ℕ} {a : ℝ}

theorem tor_mode (x : ℝ) (k : ℤ) :
    cos (2*π*(k*tor x)) = cos (2*π*(k*x)) := by
  unfold tor
  rw [← cos_sub_int_mul_two_pi (2*π*(k*x)) (k*round x),Int.cast_mul]
  rcases le_total 0 (x-round x) with h|h
  · rw [abs_of_nonneg h]; congr 1; ring
  · rw [abs_of_nonpos h,← cos_neg (2*π*(k*(-(x-round x))))]
    congr 1; ring

theorem gaussian_mode (v : Vec r) (k : ℤ) :
    (∫ g, cos (2*π*(k*tor ⟪g,v⟫)) ∂stdGaussian (Vec r)) =
      exp (-(2*π^2*(k:ℝ)^2*‖v‖^2)) := by
  simp_rw [tor_mode]
  simpa using gaussian_shift_cos v (k:ℝ) 0

def modeTest (v : Vec r) (g : Vec r) (i : Fin m) := (m:ℝ)*i.val*tor ⟪g,v⟫

theorem mode_sum (v : Vec r) (hm : 0 < (m:ℝ)) (hv : 1 ≤ (m:ℝ)*‖v‖^2) (i : Fin m) :
    (∑ j : Fin m, ∫ g, cos (2*π*(modeTest v g i-modeTest v g j))
      ∂stdGaussian (Vec r)) ≤ 2 := by
  classical
  apply le_trans (b := ∑ j : Fin m, ((if i = j then (1:ℝ) else 0) + 1/m))
  · refine sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    rw [ite_eq_right hij,zero_add]
    let k : ℤ := (m:ℤ)*((i.val:ℤ)-j.val)
    have h (g : Vec r) : modeTest v g i-modeTest v g j = (k:ℝ)*tor ⟪g,v⟫ := by
      unfold modeTest k
      push_cast
      ring
    simp_rw [h]
    rw [gaussian_mode,exp_neg,← one_div]
    apply one_div_le_one_div_of_le hm
    apply le_trans _ (add_one_le_exp _)
    have hk : (m:ℝ) ≤ |(k:ℝ)| := by
      have hne : (i.val:ℤ)-j.val ≠ 0 := sub_ne_zero.mpr (by
        exact_mod_cast show i.val ≠ j.val from fun e => hij (Fin.ext e))
      have hle : 1 ≤ |((i.val:ℤ)-j.val:ℤ)| := Int.one_le_abs hne
      have hle' : (1:ℝ) ≤ |(((i.val:ℤ)-j.val:ℤ):ℝ)| := by exact_mod_cast hle
      unfold k
      rw [Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_pos hm]
      exact le_mul_of_one_le_right hm.le hle'
    have hk' := pow_le_pow_left₀ hm.le hk 2
    rw [sq_abs] at hk'
    have hp : 1 ≤ 2*π^2 := by nlinarith [pi_gt_three]
    have hz := mul_le_mul_of_nonneg_right
      (hk'.trans (le_mul_of_one_le_left (sq_nonneg _) hp)) (sq_nonneg ‖v‖)
    linarith [mul_le_mul_of_nonneg_left hv hm.le]
  · rw [sum_add_distrib]
    simp [hm.ne']
    norm_num

theorem gaussian_tor_small (v : Vec r) (hm : 0 < (m:ℝ)) (hv : 1 ≤ (m:ℝ)*‖v‖^2)
    {u : ℝ} (hmu : 2*π*m*m*u ≤ 1) :
    (stdGaussian (Vec r)).real {g | tor ⟪g,v⟫ < u} ≤ 8/m := by
  let ν := (Measure.count : Measure (Fin m))
  have hν : ν.real Set.univ = m := by
    simp [ν,Measure.real_def,Measure.count_apply_finite _ (Set.finite_univ)]
  have hmeas : Measurable tor := tor_lipschitz.continuous.measurable
  have hh := esseen (stdGaussian (Vec r)) ν (modeTest v)
    (by unfold Function.uncurry modeTest; fun_prop)
    (S := {g | tor ⟪g,v⟫ < u}) (measurableSet_lt (by fun_prop) measurable_const)
    (by
      intro g hg
      filter_upwards with i
      change tor ⟪g,v⟫ < u at hg
      unfold modeTest
      have ht := tor_nonneg ⟪g,v⟫
      rw [abs_of_nonneg (by positivity),← mul_assoc,← mul_assoc]
      have hi : (i.val:ℝ) ≤ m := by exact_mod_cast i.isLt.le
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) hg.le ht
        (by positivity)).trans hmu)
    (M := 2) (by
      filter_upwards with i
      rw [show ν = Measure.count by rfl,integral_count]
      exact mode_sum v hm hv i)
  rw [hν] at hh
  apply (le_div_iff₀ hm).mpr
  apply le_of_mul_le_mul_right _ hm
  linarith
end TwoPoint
