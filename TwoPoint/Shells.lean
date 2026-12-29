import TwoPoint.Box
import TwoPoint.Errors

/-! §5.2. Sum the frequency boxes using radii (j+1)²U.
The contribution past saturation is charged only on D. -/

noncomputable section
open MeasureTheory Real Set Filter
namespace TwoPoint

def shellCost (c : ℝ) (r : ℕ) (j : ℕ) :=
  ((j:ℝ)+1)^(2*r) * err c j

theorem shell_summable {c : ℝ} (hc : 0 < c) (r : ℕ) : Summable (shellCost c r) := by
  have h := ((summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul (2*r) hc)).mul_right (exp c)
  apply h.congr
  intro j
  simp only [shellCost,err,Nat.cast_add,Nat.cast_one,mul_assoc,← exp_add]
  congr 2
  ring

theorem shell_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T H F : Ω → ℝ) (box : ℝ → Set Ω) (D : Set Ω) (r m : ℕ)
    {U c C E W : ℝ} (hU : 1 ≤ U) (hc : 0 < c) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hd : MeasurableSet D) (hfin : μ D ≠ ⊤) (hf : IntegrableOn F D μ)
    (hT : ∀ z, 0 ≤ T z) (hh : ∀ z, 0 ≤ H z ∧ H z ≤ 1)
    (hb : ∀ R, 1 ≤ R → MeasurableSet (box R) ∧ (∀ z, T z < R → z ∈ box R) ∧
      IntegrableOn H (box R) μ ∧ (∫ z in box R, H z ∂μ) ≤ W*R^r)
    (h : ∀ z ∈ D, F z ≤ E + C * (H z * err c (min m (√(T z/U))))) :
    (∫ z in D, F z ∂μ) ≤ μ.real D * (E+C*err c m) +
      C*(W*U^r*(∑' j, shellCost c r j)) := by
  let R := fun j : ℕ => ((j:ℝ)+1)^2*U
  have hu : 0 < U := by linarith
  have hr : ∀ j, 1 ≤ R j := fun j => one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by simp)) hU
  let g := fun (j : ℕ) (z : Ω) => (box (R j)).indicator H z * err c j
  have hg : ∀ j z, 0 ≤ g j z := fun j z => mul_nonneg
    (Set.indicator_nonneg (fun x _ => (hh x).1) z) (err_pos _ _).le
  have hi : ∀ j, Integrable (g j) μ := by
    intro j
    obtain ⟨hm,_,hi,_⟩ := hb _ (hr j)
    exact ((integrable_indicator_iff hm).mpr hi).mul_const _
  have hint : ∀ j, (∫ z in D, g j z ∂μ) ≤ W*U^r*shellCost c r j := by
    intro j
    obtain ⟨hm,_,hi',hle⟩ := hb _ (hr j)
    apply (setIntegral_le_integral (hi j) (Eventually.of_forall (hg j))).trans
    unfold g
    rw [integral_mul_const, integral_indicator hm]
    apply (mul_le_mul_of_nonneg_right hle (err_pos _ _).le).trans
    unfold R shellCost
    rw [mul_pow,← pow_mul]
    exact le_of_eq (by ring)
  let S := Finset.range m
  have hS : IntegrableOn (fun z => ∑ j ∈ S, g j z) D μ :=
    (integrable_finsetSum S fun j _ => hi j).integrableOn
  have hm : ∀ z, H z * err c (min m (√(T z/U))) ≤
      err c m + ∑ j ∈ S, g j z := by
    intro z
    rcases le_or_gt (m:ℝ) (√(T z/U)) with hz|hz
    · rw [min_eq_left hz]
      exact (mul_le_of_le_one_left (err_pos _ _).le (hh z).2).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hg j z))
    rw [min_eq_right hz.le]
    let j := ⌊√(T z/U)⌋₊
    have hj : j ∈ S := Finset.mem_range.mpr ((Nat.floor_lt (sqrt_nonneg _)).mpr hz)
    have hR : T z < R j := (div_lt_iff₀ hu).mp
      ((Real.sqrt_lt (div_nonneg (hT z) hu.le) (by positivity)).mp
        (Nat.lt_floor_add_one _))
    apply le_trans _ (le_add_of_nonneg_left (err_pos _ _).le)
    apply le_trans _ (Finset.single_le_sum (f := fun i => g i z) (fun i _ => hg i z) hj)
    unfold g
    rw [indicator_of_mem ((hb _ (hr j)).2.1 z hR)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Nat.floor_le (sqrt_nonneg _)) (by linarith))) (hh z).1
  have hconst : IntegrableOn (fun _ => E+C*err c m) D μ := integrableOn_const hfin
  apply (setIntegral_mono_on hf (hconst.add (hS.const_mul C)) hd ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add hconst (hS.const_mul C),setIntegral_const,smul_eq_mul,integral_const_mul,
      integral_finsetSum _ (fun j _ => (hi j).integrableOn)]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hC
    apply (Finset.sum_le_sum (s := S) (fun j _ => hint j)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((shell_summable hc r).sum_le_tsum _
      (by intro j _; unfold shellCost err; positivity)) (by positivity)
  · intro z hz
    apply (h z hz).trans
    dsimp
    linarith [mul_le_mul_of_nonneg_left (hm z) hC]
end TwoPoint
