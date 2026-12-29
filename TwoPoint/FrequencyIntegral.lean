import TwoPoint.Shells

/-! Lemma 5.2 from the pointwise tests (5.7) and (5.8).
No independence of the affine forms is assumed. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint

theorem three_eighths {f H J A e d : ℝ} (hf : 0 ≤ f) (hA : 1 ≤ A)
    (hH : 0 ≤ H) (hH' : H ≤ 1) (hJ : 0 ≤ J) (hJ' : J ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h₁ : f^(1/8:ℝ) ≤ A*(H+e)) (h₂ : f^(1/8:ℝ) ≤ A*(J+e))
    (h₃ : f^(1/8:ℝ) ≤ A*d) :
    f^(3/8:ℝ) ≤ 3*A^3*e + A^3*(H*J*d) := by
  have ha : 0 ≤ A := by linarith
  have h : (H+e)*(J+e) ≤ H*J+3*e := by nlinarith
  have h' : (H+e)*(J+e)*d ≤ H*J*d+3*e := by
    nlinarith [mul_le_mul_of_nonneg_right h hd]
  have hn : 0 ≤ f^(1/8:ℝ) := by positivity
  rw [show (3:ℝ)/8 = 1/8*(3:ℕ) by norm_num, Real.rpow_mul_natCast hf, pow_succ,sq]
  apply (mul_le_mul (mul_le_mul h₁ h₂ hn (by positivity)) h₃ hn (by positivity)).trans
  apply le_trans _ (show A^3*(H*J*d+3*e) = _ by ring).le
  rw [show A*(H+e)*(A*(J+e))*(A*d) = A^3*((H+e)*(J+e)*d) by ring]
  exact mul_le_mul_of_nonneg_left h' (by positivity)

def freqRadius (z : ℝ × ℝ) := max |z.1| |z.2|
def freqRect (R : ℝ) : Set (ℝ × ℝ) := (Ioc (-R) R) ×ˢ (Ioc (-R) R)
def freqProduct (a c : ℝ) (b d : ℝ → ℝ) (z : ℝ × ℝ) :=
  factor (a*z.1+b z.2) * factor (c*z.2+d z.1)

theorem product_boxes {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    {b d : ℝ → ℝ} (hb : Measurable b) (hd : Measurable d) (R : ℝ) (hr : 1 ≤ R) :
    MeasurableSet (freqRect R) ∧ (∀ z, freqRadius z < R → z ∈ freqRect R) ∧
      IntegrableOn (freqProduct a c b d) (freqRect R) ∧
      (∫ z in freqRect R, freqProduct a c b d z) ≤
        (32/3)*(max 1 |a| * max 1 |c|)^(-1/8:ℝ)*R^2 := by
  refine ⟨measurableSet_Ioc.prod measurableSet_Ioc,?_,?_⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hz
    exact ⟨⟨(abs_lt.mp h₁).1,(abs_lt.mp h₁).2.le⟩,⟨(abs_lt.mp h₂).1,(abs_lt.mp h₂).2.le⟩⟩
  unfold IntegrableOn freqRect
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  constructor
  · let μ := (boxAxis R).prod (boxAxis R)
    exact (factor_L2 μ (F := fun z => a*z.1+b z.2) (by fun_prop)).integrable_mul
      (factor_L2 μ (F := fun z => c*z.2+d z.1) (by fun_prop))
  · rw [mul_right_comm]
    exact frequency_box hr ha hc b d hb hd

theorem frequency_integral_two (m : ℕ) {U c A a l : ℝ}
    (hU : 1 ≤ U) (hc : 0 < c) (hA : 1 ≤ A) (ha : a ≠ 0) (hl : l ≠ 0)
    {b d : ℝ → ℝ} (hb : Measurable b) (hd : Measurable d)
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (hfin : volume D ≠ ⊤)
    {F : ℝ × ℝ → ℝ} (hf : IntegrableOn (fun z => (F z)^(3/8:ℝ)) D)
    (ht : ∀ z ∈ D, 0 ≤ F z ∧
      (F z)^(1/8:ℝ) ≤ A*(factor (a*z.1+b z.2)+err c m) ∧
      (F z)^(1/8:ℝ) ≤ A*(factor (l*z.2+d z.1)+err c m) ∧
      (F z)^(1/8:ℝ) ≤ A*err c (min m (√(freqRadius z/U)))) :
    (∫ z in D, (F z)^(3/8:ℝ)) ≤ volume.real D*(3*A^3*err c m + A^3*err c m) +
      A^3*((32/3)*(max 1 |a| * max 1 |l|)^(-1/8:ℝ)*U^2*(∑' j, shellCost c 2 j)) := by
  have hA' : 0 < A := by linarith
  apply shell_bound volume freqRadius (freqProduct a l b d) _ freqRect D 2 m hU hc
    (by positivity) (by positivity) hD hfin hf (fun z => (abs_nonneg _).trans (le_max_left _ _))
    (fun _ => ⟨mul_nonneg (factor_nonneg _) (factor_nonneg _),
      (mul_le_of_le_one_right (factor_nonneg _) (factor_bound _)).trans (factor_bound _)⟩) (product_boxes ha hl hb hd)
  intro z hz
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ht z hz
  exact three_eighths h₀ hA (factor_nonneg _) (factor_bound _) (factor_nonneg _)
    (factor_bound _) (err_pos _ _).le (err_le_one hc.le (by positivity)) (err_pos _ _).le
    (err_le_one hc.le (by positivity)) h₁ h₂ h₃

theorem single_boxes {a : ℝ} (ha : a ≠ 0) (b R : ℝ) (hr : 1 ≤ R) :
    MeasurableSet (Ioc (-R) R) ∧ (∀ z, |z| < R → z ∈ Ioc (-R) R) ∧
      IntegrableOn (fun z => factor (a*z+b)) (Ioc (-R) R) ∧
      (∫ z in Ioc (-R) R, factor (a*z+b)) ≤
        (4/(1-1/8))*(max 1 |a|)^(-1/8:ℝ)*R^1 := by
  refine ⟨measurableSet_Ioc,fun _ h => ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩,?_,?_⟩
  · exact (factor_L2 (boxAxis R) (F := fun z => a*z+b) (by fun_prop)).integrable (by norm_num)
  · rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R),pow_one,mul_right_comm]
    simpa only [factor,neg_div] using
      frequency_slice (p := 1/8) (by norm_num) (by norm_num) hr a b ha

theorem frequency_integral_one (m : ℕ) {U c A a : ℝ}
    (hU : 1 ≤ U) (hc : 0 < c) (hA : 1 ≤ A) (ha : a ≠ 0)
    (b : ℝ) {D : Set ℝ} (hD : MeasurableSet D) (hfin : volume D ≠ ⊤)
    {F : ℝ → ℝ} (hf : IntegrableOn (fun z => (F z)^(3/8:ℝ)) D)
    (ht : ∀ z ∈ D, 0 ≤ F z ∧ F z ≤ 1 ∧
      (F z)^(1/8:ℝ) ≤ A*(factor (a*z+b)+err c m) ∧
      (F z)^(1/8:ℝ) ≤ A*err c (min m (√(|z|/U)))) :
    (∫ z in D, (F z)^(3/8:ℝ)) ≤ volume.real D*(3*A^3*err c m + A^3*err c m) +
      A^3*((4/(1-1/8))*(max 1 |a|)^(-1/8:ℝ)*U^1*(∑' j, shellCost c 1 j)) := by
  have hA' : 0 < A := by linarith
  apply shell_bound volume abs (fun z => factor (a*z+b)) _ (fun R => Ioc (-R) R) D 1 m hU hc
    (by positivity) (by positivity) hD hfin hf abs_nonneg
    (fun _ => ⟨factor_nonneg _,factor_bound _⟩) (single_boxes ha b)
  intro z hz
  obtain ⟨h₀,hle,h₁,h₃⟩ := ht z hz
  have h₂ : (F z)^(1/8:ℝ) ≤ A*(1+err c m) := (Real.rpow_le_one h₀ hle
    (by norm_num)).trans (one_le_mul_of_one_le_of_one_le hA
    (le_add_of_nonneg_right (err_pos _ _).le))
  simpa only [mul_one] using three_eighths h₀ hA (factor_nonneg _) (factor_bound _)
    zero_le_one le_rfl (err_pos _ _).le (err_le_one hc.le (by positivity)) (err_pos _ _).le
    (err_le_one hc.le (by positivity)) h₁ h₂ h₃

end TwoPoint
