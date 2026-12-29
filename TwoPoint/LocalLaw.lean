import TwoPoint.Counts
import TwoPoint.Errors

/-! §4. Deterministic resolvent comparisons, stability of the
semicircle root, and summation of first failures over the descent. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint

theorem poisson_heights {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (x : ℝ) :
    u/v * poisson u x ≤ poisson v x ∧ poisson v x ≤ v/u * poisson u x := by
  have hv := hu.trans_le huv
  have h : u^2 ≤ v^2 := by nlinarith
  unfold poisson
  constructor
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hv]
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]
  · rw [← mul_div_assoc,div_mul_cancel₀ _ hu.ne']
    exact div_le_div_of_nonneg_left hv.le (by positivity) (by linarith)

theorem higher_height {u w T c Q R S : ℝ} (hu : 0 < u) (ht : 0 < T)
    (hwu : u ≤ w) (hw : w ≤ c*T*u) (hq : Q < 1/T)
    (hr : R ≤ w/u*Q) (hs : 2*c ≤ S) : R-S < -c := by
  have h1 : w/u ≤ c*T := (div_le_iff₀ hu).mpr hw
  have h2 := mul_lt_mul_of_pos_left hq (div_pos (hu.trans_le hwu) hu)
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1/T)
  rw [show c*T*(1/T) = c by field_simp] at h3
  linarith

theorem schur_stability {z e : ℂ} {c a : ℝ} (hc : 0 < c)
    (hz : c ≤ ‖z‖) (he : ‖e‖ ≤ a) (ha : a ≤ c/2) :
    ‖-(z+e)⁻¹ + z⁻¹‖ ≤ 2*a/c^2 := by
  have hze : c/2 ≤ ‖z+e‖ := by
    have h := norm_sub_le (z+e) e
    rw [add_sub_cancel_right] at h
    linarith
  have hz0 := norm_pos_iff.mp (hc.trans_le hz)
  have hze0 := norm_pos_iff.mp (by linarith : 0 < ‖z+e‖)
  rw [show -(z+e)⁻¹ + z⁻¹ = e/(z*(z+e)) by field_simp; ring,
    norm_div,norm_mul]
  have ha' := (norm_nonneg _).trans he
  calc
    _ ≤ a/(c*(c/2)) := div_le_div₀ ha' he (by positivity)
      (mul_le_mul hz hze (by positivity) (norm_nonneg _))
    _ = _ := by field_simp

theorem root_stability {s z m : ℂ} {c δ : ℝ} (hc : 0 < c)
    (hs : 0 ≤ s.im) (hz : 0 ≤ z.im) (hm : c ≤ m.im)
    (hroot : m^2+z*m+1=0) (herr : ‖s^2+z*s+1‖ ≤ δ) :
    ‖s-m‖ ≤ δ/c := by
  have he : (s-m)*(s+z+m) = s^2+z*s+1 := by linear_combination -hroot
  have h : c ≤ ‖s+z+m‖ := by
    apply le_trans _ (Complex.im_le_norm _)
    simp only [Complex.add_im]
    linarith
  rw [le_div_iff₀ hc]
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  rwa [← norm_mul,he]

theorem fixed_point_residual {s z : ℂ} {K δ : ℝ} (hz : z+s ≠ 0)
    (hK : ‖z+s‖ ≤ K) (he : ‖s+(z+s)⁻¹‖ ≤ δ) :
    ‖s^2+z*s+1‖ ≤ K*δ := by
  have hh : s^2+z*s+1 = (z+s)*(s+(z+s)⁻¹) := by
    rw [mul_add,mul_inv_cancel₀ hz]
    ring
  rw [hh,norm_mul]
  exact mul_le_mul hK he (norm_nonneg _) ((norm_nonneg _).trans hK)

theorem dyadic_error {c n : ℝ} (hc : 0 < c) (hn : 1 ≤ n) (k : ℕ) :
    err c (2^k*n) ≤ err c n * (exp (-c))^k := by
  unfold err
  rw [← exp_nat_mul,← exp_add]
  apply exp_le_exp.mpr
  have h : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have h₁ := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ n)
  have h₂ : (k:ℝ) ≤ k*n := le_mul_of_one_le_right (by positivity) hn
  have h₃ : n+k ≤ 2^k*n := by linarith
  linarith [mul_le_mul_of_nonneg_left h₃ hc.le]

/-- Descend from height 2^J v to v. Each event in the hypothesis
means failure at k after all larger heights have passed. -/
theorem first_failure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (fail : ℕ → Set Ω) (J : ℕ) {C c n : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hn : 1 ≤ n)
    (h : ∀ k ≤ J, μ.real {ω | ω ∈ fail k ∧ ∀ l, k < l → l ≤ J → ω ∉ fail l}
        ≤ C*err c (2^k*n)) :
    μ.real (fail 0) ≤ C*err c n / (1-exp (-c)) := by
  classical
  let E := fun k => {ω | ω ∈ fail k ∧ ∀ l, k < l → l ≤ J → ω ∉ fail l}
  have hs : fail 0 ⊆ ⋃ k ∈ range (J+1), E k := by
    intro ω hw
    let S := (range (J+1)).filter fun k => ω ∈ fail k
    have hne : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),hw⟩⟩
    let k := S.max' hne
    obtain ⟨hk,hω⟩ := mem_filter.mp (S.max'_mem hne)
    refine Set.mem_iUnion₂.mpr ⟨k,hk,hω,?_⟩
    intro l hkl hl hw'
    exact hkl.not_ge (le_max' S l (mem_filter.mpr ⟨mem_range.mpr (by omega),hw'⟩))
  have hq := exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hg : (∑ k ∈ range (J+1), exp (-c)^k) ≤ 1/(1-exp (-c)) := by
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := J+1) (exp_pos _).le hq
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  rw [show C*err c n / (1-exp (-c)) = C*err c n*(1/(1-exp (-c))) by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (mul_nonneg hC (err_pos _ _).le))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [mul_assoc C]
  exact (h k (Nat.le_of_lt_succ (mem_range.mp hk))).trans
    (mul_le_mul_of_nonneg_left (dyadic_error hc hn _) hC)

end TwoPoint
