import TwoPoint.HeightFailure

/-! Descend through the dyadic heights above v. Only the lower and upper
bounds for the imaginary part are required for the counting theorem. -/
noncomputable section
open Real MeasureTheory
namespace TwoPoint
variable {B K r δ a v x : ℝ}

theorem height_top {N : ℝ} (hv : 0 < v) (h : v ≤ N) :
    ∃ J, N ≤ stepHeight v J ∧ stepHeight v J ≤ 2*N := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hv).mpr h)
    (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hv] at hk
  rw [div_lt_iff₀ hv] at hk'
  exact ⟨k+1,hk'.le,by unfold stepHeight; rw [pow_succ]; linarith⟩

def startHeight (B a : ℝ) := max 2 (max (4/a) (4/rowRate B 4 a))

theorem Sample.descent (s : Sample B) (P : Interior K r δ a) (hK : K < 2)
    (hx : |x| ≤ K*s.N) (hv : startHeight B a ≤ v) (h : v ≤ s.N) :
    s.μ.real {ω | ¬ s.passes ω x r v} ≤
      (12/(r*δ/6))/(1-exp (-(rowRate B 4 a))) * err (rowRate B 4 a) v := by
  obtain ⟨hv₂,hv'⟩ := max_le_iff.mp hv
  obtain ⟨ha,hc⟩ := max_le_iff.mp hv'
  have hn : 2 ≤ s.n := by exact_mod_cast hv₂.trans h
  have hv₀ : 0 < v := by linarith
  obtain ⟨J,hJ,hu⟩ := height_top hv₀ h
  let E := fun k => {ω | ¬ s.passes ω x r (stepHeight v k)}
  have hr := P.radius
  have hd := P.error
  have h₀ : E 0 = {ω | ¬ s.passes ω x r v} := by simp [E,stepHeight]
  rw [← h₀,div_mul_eq_mul_div]
  apply first_failure s.μ E J (by positivity)
    (rowRate_pos B (by norm_num) P.threshold) (by linarith : 1 ≤ v)
  intro k hk
  have he : stepHeight (stepHeight v k) (J-k) = stepHeight v J := by
    rw [step_step,Nat.add_sub_of_le hk]
  have hvk := step_ge hv₀ k
  apply le_trans _ (s.first_failure_tail P hK hx hn (by linarith : 1 ≤ stepHeight v k)
    (ha.trans hvk) (hc.trans hvk) (J := J-k) (he.symm ▸ hJ) (he.symm ▸ hu))
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨hf,hp⟩
  refine ⟨hf,?_⟩
  intro l hl hl'
  rw [step_step]
  exact not_not.mp (hp (k+l) (by omega) (by omega))

theorem stieltjes_bulk (B : ℝ) (hK : 0 < K) (hK' : K < 2) :
    ∃ r c C T : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ T ∧
      ∀ (s : Sample B) (x v : ℝ), |x| ≤ K*s.N → T ≤ v → v ≤ s.N →
        s.μ.real {ω | ¬ s.passes ω x r v} ≤ C*err c v := by
  obtain ⟨r,δ,a,P⟩ := interior_exists hK hK'
  have hc := rowRate_pos B (by norm_num : (0:ℝ) < 4) P.threshold
  have hr := P.radius
  have hd := P.error
  have h := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  exact ⟨r,rowRate B 4 a,(12/(r*δ/6))/(1-exp (-(rowRate B 4 a))),startHeight B a,
    hr,P.small,hc,by positivity,(by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _),
    fun s _ _ => s.descent P hK'⟩
end TwoPoint
