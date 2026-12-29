import TwoPoint.LazyLaw

/-! The Fourier estimate throughout a regular span. This formulation
is common to the original and the independently masked difference law. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {B c : ℝ} {n : ℕ} {p : Tolerances} {L : Submodule ℝ (Vec n)}

theorem Regular.frequency (hr : Regular p L) {z : Vec n} (hz : z ∈ L)
    (ht : 2*upperScale B*‖z‖ ≤ exp (p.b*n)) (b : ℝ) (hb : 1/2 ≤ b)
    (hb' : b ≤ 2*upperScale B) :
    min ((p.γ/2)^2*‖z‖^2) (p.α^2*n) ≤ torSq (fun i => b*z i) := by
  have hn := norm_nonneg z
  by_cases he : z = 0
  · rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact (min_le_left _ _).trans (sum_nonneg fun i _ => sq_nonneg _)
  have hp := norm_pos_iff.mpr he
  have hμ := p.positive.1
  have hγ := p.positive.2.2.1
  have hα := p.positive.2.2.2.1
  let v := ‖z‖⁻¹ • z
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  have hm : partNorm univ v = 1 := by rw [partNorm,unit_mass hv,sqrt_one]
  have h := (hr v (L.smul_mem _ hz) hv univ (by simp; positivity)).2
    (b*‖z‖) (mul_pos (by linarith) hp)
    ((mul_le_mul_of_nonneg_right hb' hn).trans ht)
  have heq : ∀ i, b*‖z‖ * v i/partNorm univ v = b*z i := by
    intro i
    rw [hm,div_one]
    change b*‖z‖*(‖z‖⁻¹*z i) = _
    field_simp
  simp_rw [heq] at h
  have hbound : min (p.γ/2*‖z‖) (p.α*√(n:ℝ)) ≤ √(torSq (fun i => b*z i)) := by
    apply le_trans _ h
    exact min_le_min (by linarith [mul_le_mul_of_nonneg_right hb (mul_nonneg hγ.le hn)]) le_rfl
  have hpow := pow_le_pow_left₀ (by positivity) hbound 2
  rw [Real.sq_sqrt (show 0 ≤ torSq (fun i => b*z i) from sum_nonneg fun i _ => sq_nonneg _)] at hpow
  apply le_trans _ hpow
  rcases le_total (p.γ/2*‖z‖) (p.α*√(n:ℝ)) with hle|hle
  · rw [min_eq_left hle,mul_pow]
    exact min_le_left _ _
  · rw [min_eq_right hle,mul_pow,sq_sqrt (by positivity)]
    exact min_le_right _ _

def gaussRate (p : Tolerances) (c : ℝ) := c*(p.γ/2)^2
def flatRate (p : Tolerances) (c : ℝ) := c*p.α^2

theorem gaussRate_pos (p : Tolerances) (hc : 0 < c) : 0 < gaussRate p c := by
  have := p.positive.2.2.1
  unfold gaussRate
  positivity

theorem flatRate_pos (p : Tolerances) (hc : 0 < c) : 0 < flatRate p c := by
  have := p.positive.2.2.2.1
  unfold flatRate
  positivity

theorem regular_decay {μ : Measure ℝ} (h : TorusBound μ B c) (_hc : 0 < c)
    (hr : Regular p L) {z : Vec n} (hz : z ∈ L)
    (ht : 2*upperScale B*‖z‖ ≤ exp (p.b*n)) :
    ‖∫ ω, wave (2*π*rowForm z ω) ∂productLaw μ (Fin n)‖ ≤
      exp (-gaussRate p c*‖z‖^2)+err (flatRate p c) n := by
  apply (h z (by positivity) (hr.frequency hz ht)).trans
  unfold gaussRate flatRate err
  rcases le_total ((p.γ/2)^2*‖z‖^2) (p.α^2*n) with hle|hle
  · rw [min_eq_left hle,← mul_assoc,← neg_mul]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [min_eq_right hle,← mul_assoc,← neg_mul c (p.α^2)]
    exact le_add_of_nonneg_left (exp_pos _).le

end TwoPoint
