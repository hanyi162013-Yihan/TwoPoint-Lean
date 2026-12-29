import TwoPoint.LaplaceBall
import TwoPoint.SmallScales

/-! Lemma 3.3, step 2. Apply the torus estimate only on the complementary
coordinates. We retain the full product space and zero the other coefficients. -/
noncomputable section
open Real Finset MeasureTheory
namespace TwoPoint
variable {B c : ℝ} {n : ℕ} {p : Tolerances} {L : Submodule ℝ (Vec n)}

def doubled (I : Finset (Fin n)) (z : Vec n) (i : Fin n) :=
  if i ∈ I then 2*z i else 0

theorem Regular.restricted_frequency (hr : Regular p L) {z : Vec n} (hz : z ∈ L)
    {I : Finset (Fin n)} (hi : (Iᶜ.card:ℝ) ≤ 2*p.μ*n)
    (ht : 4*upperScale B*‖z‖ ≤ exp (p.b*n)) (b : ℝ) (hb : 1/2 ≤ b)
    (hb' : b ≤ 2*upperScale B) :
    min ((p.γ*p.ρ)^2*‖z‖^2) (p.α^2*n) ≤ torSq (fun i => b*doubled I z i) := by
  by_cases he : z = 0
  · rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact (min_le_left _ _).trans (sum_nonneg fun i _ => sq_nonneg _)
  have hp := norm_pos_iff.mpr he
  have hρ := p.positive.2.1
  have hγ := p.positive.2.2.1
  have hα := p.positive.2.2.2.1
  have hb0 : 0 < b := by linarith
  let v := ‖z‖⁻¹ • z
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  obtain ⟨hm,H⟩ := hr v (L.smul_mem _ hz) hv I hi
  have hm0 := hρ.trans_le hm
  have hm1 : partNorm I v ≤ 1 := by rw [partNorm_eq]; exact (cut_le I v).trans hv.le
  let u := 2*b*‖z‖*partNorm I v
  have hu : u ≤ exp (p.b*n) := by
    apply (mul_le_of_le_one_right (by positivity) hm1).trans
    exact (mul_le_mul_of_nonneg_right (by linarith) hp.le).trans ht
  have hu' : p.γ*p.ρ*‖z‖ ≤ p.γ*u := by
    have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ 2*b by linarith) hp.le
    have h₂ := mul_le_mul h₁ hm hρ.le (by positivity)
    unfold u
    linarith [mul_le_mul_of_nonneg_left h₂ hγ.le]
  have htor : min (p.γ*p.ρ*‖z‖) (p.α*√(n:ℝ)) ≤
      √(torSq (fun i => b*doubled I z i)) := by
    apply (min_le_min hu' le_rfl).trans
    apply (H u (by unfold u; positivity) hu).trans
    apply Real.sqrt_le_sqrt
    apply le_trans _ (sum_le_univ_sum_of_nonneg
      (fun i => sq_nonneg (tor (b*doubled I z i))) (s := I))
    apply sum_le_sum
    intro i hi'
    have heq : u*v i/partNorm I v = b*doubled I z i := by
      rw [doubled,ite_eq_left hi']
      change 2*b*‖z‖*partNorm I v*(‖z‖⁻¹*z i)/partNorm I v = _
      field_simp
    rw [heq]
  have hpow := pow_le_pow_left₀ (by positivity) htor 2
  rw [Real.sq_sqrt (show 0 ≤ torSq (fun i => b*doubled I z i)
    from sum_nonneg fun i _ => sq_nonneg _)] at hpow
  apply le_trans _ hpow
  rcases le_total (p.γ*p.ρ*‖z‖) (p.α*√(n:ℝ)) with hle|hle
  · rw [min_eq_left hle,mul_pow (p.γ*p.ρ) ‖z‖]
    exact min_le_left _ _
  · rw [min_eq_right hle,mul_pow p.α _,sq_sqrt (by positivity)]
    exact min_le_right _ _

theorem restricted_decay {μ : Measure ℝ} (h : TorusBound μ B c)
    (hr : Regular p L) {z : Vec n} (hz : z ∈ L)
    {I : Finset (Fin n)} (hi : (Iᶜ.card:ℝ) ≤ 2*p.μ*n)
    (ht : 4*upperScale B*‖z‖ ≤ exp (p.b*n)) :
    ‖∫ ω, wave (2*π*rowForm (doubled I z) ω) ∂productLaw μ (Fin n)‖ ≤
      exp (-(c*(p.γ*p.ρ)^2)*‖z‖^2)+err (flatRate p c) n := by
  apply (h _ (by positivity) (hr.restricted_frequency hz hi ht)).trans
  unfold flatRate err
  rcases le_total ((p.γ*p.ρ)^2*‖z‖^2) (p.α^2*n) with hle|hle
  · rw [min_eq_left hle,← mul_assoc,← neg_mul]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [min_eq_right hle,← mul_assoc,← neg_mul c (p.α^2)]
    exact le_add_of_nonneg_left (exp_pos _).le

end TwoPoint
