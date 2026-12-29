import TwoPoint.Model

/-! §4 step 5 and §5.2. Convert Stieltjes transform estimates or global
spectral moments into actual counts, with multiplicities. -/
noncomputable section
open Finset
namespace TwoPoint

def poisson (v x : ℝ) := v/(x^2+v^2)

theorem poisson_nonneg {v : ℝ} (hv : 0 < v) (x : ℝ) :
    0 ≤ poisson v x := by unfold poisson; positivity

theorem poisson_outside {v x L : ℝ} (hv : 0 < v) (hL : 0 < L)
    (hx : v < |x|) : poisson (v/L) x ≤ 2/L * poisson v x := by
  unfold poisson
  have h : v^2 ≤ x^2 := by nlinarith [sq_abs x]
  have hz : 0 < v/L := by positivity
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : x^2 + v^2 ≤ 2*(x^2+(v/L)^2) := by nlinarith [sq_nonneg (v/L)]
  convert mul_le_mul_of_nonneg_left hs hz.le using 1
  ring

theorem poisson_inside {v x : ℝ} (hv : 0 < v) (hx : |x| ≤ v) :
    1/(2*v) ≤ poisson v x := by
  unfold poisson
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_abs x,abs_nonneg x]

theorem poisson_ceiling {v : ℝ} (hv : 0 < v) (x : ℝ) :
    poisson v x ≤ 1/v := by
  unfold poisson
  rw [div_le_div_iff₀ (by positivity) hv]
  nlinarith [sq_nonneg x]

theorem bulk_counts {n : ℕ} (x : Fin n → ℝ) {c C v L : ℝ}
    (hv : 0 < v) (hL : 0 < L) (hscale : 2*C/L ≤ c/2)
    (hu : ∑ i, poisson v (x i) ≤ C*n)
    (hl : c*n ≤ ∑ i, poisson (v/L) (x i)) :
    let count := (univ.filter fun i => |x i| ≤ v).card
    c*n*v/(2*L) ≤ count ∧ (count : ℝ) ≤ 2*C*n*v := by
  let S := univ.filter fun i => |x i| ≤ v
  have h₁ : ∑ i ∈ S, 1/(2*v) ≤ ∑ i, poisson v (x i) := by
    unfold S
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · exact poisson_inside hv hi
    · exact poisson_nonneg hv _
  have h₂ : ∑ i, poisson (v/L) (x i) ≤
      (∑ _i ∈ S, L/v) + (2/L)*(∑ i, poisson v (x i)) := by
    unfold S
    rw [sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · have h := poisson_ceiling (div_pos hv hL) (x i)
      rw [one_div,inv_div] at h
      exact h.trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (poisson_nonneg hv _)))
    · rw [zero_add]
      exact poisson_outside hv hL (lt_of_not_ge hi)
  simp only [sum_const,nsmul_eq_mul] at h₁ h₂
  change c*n*v/(2*L) ≤ (S.card:ℝ) ∧ (S.card:ℝ) ≤ 2*C*n*v
  constructor
  · have hu' := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2/L)
    have hl' := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg (α := ℝ) n)
    rw [show 2/L * (C*n) = 2*C/L*n by ring] at hu'
    have h : c*n/2 ≤ (S.card:ℝ)*(L/v) := by linarith
    rw [← mul_div_assoc,le_div_iff₀ hv] at h
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have h := h₁.trans hu
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
    linarith

private theorem side_mass {A z y : ℝ} (hA : 0 < A) (hz : 0 < z) (h : |y| ≤ A) :
    y^2 + A*y ≤ 2*A*z + (if z ≤ y then 2*A^2 else 0) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  split_ifs with hy
  · nlinarith
  · rcases le_total y 0 with h'|h'
    · nlinarith
    · nlinarith

theorem positive_count {n : ℕ} (x : Fin n → ℝ) {A : ℝ} (hA : 0 < A)
    (hmax : ∀ i, |x i| ≤ A) (htr : |∑ i, x i| ≤ n/(4*A))
    (hsq : (n:ℝ)/2 ≤ ∑ i, (x i)^2) :
    (n:ℝ)/(16*A^2) ≤ (univ.filter fun i => 1/(16*A) ≤ x i).card := by
  let z := 1/(16*A)
  have hz : 0 < z := by unfold z; positivity
  have h := sum_le_sum (s := univ) fun i _ => side_mass hA hz (hmax i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h
  have he : 2*A*z = 1/8 := by unfold z; field_simp; ring
  rw [he] at h
  have htr' := (abs_le.mp htr).1
  rw [neg_le, le_div_iff₀ (by positivity)] at htr'
  rw [div_le_iff₀ (by positivity)]
  unfold z at h
  linarith

theorem macroscopic_counts {n : ℕ} (x : Fin n → ℝ) {A : ℝ} (hA : 0 < A)
    (hmax : ∀ i, |x i| ≤ A) (htr : |∑ i, x i| ≤ n/(4*A))
    (hsq : (n:ℝ)/2 ≤ ∑ i, (x i)^2) :
    (n:ℝ)/(16*A^2) ≤ (univ.filter fun i => 1/(16*A) ≤ x i).card ∧
    (n:ℝ)/(16*A^2) ≤ (univ.filter fun i => x i ≤ -(1/(16*A))).card := by
  refine ⟨positive_count x hA hmax htr hsq,?_⟩
  have h := positive_count (fun i => -x i) hA (by simpa using hmax)
    (by simpa [Finset.sum_neg_distrib] using htr) (by simpa using hsq)
  simpa only [le_neg,neg_le] using h

end TwoPoint
