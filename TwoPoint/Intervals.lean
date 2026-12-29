import TwoPoint.Iteration

/-! Specializing the uniform bootstrap to the actual interval events.
Use r = 0 in the bulk and r = 1 in the bounded range. Marginals are
included in the second family because at log Sᵢ = 0 one test disappears. -/
noncomputable section
open MeasureTheory
namespace TwoPoint
variable {B K : ℝ} {r k : ℕ}

def single (B K : ℝ) (r : ℕ) : Family B := fun s p d P =>
  ∃ x, |x| ≤ K*s.N ∧ 0 ≤ d ∧ d ≤ 1 ∧ p = s.μ.real (s.hit x d) ∧ P = s.N^r

def double (B K : ℝ) (r : ℕ) : Family B := fun s p d P =>
  single B K r s p d P ∨ ∃ x y t u, |x| ≤ K*s.N ∧ |y| ≤ K*s.N ∧ x ≠ y ∧
    0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧ p = s.μ.real (s.pair x y t u) ∧
    d = t*u ∧ P = s.N^r * (sep x y)⁻¹

theorem sep_pos {x y : ℝ} (h : x ≠ y) : 0 < sep x y :=
  lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr h))

theorem sep_cost {x y : ℝ} (h : x ≠ y) : 1 ≤ (sep x y)⁻¹ :=
  (one_le_inv₀ (sep_pos h)).mpr (min_le_left _ _)

theorem single_valid : Valid (single B K r) := by
  rintro s _ d _ ⟨x,_,hd,_,rfl,rfl⟩
  exact ⟨measureReal_le_one,hd,one_le_pow₀ s.one⟩

theorem double_valid : Valid (double B K r) := by
  rintro s p d P (h|⟨x,y,t,u,_,_,hxy,ht,_,hu,_,rfl,rfl,rfl⟩)
  · exact single_valid s p d P h
  · exact ⟨measureReal_le_one,mul_nonneg ht hu,
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.one) (sep_cost hxy)⟩

theorem bounded_start (H : StartOne B K) : Rate (single B K 1) (8/15) 2 := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ _ ⟨d,_,⟨x,hx,hd,hd1,rfl,rfl⟩,rfl⟩
  refine (h s _ _ ⟨x,d,hx,hd,hd1,rfl,rfl⟩).trans ?_
  rw [pow_one, ← Real.rpow_two]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le s.one (by norm_num)) (by positivity)) le_rfl)
    (by linarith)

theorem single_linear (H : Rate (single B K r) 1 k) : One B K (r*k) := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ _ ⟨x,t,hx,ht,rfl,rfl⟩
  rcases le_total t 1 with ht1|ht1
  · exact h s _ _ ⟨t,s.N^r,⟨x,hx,ht,ht1,rfl,rfl⟩,by rw [Real.rpow_one,pow_mul]⟩
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le hC
      (le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ s.one) ht1) (err_pos _ _).le))

theorem pair_marginal (s : Sample B) (x y t u : ℝ) :
    s.μ.real (s.pair x y t u) ≤ s.μ.real (s.hit x t) ∧
    s.μ.real (s.pair x y t u) ≤ s.μ.real (s.hit y u) :=
  ⟨measureReal_mono Set.inter_subset_left (measure_ne_top _ _),
    measureReal_mono Set.inter_subset_right (measure_ne_top _ _)⟩

theorem double_start (H : One B K (r*k)) : Rate (double B K r) (1/2) k := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s p _ ⟨d,P,hq,rfl⟩
  have hn := s.positive
  have hC0 : 0 ≤ C := by linarith
  rcases hq with ⟨x,hx,hd,hd1,rfl,rfl⟩|⟨x,y,t,u,hx,hy,hxy,ht,_,hu,_,rfl,rfl,rfl⟩
  · have hs : d ≤ d^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    refine (h s _ _ ⟨x,d,hx,hd,rfl,rfl⟩).trans ?_
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) le_rfl) hC0
  · have hw : s.N^(r*k) ≤ (s.N^r * (sep x y)⁻¹)^k := by
      rw [pow_mul, mul_pow]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (sep_cost hxy))
    have hm : s.μ.real (s.pair x y t u) ≤ C*(s.N^(r*k)*min t u + err c s.N) := by
      rcases le_total t u with htu|htu
      · rw [min_eq_left htu]
        exact (pair_marginal s x y t u).1.trans (h s _ _ ⟨x,t,hx,ht,rfl,rfl⟩)
      · rw [min_eq_right htu]
        exact (pair_marginal s x y t u).2.trans (h s _ _ ⟨y,u,hy,hu,rfl,rfl⟩)
    have hs : min t u ≤ (t*u)^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ht hu) ht
    exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hw hs
      (le_min ht hu) (le_trans (by positivity) hw)) le_rfl) hC0)

theorem double_linear (H : Rate (double B K r) 1 k) : ProductBound B K (r*k) k := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ _ ⟨x,y,t,u,hx,hy,hxy,ht,hu,rfl,rfl⟩
  have hn := s.positive
  have hw := one_le_pow₀ (n := k) (sep_cost hxy)
  have hp : 1 ≤ s.N^(r*k) * (sep x y)⁻¹^k :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.one) hw
  have hC0 : 0 ≤ C := by linarith
  have hm : ∀ v z, |z| ≤ K*s.N → 0 ≤ v → v ≤ 1 → v ≤ t*u →
      s.μ.real (s.hit z v) ≤ C*(s.N^(r*k)*(sep x y)⁻¹^k*t*u + err c s.N) := by
    intro v z hz hv hv1 hv'
    refine (h s _ _ ⟨v,s.N^r,Or.inl ⟨z,hz,hv,hv1,rfl,rfl⟩,rfl⟩).trans ?_
    rw [Real.rpow_one, ← pow_mul, mul_assoc (s.N^(r*k)*(sep x y)⁻¹^k)]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul
      (le_mul_of_one_le_right (by positivity) hw) hv' hv (by linarith)) le_rfl) hC0
  rcases le_total t 1 with ht1|ht1 <;> rcases le_total u 1 with hu1|hu1
  · exact h s _ _ ⟨t*u,s.N^r*(sep x y)⁻¹,Or.inr
      ⟨x,y,t,u,hx,hy,hxy,ht,ht1,hu,hu1,rfl,rfl,rfl⟩,by
        rw [Real.rpow_one, mul_pow, pow_mul, mul_assoc ((s.N^r)^k*(sep x y)⁻¹^k)]⟩
  · exact (pair_marginal s x y t u).1.trans
      (hm t x hx ht ht1 (le_mul_of_one_le_right ht hu1))
  · exact (pair_marginal s x y t u).2.trans
      (hm u y hy hu hu1 (le_mul_of_one_le_left hu ht1))
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le hC
      (le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hp ht1) hu1) (err_pos _ _).le))

end TwoPoint
