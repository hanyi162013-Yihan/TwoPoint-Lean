import TwoPoint.Model

/-! §5.3. Deterministic part of Lemma 5.1, both shift regimes.
In the bulk the larger frequency selects the pole, and the other pole
determines the side. In the bounded range use two separated sets. -/
noncomputable section
open Finset
namespace TwoPoint

def coeff (a b p q x : ℝ) := p/(x-a) + q/(x-b)
def num (a b p q x : ℝ) := p*(x-b) + q*(x-a)

theorem coeff_formula {x a b : ℝ} (hx : x ≠ a) (hy : x ≠ b) (p q : ℝ) :
    coeff a b p q x = num a b p q x / ((x-a)*(x-b)) := by
  unfold coeff num
  have h₁ := sub_ne_zero.mpr hx
  have h₂ := sub_ne_zero.mpr hy
  field_simp

theorem outward {a b p q x t : ℝ} (hp : |q| ≤ |p|) (ht : 0 < t)
    (hx : |x-a| = t) (hy : |x-b| = t+|a-b|) :
    |p| * |a-b| / (t*(t+|a-b|)) ≤ |coeff a b p q x| := by
  have hd : 0 < t+|a-b| := by positivity
  have hr := abs_sub_abs_le_abs_sub (p/(x-a)) (-(q/(x-b)))
  rw [abs_neg,sub_neg_eq_add,abs_div,abs_div,hx,hy] at hr
  apply le_trans _ hr
  calc
    _ = |p|/t - |p|/(t+|a-b|) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right hp hd.le) _

/-- A single sufficient scale condition, including shells past the separation. -/
theorem shell {a b p q x t s : ℝ} (hp : |q| ≤ |p|) (hs : 1 ≤ s)
    (ht : 0 < t) (hts : t ≤ s) (hx : |x-a| = t) (hy : |x-b| = t+|a-b|) :
    |p| * sep a b / (2*s^2) ≤ |coeff a b p q x| := by
  have hs0 : 0 < s := by linarith
  have ha := abs_nonneg (a-b)
  have h₁ : sep a b ≤ 1 := min_le_left _ _
  have h₂ : sep a b ≤ |a-b| := min_le_right _ _
  apply le_trans _ (outward hp ht hx hy)
  calc
    _ ≤ |p| * |a-b| / (s*(s+|a-b|)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have aux : sep a b*(s+|a-b|) ≤ 2*s*|a-b| := by
        nlinarith [mul_le_mul_of_nonneg_right h₂ hs0.le,
          mul_le_mul_of_nonneg_right h₁ ha]
      convert mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ |p| * s) using 1 <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul hts (add_le_add hts le_rfl) (by positivity) hs0.le)

theorem ray {a b x : ℝ} (h : (x ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ x)) :
    |x-b| = |x-a|+|a-b| := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [abs_of_nonpos (by linarith : x-b ≤ 0), abs_of_nonpos (by linarith : x-a ≤ 0),
      abs_of_nonpos (by linarith : a-b ≤ 0)]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ x-b), abs_of_nonneg (by linarith : 0 ≤ x-a),
      abs_of_nonneg (by linarith : 0 ≤ a-b)]
    ring

theorem dyadic_scale {L U : ℝ} (hl : 0 < L) (h : L ≤ U) :
    ∃ j : ℕ, L*2^j ≤ U ∧ U < 2*(L*2^j) := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hl).mpr h)
    (by norm_num : (1:ℝ) < 2)
  rw [pow_succ, div_lt_iff₀ hl] at hj'
  rw [le_div_iff₀ hl] at hj
  exact ⟨j,by linarith,by linarith⟩

theorem bulk_directions {ι : Type*} [Fintype ι] (x : ι → ℝ)
    {a b p q L M c : ℝ} (hp : |q| ≤ |p|) (hl : 1 ≤ L) (hm : L ≤ M)
    (hc : 0 ≤ c) (hT : L^2 ≤ sep a b * |p|)
    (counts : ∀ j : ℕ, L*2^j ≤ M → ∃ I : Finset ι,
      c*(L*2^j) ≤ I.card ∧ ∀ i ∈ I,
        0 < |x i-a| ∧ |x i-a| ≤ L*2^j ∧
        ((x i ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ x i))) :
    ∃ I : Finset ι, c/2 * min M (Real.sqrt (sep a b * |p|)) ≤ I.card ∧
      ∀ i ∈ I, 1/2 ≤ |coeff a b p q (x i)| := by
  have hl' : 0 < L := by linarith
  obtain ⟨j,hj,hj'⟩ := dyadic_scale hl' (le_min hm (Real.le_sqrt_of_sq_le hT))
  obtain ⟨I,hI,hx⟩ := counts j (le_min_iff.mp hj).1
  have hs : 1 ≤ L*2^j := one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ (by norm_num))
  have ht : (L*2^j)^2 ≤ sep a b * |p| := by
    have hs' := (le_min_iff.mp hj).2
    have hz := (sq_nonneg _).trans hT
    nlinarith [Real.sq_sqrt hz]
  refine ⟨I,by nlinarith [mul_le_mul_of_nonneg_left hj'.le hc],?_⟩
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := hx i hi
  refine le_trans ?_ (shell hp hs h₁ h₂ rfl (ray h₃))
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem interpolate (a b p q x y : ℝ) :
    (y-x)*(p*(a-b)) = (y-a)*num a b p q x + (a-x)*num a b p q y := by
  unfold num
  ring

theorem interval_choice {a b p q D L : ℝ} (hp : 0 < |p|) (hab : a ≠ b)
    (hD : 0 < D) (_hL : 0 < L) (I J : Set ℝ)
    (hI : ∀ x ∈ I, |a-x| ≤ D) (hJ : ∀ y ∈ J, |y-a| ≤ D)
    (hgap : ∀ x ∈ I, ∀ y ∈ J, L ≤ |y-x|) :
    (∀ x ∈ I, L*(|p| * |a-b|)/(2*D) ≤ |num a b p q x|) ∨
    (∀ y ∈ J, L*(|p| * |a-b|)/(2*D) ≤ |num a b p q y|) := by
  by_contra! h
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := h
  have hz := abs_pos.mpr (sub_ne_zero.mpr hab)
  have he := mul_le_mul_of_nonneg_right (hgap x hx y hy) (mul_nonneg hp.le hz.le)
  rw [← abs_mul, ← abs_mul, interpolate a b p q x y] at he
  have he' := he.trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_mul] at he'
  have h₁ := mul_le_mul_of_nonneg_right (hI x hx) (abs_nonneg (num a b p q y))
  have h₂ := mul_le_mul_of_nonneg_right (hJ y hy) (abs_nonneg (num a b p q x))
  rw [lt_div_iff₀ (by positivity)] at hx' hy'
  linarith

theorem bounded_coeff {a b p q x D H : ℝ} (hx : x ≠ a) (hy : x ≠ b)
    (h₁ : |x-a| ≤ D) (h₂ : |x-b| ≤ D) (hh : 0 ≤ H) (h : H ≤ |num a b p q x|) :
    H/D^2 ≤ |coeff a b p q x| := by
  have ha := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hb := abs_pos.mpr (sub_ne_zero.mpr hy)
  rw [coeff_formula hx hy, abs_div, abs_mul, sq]
  exact div_le_div₀ (hh.trans h) h (by positivity) (mul_le_mul h₁ h₂ hb.le (ha.le.trans h₁))

end TwoPoint
