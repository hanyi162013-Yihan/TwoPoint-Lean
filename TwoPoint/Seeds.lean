import TwoPoint.Intervals
import TwoPoint.Powers

/-! §6. Balance the two tests under the minor expectation. In SeedTests
the multiplier U absorbs the integrable random spectral factor and the
uniform constants. The additive error is outside the integral. -/
noncomputable section
open MeasureTheory Filter
namespace TwoPoint
variable {B K : ℝ} {r : ℕ}

/-- Integral version of (6.2). -/
def Tested (s : Sample B) (p x A : ℝ) :=
  ∃ F U W : s.Ω → ℝ, Integrable F s.μ ∧ Integrable U s.μ ∧
    (∫ ω, U ω ∂s.μ) ≤ A ∧ p ≤ ∫ ω, F ω ∂s.μ ∧
    ∀ ω, 0 ≤ U ω ∧ 0 < W ω ∧ F ω ≤ U ω * (x * W ω^(7/8:ℝ)) ∧
      F ω ≤ U ω * (W ω)⁻¹

theorem tested_bound {s : Sample B} {p x A : ℝ} (hx : 0 ≤ x) (H : Tested s p x A) :
    p ≤ A*x^(8/15:ℝ) := by
  obtain ⟨F,U,W,hF,hU,hu,hp,h⟩ := H
  refine hp.trans ((integral_mono hF (hU.mul_const (x^(8/15:ℝ))) ?_).trans ?_)
  · intro ω
    obtain ⟨hU0,hw,hq,hl⟩ := h ω
    dsimp only
    simpa using balance_error hx hw hU0 (E := 0) (p := F ω) (by simpa) (by simpa)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hu (by positivity)

def SeedTests (B K : ℝ) (r : ℕ) :=
  ∃ A : ℝ, 1 ≤ A ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℝ in atTop,
    ∀ s : Sample B, s.N = n → ∀ x t : ℝ, |x| ≤ K*n → 0 ≤ t → t ≤ 1 →
      s.μ.real (s.hit x t) ≤ A*err c n ∨
      ∃ m : Sample B, m.n+1 = s.n ∧ m.law = s.law ∧
        Tested m (s.μ.real (s.hit x t) - A*(t + err c n)) ((n^r)^(5/2:ℝ)*t) A

def Seed (B K : ℝ) (r : ℕ) := Bound B fun s p z =>
  ∃ x t, |x| ≤ K*s.N ∧ 0 ≤ t ∧ t ≤ 1 ∧ p = s.μ.real (s.hit x t) ∧
    z = (s.N^r)^(4/3:ℝ)*t^(8/15:ℝ)

theorem seed_of_tests (H : SeedTests B K r) : Seed B K r := by
  obtain ⟨A,hA,c,hc,h⟩ := H
  have ha : 0 < A := by linarith
  refine bound_large (C := 2*A) (by linarith) hc ?_ ?_
  · rintro s _ _ ⟨x,t,_,ht,_,rfl,rfl⟩
    have hn := s.positive
    exact ⟨measureReal_le_one,by positivity⟩
  filter_upwards [h] with n hn
  rintro s rfl _ _ ⟨x,t,hx,ht,ht1,rfl,rfl⟩
  have hs := s.positive
  have he := err_pos c s.N
  have hle : t ≤ (s.N^r)^(4/3:ℝ)*t^(8/15:ℝ) := by
    have h' := min_power ht (by norm_num : (0:ℝ) < 8/15) (by norm_num)
    rw [min_eq_right ht1] at h'
    exact h'.trans (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (one_le_pow₀ s.one) (by norm_num)))
  rcases hn s rfl x t hx ht ht1 with hsmall|⟨m,_,_,hT⟩
  · nlinarith [mul_nonneg ha.le (ht.trans hle)]
  · have h' := tested_bound (by positivity) hT
    rw [one_power (by positivity) ht] at h'
    linarith [mul_le_mul_of_nonneg_left hle ha.le,mul_pos ha he]

theorem seed_bulk (H : SeedTests B K 0) : Rate (single B K 0) (8/15) 2 := by
  obtain ⟨C,hC,c,hc,h⟩ := seed_of_tests H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ _ ⟨t,_,⟨x,hx,ht,ht1,rfl,rfl⟩,rfl⟩
  exact h s _ _ ⟨x,t,hx,ht,ht1,rfl,by simp⟩

theorem seed_bounded (H : SeedTests B K 1) : StartOne B K := by
  obtain ⟨C,hC,c,hc,h⟩ := seed_of_tests H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ _ ⟨x,t,hx,ht,ht1,rfl,rfl⟩
  exact h s _ _ ⟨x,t,hx,ht,ht1,rfl,by simp⟩

/-- In the pole region use the linear test at one location. Elsewhere
use two tests on distinct directions, absorbing the loss g⁻² into U. -/
def EqualTests (B K K' : ℝ) :=
  ∃ A : ℝ, 1 ≤ A ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℝ in atTop,
    ∀ s : Sample B, s.N = n → ∀ x y t : ℝ, |x| ≤ K*n → |y| ≤ K*n →
      x ≠ y → 0 ≤ t → t ≤ 1 → s.μ.real (s.pair x y t t) ≤ A*err c n ∨
      ∃ (m : Sample B) (X Y : ℝ), m.n+1 = s.n ∧ m.law = s.law ∧
        |X| ≤ K'*m.N ∧ |Y| ≤ K'*m.N ∧
        Tested m (s.μ.real (s.pair x y t t) -
          A*(t*(m.μ.real (m.hit X t) + m.μ.real (m.hit Y t)) + err c n))
            (n^5*t^2) (A*(sep x y)⁻¹^2)

theorem distinct_nearest {x y a b : ℝ} (hxy : x ≠ y)
    (ha : |a-x| < sep x y/3) (hb : |b-y| < sep x y/3) : a ≠ b := by
  rintro rfl
  have h := abs_sub_le x a y
  rw [abs_sub_comm x a] at h
  have hs : sep x y ≤ |x-y| := min_le_right _ _
  linarith [sep_pos hxy]

theorem near_power {n m t x y : ℝ} (hm : 1 ≤ m) (hn : m ≤ n)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hxy : x ≠ y) :
    t*(m^(4/3:ℝ)*t^(8/15:ℝ)) ≤ n^(8/3:ℝ)*(sep x y)⁻¹^2*t^(16/15:ℝ) := by
  have hmn : 0 < m := by linarith
  have hN : 0 < n := by linarith
  have hm' : m^(4/3:ℝ) ≤ n^(8/3:ℝ)*(sep x y)⁻¹^2 :=
    ((Real.rpow_le_rpow hmn.le hn (by norm_num : (0:ℝ) ≤ 4/3)).trans
      (Real.rpow_le_rpow_of_exponent_le (hm.trans hn) (by norm_num))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (sep_cost hxy)))
  have ht' : t*t^(8/15:ℝ) ≤ t^(16/15:ℝ) := by
    rcases ht.eq_or_lt with h|h
    · rw [← h,zero_mul]; positivity
    · rw [show t*t^(8/15:ℝ) = t^(1+8/15:ℝ) by rw [Real.rpow_add h,Real.rpow_one]]
      exact Real.rpow_le_rpow_of_exponent_ge h ht1 (by norm_num)
  rw [mul_left_comm]
  exact mul_le_mul hm' ht' (by positivity) ((by positivity : 0 ≤ m^(4/3:ℝ)).trans hm')

theorem equal_of_tests {K' : ℝ} (H : EqualTests B K K') (O : StartOne B K') :
    StartTwo B K := by
  obtain ⟨A,hA,c,hc,h⟩ := H
  obtain ⟨C,hC,d,hd,g⟩ := O
  let b := min c (d/2)
  have hb : 0 < b := by unfold b; positivity
  have hA0 : 0 < A := by linarith
  have hC0 : 0 < C := by linarith
  refine bound_large (C := A*(2*C+1))
    (one_le_mul_of_one_le_of_one_le hA (by linarith)) hb ?_ ?_
  · rintro s _ _ ⟨x,y,t,_,_,_,ht,_,rfl,rfl⟩
    have hn := s.positive
    exact ⟨measureReal_le_one,by positivity⟩
  filter_upwards [h] with n hn
  rintro s rfl _ _ ⟨x,y,t,hx,hy,hxy,ht,ht1,rfl,rfl⟩
  let M := s.N^(8/3:ℝ)*(sep x y)⁻¹^2*t^(16/15:ℝ)
  have hN := s.positive
  have hM : 0 ≤ M := by unfold M; positivity
  have he := err_pos b s.N
  have hce : err c s.N ≤ err b s.N := err_mono (min_le_left _ _) hN.le
  change _ ≤ A*(2*C+1)*(M + err b s.N)
  rcases hn s rfl x y t hx hy hxy ht ht1 with hsmall|⟨m,X,Y,hm,_,hX,hY,hT⟩
  · exact hsmall.trans (mul_le_mul (le_mul_of_one_le_right hA0.le (by linarith))
      (hce.trans (le_add_of_nonneg_left hM)) (err_pos _ _).le (by positivity))
  have hm' : m.N+1 = s.N := by exact_mod_cast hm
  have hde : err d m.N ≤ err b s.N :=
    (show err d m.N ≤ err (d/2) s.N from Real.exp_le_exp.mpr
      (by nlinarith [m.one])).trans (err_mono (min_le_right _ _) hN.le)
  have hnear : ∀ z, |z| ≤ K'*m.N → t*m.μ.real (m.hit z t) ≤ C*(M + err b s.N) := by
    intro z hz
    apply (mul_le_mul_of_nonneg_left (g m _ _ ⟨z,t,hz,ht,ht1,rfl,rfl⟩) ht).trans
    rw [mul_left_comm, mul_add t]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (near_power m.one (by linarith) ht ht1 hxy)
      ((mul_le_of_le_one_left (err_pos _ _).le ht1).trans hde)) hC0.le
  have hfar := tested_bound (by positivity) hT
  rw [two_power hN.le ht] at hfar
  have hfar' : s.μ.real (s.pair x y t t) -
      A*(t*(m.μ.real (m.hit X t) + m.μ.real (m.hit Y t)) + err c s.N) ≤ A*M := by
    unfold M
    convert hfar using 1
    ring
  have hsum := add_le_add (add_le_add (hnear X hX) (hnear Y hY)) hce
  linarith only [hfar',mul_le_mul_of_nonneg_left hsum hA0.le]

end TwoPoint
