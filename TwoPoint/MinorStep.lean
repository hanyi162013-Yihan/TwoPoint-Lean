import TwoPoint.PriceAverage

/-! Uniform choices for a full dimension and its minor. A bounded
one-point seed is enough for the very small radii in either regime. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint
variable {B L M H A b c : ℝ} {j : ℕ}

theorem tiny_intervals (h : StartOne B M) (hc : 0 < c) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ b : ℝ, 0 < b ∧ b ≤ c/2 ∧
    ∀ᶠ n : ℝ in atTop, ∀ s : Sample B, s.N = n → ∀ x, |x| ≤ M*s.N →
      s.μ.real (s.hit x (err (min 1 (c/2)) s.N)) ≤ H*err (2*b) s.N := by
  obtain ⟨C,hC,d,hd,h⟩ := h
  let a := min 1 (c/2)
  have ha : 0 < a := by unfold a; positivity
  let b := min (d/2) (a/8)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ a/8 := min_le_right _ _
  have hb'' : 2*b ≤ d := by linarith [show b ≤ d/2 from min_le_left _ _]
  refine ⟨2*C,by linarith,b,hb,by linarith [show a ≤ c/2 from min_le_right _ _],?_⟩
  filter_upwards [absorb (4/3) (by linarith : 2*b < a*(8/15))] with n hn
  rintro s rfl x hx
  have he := err_pos a s.N
  apply (h s _ _ ⟨x,err a s.N,hx,he.le,err_le_one ha.le s.positive.le,rfl,rfl⟩).trans
  rw [err_power]
  have h' := add_le_add hn (err_mono hb'' s.positive.le)
  linarith [mul_le_mul_of_nonneg_left h' (zero_le_one.trans hC)]

structure MinorStep (R : Prices B M j) (s : Sample B) (L H A b : ℝ) where
  m : Sample B
  hn : m.n+1 = s.n
  hlaw : m.law = s.law
  hm : m.N+1 = s.N
  hb : b ≤ R.c/2
  hH : 1 ≤ H
  hA : 8*(R.C+H) ≤ A
  hZ : exp (7/4)*64*R.C ≤ A
  widen : ∀ l : ℝ, |√s.N*l| ≤ L*s.N → |√m.N*l| ≤ M*m.N
  tiny : ∀ l t : ℝ, |√s.N*l| ≤ L*s.N → t ≤ err R.c m.N →
    s.μ.real (s.hit (√s.N*l) t) ≤ A*err b s.N
  clip : ∀ x, |x| ≤ M*m.N → ClippedAt m (m.clipped x) s.N H b
  one : ∀ l t, |√m.N*l| ≤ M*m.N → err R.c m.N ≤ t → t ≤ 1 →
    m.Priced (m.columnCheck s.N R.b l t) (m.clipped (√m.N*l)) (fun _ => 1) t (m.N^j) R.C R.c
  two : ∀ l r t u, |√m.N*l| ≤ M*m.N → |√m.N*r| ≤ M*m.N → √m.N*l ≠ √m.N*r →
    err R.c m.N ≤ t → t ≤ 1 → err R.c m.N ≤ u → u ≤ 1 →
    m.Priced (m.commonCheck s.N R.b l r t u) (m.clipped (√m.N*l)) (m.clipped (√m.N*r))
      (t*u) (m.N^j*(sep (√m.N*l) (√m.N*r))⁻¹) R.C R.c

theorem Prices.steps (R : Prices B M j) (hL : 0 < L) (hl : L < M) (h : StartOne B M) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ b : ℝ, 0 < b ∧ ∃ H : ℝ,
      ∀ᶠ n : ℝ in atTop, ∀ s : Sample B, s.N = n → Nonempty (MinorStep R s L H A b) := by
  obtain ⟨H,hH,b,hb,hb',hv⟩ := tiny_intervals h R.hc
  let A := max (8*(R.C+H)) (exp (7/4)*64*R.C)
  have hA : 8*(R.C+H) ≤ A := le_max_left _ _
  have hC := R.hC
  have hH' := zero_lt_one.trans_le hH
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hv.and R.columns)
  refine ⟨A,by linarith,b,hb,H,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (L/(M-L)+1),
    eventually_ge_atTop (k+1)] with n hn hw hn'
  rintro s rfl
  obtain ⟨m,hnm,hlaw,hm⟩ := s.smaller hn
  obtain ⟨ht,hcol⟩ := hk m.N (by linarith)
  obtain ⟨h₁,h₂⟩ := hcol m rfl s.N s.positive
  refine ⟨⟨m,hnm,hlaw,hm,hb',hH,hA,le_max_right _ _,?_,?_,?_,h₁,h₂⟩⟩
  · intro l hx
    exact shrink_window hL m.one hm (by linarith : L/(M-L) ≤ m.N) hl hx
  · intro l t hx ht'
    have hh := (hk s.N (by linarith)).1 s rfl (√s.N*l)
      (hx.trans (mul_le_mul_of_nonneg_right hl.le s.positive.le))
    have hu := (lower_dimension_err R.hc hm m.one).trans
      (err_mono (min_le_right 1 _) s.positive.le)
    exact ((measureReal_mono (s.hit_mono (ht'.trans hu)) (measure_ne_top _ _)).trans hh).trans
      (mul_le_mul (by linarith) (err_mono (by linarith) s.positive.le) (err_pos _ _).le
        (by linarith))
  · intro x hx
    have hlt : err 1 s.N < 1 := exp_lt_one_iff.mpr (by linarith [s.positive])
    have hu : err 1 s.N ≤ err (min 1 (R.c/2)) m.N :=
      (show err 1 s.N ≤ err 1 m.N from exp_le_exp.mpr (by linarith)).trans
        (err_mono (min_le_left _ _) m.positive.le)
    refine ⟨m.clipped_measurable _,fun _ => min_le_left _ _,?_⟩
    have he := lower_dimension_err (show 0 < 2*b by positivity) hm m.one
    rw [show 2*b/2 = b by ring] at he
    apply le_trans _ ((ht m rfl x hx).trans (mul_le_mul_of_nonneg_left he hH'.le))
    exact measureReal_mono (fun ω hω => m.hit_mono hu
      (m.distance_tracks x ω _ (err_pos _ _) hlt hω)) (measure_ne_top _ _)
end TwoPoint
