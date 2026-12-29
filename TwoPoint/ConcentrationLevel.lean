import TwoPoint.LevelTest
import TwoPoint.Cancellation

/-! Select the last occupied dyadic interval. This avoids choosing a
basis or a maximizing scale measurably, and needs no assumption about
attainment of a supremum. -/
noncomputable section
open Real Finset MeasureTheory
namespace TwoPoint
variable {B L t u W K m b : ℝ} {n r : ℕ} {ν : EntryLaw B}
  {D : Finset (Fin n)} {V : Fin n → Vec r}

theorem concentration_mono (hn : 0 < (n:ℝ)) (ht : 0 < t) (hu : t ≤ u) :
    frameConcentration ν D V t ≤ frameConcentration ν D V u := by
  unfold frameConcentration
  rw [rawWeight_eq _ hn,rawWeight_eq _ hn]
  have h (a : ℝ) : Integrable
      (fun P => exp (-(energy (crossColumns D P V)/a^2))) (LazyMatrix ν Dᶜ.card D.card) := by
    apply bounded_integrable
    · have hm : Continuous (fun P => crossColumns D P V) :=
        continuous_pi fun j => crossAction_continuous D (frameColumn V j)
      unfold energy
      fun_prop
    intro P
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold energy; positivity))⟩
  apply integral_mono (h t) (h u)
  intro P
  exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by unfold energy; positivity)
    (by positivity) (pow_le_pow_left₀ ht.le hu 2)))

def SmallThreshold (ν : EntryLaw B) (D : Finset (Fin n)) (L t : ℝ) (V : Fin n → Vec r) :=
  ∀ u, t ≤ u → ThinAt ν D L u V

def upperLevel (ν : EntryLaw B) (D : Finset (Fin n)) (r : ℕ) (L W K m t : ℝ) :=
  {V : Fin n → Vec r | IsFrame V ∧ FrameRegular n K m (splitFrame D V).1 ∧
    (L*t)^(r*n) ≤ frameConcentration ν D V (2*t) ∧ ThinAt ν D L (W*t) V}

theorem scale_index (hb : b ≤ log 2) (hu : err b n*2^r ≤ u) (hu' : u ≤ 1) :
    r ≤ n := by
  have hh := hu.trans hu'
  rw [err,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one] at hh
  have h : (2:ℝ)^r ≤ 2^n := by
    apply hh.trans
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul,exp_le_exp]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h

theorem occupied_level (hn : 0 < n) (hr : 0 < r) (hL : 1 ≤ L) (hb : b ≤ log 2)
    (hu : err b n ≤ u) (hh : ¬ ThinAt ν D L u V) :
    ∃ j ≤ n, err b n*2^j ≤ u ∧ u < 2*(err b n*2^j) ∧ err b n*2^j ≤ 1/L ∧
      (L*(err b n*2^j))^(r*n) ≤ frameConcentration ν D V (2*(err b n*2^j)) := by
  have hp : 0 < L := by linarith
  have h₀ := err_pos b n
  have hn' : 0 < (n:ℝ) := by positivity
  have hg : (L*u)^(r*n) < frameConcentration ν D V u := lt_of_not_ge hh
  have hsmall : L*u ≤ 1 := by
    by_contra! h
    have he := (rawWeight_range ν hn' u (splitFrame D V)).2
    exact (one_lt_pow₀ h (Nat.mul_pos hr hn).ne').not_ge (hg.le.trans he)
  have hu' : u ≤ 1/L := (le_div_iff₀ hp).mpr (by linarith)
  obtain ⟨j,hj,hj'⟩ := dyadic_scale h₀ hu
  have hle : u ≤ 1 := (le_mul_of_one_le_left (h₀.trans_le hu).le hL).trans hsmall
  refine ⟨j,scale_index hb hj hle,hj,hj',hj.trans hu',?_⟩
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hj hp.le) _).trans
    (hg.le.trans (concentration_mono hn' (h₀.trans_le hu) hj'.le))

theorem level_dichotomy (hn : 0 < n) (hr : 0 < r) (hL : 1 ≤ L) (hb : b ≤ log 2)
    (hW : 2 < W) (hV : IsFrame V) (hD : FrameRegular n K m (splitFrame D V).1) :
    SmallThreshold ν D L (err b n) V ∨ ∃ j ≤ n, err b n*2^j ≤ 1/L ∧
      V ∈ upperLevel ν D r L W K m (err b n*2^j) := by
  classical
  by_cases h : SmallThreshold ν D L (err b n) V
  · exact Or.inl h
  right
  unfold SmallThreshold at h
  push Not at h
  obtain ⟨u,hu,hh⟩ := h
  let a := err b n
  let J := (range (n+1)).filter fun j => a*2^j ≤ 1/L ∧
    (L*(a*2^j))^(r*n) ≤ frameConcentration ν D V (2*(a*2^j))
  obtain ⟨i,hi,_,_,hi',hi''⟩ := occupied_level hn hr hL hb hu hh
  have hJ : J.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hi',hi''⟩⟩
  let j := J.max' hJ
  have hj : j ∈ J := max'_mem _ _
  obtain ⟨hj₀,hj₁,hj₂⟩ := mem_filter.mp hj
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hj₀),hj₁,hV,hD,hj₂,?_⟩
  by_contra hn'
  have ha : 0 < a := err_pos _ _
  have he : 2*(a*2^j) < W*(a*2^j) := mul_lt_mul_of_pos_right hW (by positivity)
  have hu' : a ≤ W*(a*2^j) :=
    (le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans he.le)
  obtain ⟨k,hk,_,hk',hk₁,hk₂⟩ := occupied_level hn hr hL hb hu' hn'
  have hkJ : k ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega),hk₁,hk₂⟩
  have hkj : k ≤ j := le_max' J k hkJ
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hkj) ha.le
  change W*(a*2^j) < 2*(a*2^k) at hk'
  linarith
end TwoPoint
