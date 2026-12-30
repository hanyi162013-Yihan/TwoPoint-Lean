import TwoPoint.WeightedEvents
/-! The two ranges meet at the deterministic scale √p/(4L). In addition
to the prescribed weighted estimate, mass holds for all large subsets. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint.Uniform.Many
variable {n r : ℕ} {B δ η K M γ a b t L W : ℝ}
variable {l h c R Q F : ℝ} {I : Finset (Fin n)} {d : Fin n → ℝ} {v : Vec n}
variable {p C : ℝ}

def Protected (p b c : ℝ) (I : Finset (Fin n)) (d : Fin n → ℝ) (v : Vec n) :=
  (∀ J : Finset (Fin n), p/2*n ≤ J.card → c ≤ ‖cut J v‖) ∧
  ∀ R : ℝ, 0 ≤ R → R ≤ exp (b*n) → c*min (R^2) n ≤ latticeCost I d (R • v)

theorem Protected.weaken {b' c' : ℝ} (hb : b' ≤ b) (hc : c' ≤ c)
    (h : Protected p b c I d v) : Protected p b' c' I d v := by
  refine ⟨fun J hJ => hc.trans (h.1 J hJ),fun R hR hr => ?_⟩
  exact (mul_le_mul_of_nonneg_right hc (le_min (sq_nonneg _) (Nat.cast_nonneg _))).trans
    (h.2 R hR (hr.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)))))

def Estimate (S : ℕ → Prop) (B K M δ η p l L : ℝ) :=
  ∃ b c C : ℝ, 0 < b ∧ 0 < c ∧ 1 ≤ C ∧
    ∀ᶠ N : ℝ in atTop, ∀ s : Sample B, s.N = N → ∀ w : Vec s.n, ‖w‖ = 1 →
      ∀ (I : Finset (Fin s.n)) (d : Fin s.n → ℝ), p*s.N ≤ I.card →
        (∀ i ∈ I, l ≤ d i ∧ d i ≤ L) →
        ∃ E : Set s.Ω, s.μ.real E ≤ C*err 10 N ∧ ∀ x ∉ E, ∀ r, S r →
          ∀ v, Trial s x w r K M δ η v → Protected p b c I d v

theorem fixed_estimate (B : ℝ) (hK : 0 < K) (hM : 0 < M) (hδ : 0 < δ)
    (hη : 0 < η) (hp : 0 < p) (hl : 0 < l) (hL : 0 < L) (hr : 0 < r) :
    Estimate (· = r) B K M δ η p l L := by
  obtain ⟨P⟩ := plan B r (half_pos hp) hδ hη hK hM
  obtain ⟨h,hf⟩ := fine_exists r hl hL (half_pos hp) P.ha (localScale_pos hp hL)
  have hh := hf.1
  let t := P.a/factor r
  have ht : 0 < t := div_pos P.ha (factor_pos _)
  let c := min t (min ((l*t)^2) (h^2))
  have hc : 0 < c := by unfold c; positivity
  have hu : c ≤ (l*t)^2 ∧ c ≤ h^2 := le_min_iff.mp (min_le_right _ _)
  have hz : 0 < Plan.cost r M := by unfold Plan.cost; positivity
  refine ⟨P.b,c,1+3*Plan.cost r M,P.hb,hc,by linarith,?_⟩
  filter_upwards [P.ready_eventually,eventually_ge_atTop ((1/h)^2),
    eventually_ge_atTop (-log P.a/P.b)] with N hN h₁ h₂
  rintro s rfl w hw I d hI hd
  have hP := hN s rfl
  have hsize : 1 ≤ h*√s.N := (div_le_iff₀' hh).mp
    (Real.le_sqrt_of_sq_le h₁)
  have ha : err P.b s.N ≤ P.a := by
    rw [err,← Real.le_log_iff_exp_le P.ha]
    linarith [(div_le_iff₀ P.hb).mp h₂]
  refine ⟨P.hit s w P.a (fun _ => {0}) ∪ scales P s w d l L h,?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    apply (add_le_add (P.hit_bound s _ hP hw hr P.a) (scales_bound P s hP hr hw d l L h)).trans
    linarith [mul_le_mul_of_nonneg_left (err_mono (by norm_num : (10:ℝ) ≤ 11) s.positive.le)
      hz.le,err_pos 10 s.N]
  rintro x hx _ rfl v hv
  have hm := P.mass_hit s ha hv (fun he => hx (Or.inl he))
  refine ⟨fun J hJ => (min_le_left _ _).trans (hm J hJ),?_⟩
  intro R hR hr
  rcases le_total R (localScale p L*√s.N) with hq|hq
  · exact (mul_le_mul hu.1 (min_le_left _ _) (le_min (sq_nonneg _) s.positive.le)
      (sq_nonneg _)).trans (local_cost s.pos hl hL hp hI hd hv.2.1 ht hm hR hq)
  exact (mul_le_mul hu.2 (min_le_right _ _) (le_min (sq_nonneg _) s.positive.le)
    (sq_nonneg _)).trans (scales_avoid P s hp hl hL hI hd hf hsize hv
      (fun he => hx (Or.inr he)) hq hr)

end TwoPoint.Uniform.Many
