import TwoPoint.CountLevels

/-! Detect a failure of (9.2) at a finite dyadic scale using spread. -/
noncomputable section
open Real MeasureTheory Finset Submodule
namespace TwoPoint.CountingPlan
variable {B δ η K M : ℝ} (P : CountingPlan B δ η K M) {n : ℕ}

def GridFailure (v : Vec n) :=
  ∃ I : Finset (Fin n), (n:ℝ) ≤ 2*I.card ∧ ∃ j : Fin (n+1),
    let R := spreadScale δ η*√(n:ℝ)*2^j.val
    R ≤ exp (P.b*n) ∧ CloseToGrid I P.a R v

theorem detect_scale {v : Vec n} (hn : 1 ≤ P.a*√(n:ℝ))
    {I : Finset (Fin n)} (hI : (n:ℝ) ≤ 2*I.card) (hp : 0 < partNorm I v)
    {u : ℝ} (hu : spreadScale δ η*√(n:ℝ) ≤ u) (hu' : u ≤ exp (P.b*n))
    (hg : √(∑ i ∈ I, tor (u*v i/partNorm I v)^2) ≤ P.a*√(n:ℝ)) :
    P.GridFailure v := by
  let T := spreadScale δ η*√(n:ℝ)
  have hT : 1 ≤ T := by
    unfold T
    linarith [mul_le_mul_of_nonneg_right P.precision (sqrt_nonneg (n:ℝ))]
  obtain ⟨j,hj,hj'⟩ := dyadic_scale (zero_lt_one.trans_le hT) hu
  have h₂ : (2:ℝ)^j ≤ exp (P.b*n) :=
    (le_mul_of_one_le_left (by positivity) hT).trans (hj.trans hu')
  have hk : j ≤ n := by
    apply scale_index P.hb₂ _ (le_refl 1)
    rw [err,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
    exact h₂
  exact ⟨I,hI,⟨j,by omega⟩,hj.trans hu',hp,u,hj,hj'.le,hg⟩

theorem failed_span {s : Sample B} (h : P.Ready s) {L : Submodule ℝ (Vec s.n)}
    (hs : ∀ v ∈ L, ‖v‖ = 1 → ∀ S : Finset (Fin s.n), (S.card:ℝ) ≤ δ*s.N → η ≤ ‖cut Sᶜ v‖)
    (hh : ¬ Regular P.tolerances L) :
    ∃ v ∈ L, ‖v‖ = 1 ∧ P.GridFailure v := by
  by_contra! hnone
  apply hh
  intro v hv hu I hi
  have hn := s.positive
  change (Iᶜ.card:ℝ) ≤ 2*min (δ/8) (1/16)*s.N at hi
  have hd : (Iᶜ.card:ℝ) ≤ δ*s.N/2 := by
    linarith [mul_le_mul_of_nonneg_right (min_le_left (δ/8) (1/16)) hn.le,
      mul_pos P.hd hn]
  have hc : s.N ≤ 2*I.card := by
    have he : (I.card:ℝ)+Iᶜ.card = s.N := card_split I
    linarith [mul_le_mul_of_nonneg_right (min_le_right (δ/8) (1/16)) hn.le]
  obtain ⟨hp,hl⟩ := small_restriction s.pos P.hd P.he hu (hs v hv hu) I hd
  refine ⟨hp,?_⟩
  intro u hu₀ hu'
  rcases le_total u (spreadScale δ η*√s.N) with h₁|h₁
  · apply le_trans (min_le_left _ _)
    apply le_trans _ (hl u hu₀ h₁)
    change η/4*u ≤ η*u
    linarith [mul_pos P.he hu₀]
  · apply le_trans (min_le_right _ _)
    exact le_of_not_gt fun hbad => hnone v hv hu
      (P.detect_scale h.2.2.1 hc (P.he.trans_le hp) h₁ hu' hbad.le)

end TwoPoint.CountingPlan
