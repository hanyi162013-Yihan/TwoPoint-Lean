import TwoPoint.RegularLine
/-! Lemma 2.3 in both dimensions. The exceptional set, the
exponential error and the prefactor are uniform in the choice of
sufficiently small exponent, the centers and the width. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}
variable {d l K t r M : ℝ}
open scoped ENNReal

def SchurEstimates (m : Sample B) (W : m.Ω) (N K l d β C c : ℝ) :=
  ∀ α : ℝ, 0 < α → α ≤ β → ∀ t : ℝ, err (4*α) N ≤ t →
  ∀ x : ℝ, |x| ≤ K*N → away m W N x (err α N) →
    (∀ u : ℝ, (m.law.cols m.n).real (lineRegion m W N x l d t u) ≤
      C*(oneStar m N x W^10*t+err c N)) ∧
    (∀ y : ℝ, |y| ≤ K*N → away m W N y (err α N) → ∀ u v : ℝ,
      (m.law.cols m.n).real (pairRegion m W N x y l d t u v) ≤
        C*(kStar m N x y W^20*t^2+err c N))

theorem schur_estimates {β A : ℝ} (hc : 0 < c) (h : Fresnel.Ready B b c a δ C)
    (hj : Fresnel.Family m W K 44 b c a) (hN : m.N+1 = N)
    (hn : Ample β N) (ha : 0 < β) (hb : 4*β ≤ b) (hd : 1000000*β ≤ δ)
    (hM : 1 ≤ M) (hm : gramFactor 0*tailCost B C ≤ M) (hs : soloCost C δ ≤ M)
    (hp : shellCost 0 C δ ≤ M) (hl : 0 < l) (hA : pairCost l d M ≤ A) :
    SchurEstimates m W N K l d β A (8*β) := by
  intro α _ hα t ht x hx h₁
  have hN' : 0 ≤ N := by linarith [hn.1]
  have ht' := (err_mono (show 4*α ≤ 4*β by linarith) hN').trans ht
  have he := err_mono hα hN'
  have h₁' : away m W N x (err β N) := fun i => he.trans (h₁ i)
  have ht'' := (err_pos _ _).trans_le ht
  have hi := err_pos (8*β) N
  constructor
  · intro u
    exact (regular_line hc h hj hN hx hn ha hb hd hM hm hs h₁' hl ht' u).trans
      (mul_le_mul_of_nonneg_right hA (by positivity))
  intro y hy h₂ u v
  exact (regular_pair hc h hj hN hx hy hn ha hb hd hM hm hp h₁' (fun i => he.trans (h₂ i))
    hl ht' u v).trans (mul_le_mul_of_nonneg_right hA (by positivity))

theorem lemma23 (B K l d : ℝ) (hk : 1 ≤ K) (hl : 0 < l) :
    ∃ β C c : ℝ, 0 < β ∧ 1 ≤ C ∧ 0 < c ∧
    ∀ᶠ N : ℝ in atTop, ∀ m : Sample B, m.N+1 = N → ∃ E : Set m.Ω,
      m.μ.real E ≤ C*err c N ∧ ∀ W ∉ E, SchurEstimates m W N K l d β C c := by
  obtain ⟨b,c,C,a,hb,hc,hC,ha,h⟩ := Fresnel.family B 44 hk
  obtain ⟨δ,D,hD⟩ := Fresnel.ready B hb hc ha
  have hd := hD.1
  let β := min (b/4) (min (δ/1000000) (a/16))
  have hp : 0 < β := by unfold β; positivity
  have h₁ : 4*β ≤ b := by linarith [show β ≤ b/4 from min_le_left _ _]
  have h₂ : 1000000*β ≤ δ := by
    linarith [show β ≤ δ/1000000 from (min_le_right _ _).trans (min_le_left _ _)]
  have h₃ : 16*β ≤ a := by
    linarith [show β ≤ a/16 from (min_le_right _ _).trans (min_le_right _ _)]
  let M := max 1 (max (gramFactor 0*tailCost B D) (max (soloCost D δ) (shellCost 0 D δ)))
  have hm : gramFactor 0*tailCost B D ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hs : max (soloCost D δ) (shellCost 0 D δ) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  refine ⟨β,max C (pairCost l d M),8*β,hp,hC.trans (le_max_left _ _),by positivity,?_⟩
  filter_upwards [ample_eventually hp,eventually_ge_atTop (T+1)] with N hn ht
  intro m hN
  obtain ⟨E,hE,hj⟩ := hT m.N (by linarith) m rfl
  refine ⟨E,hE.trans (mul_le_mul (le_max_left _ _) ?_ (err_pos _ _).le
    (zero_le_one.trans (hC.trans (le_max_left _ _)))),?_⟩
  · rw [err,err,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right h₃ m.positive.le,
      mul_le_mul_of_nonneg_left (show 2 ≤ N by linarith [hn.1]) hp.le,congrArg (β*·) hN]
  exact fun W hW => schur_estimates hc hD (hj W hW) hN hn hp h₁ h₂ (le_max_left _ _) hm
    ((le_max_left _ _).trans hs) ((le_max_right _ _).trans hs) hl (le_max_right _ _)
end TwoPoint.Uniform
