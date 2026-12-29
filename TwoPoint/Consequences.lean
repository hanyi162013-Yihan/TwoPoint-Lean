import TwoPoint.GapMinimum
import TwoPoint.Intermediate

/-! The interval and separation formulations of §1, the moving endpoint
in Corollary 1.5 and the mesoscopic form of Corollary 1.6. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace TwoPoint.Paper
variable (B : ℝ) {κ Δ A : ℝ}

def hitsInterval {B : ℝ} (s : Sample B) (a r : ℝ) :=
  {ω | (spectrum ℝ (s.matrix ω) ∩ Icc (a-r) (a+r)).Nonempty}

theorem interval_eq {B : ℝ} (s : Sample B) (a r : ℝ) :
    hitsInterval s a r = {ω | d s ω a ≤ √s.N*r} := by
  rw [← atShift_eq_d]
  ext ω
  have hs := sqrt_pos.mpr s.positive
  have hi (x : ℝ) : x ∈ Icc (a-r) (a+r) ↔ √s.N*|x-a| ≤ √s.N*r := by
    rw [mem_Icc,mul_le_mul_iff_right₀ hs,abs_le]
    constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith
  simp only [hitsInterval,mem_ofPred_eq,(s.hermitian ω).spectrum_real_eq_range_eigenvalues,
    Set.Nonempty,mem_inter_iff,mem_range,hi,atShift,eigen]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨_,⟨i,rfl⟩,h⟩

theorem one_interval (hκ : 0 < κ) (hk : κ < 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (a r : ℝ),
    |a| ≤ (2-κ)*√s.N → 0 ≤ r →
    s.μ.real (hitsInterval s a r) ≤ C*√s.N*r + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := proposition11 B hκ hk
  refine ⟨C,hC,c,hc,?_⟩
  intro s a r ha hr
  rw [interval_eq,mul_assoc]
  exact h s _ _ ha (mul_nonneg (sqrt_nonneg _) hr)

theorem separated_pair (hκ : 0 < κ) (hk : κ < 2) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (a b t u : ℝ),
    |a| ≤ (2-κ)*√s.N → |b| ≤ (2-κ)*√s.N → Δ/√s.N ≤ |a-b| → 0 ≤ t → 0 ≤ u →
    s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤ C*t*u + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (results B).2.2.1 κ Δ hκ hk hΔ
  refine ⟨C,hC,c,hc,?_⟩
  intro s a b t u ha hb hn ht hu
  have hd : Δ ≤ |√s.N*a-√s.N*b| := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm]
    exact (div_le_iff₀ (sqrt_pos.mpr s.positive)).mp hn
  have H := h s _ _ ⟨_,_,t,u,center s ha,center s hb,hd,ht,hu,rfl,rfl⟩
  rw [Sample.pair,← atShift_eq,← atShift_eq,atShift_eq_d,atShift_eq_d,mul_add,← mul_assoc] at H
  exact H

theorem stretched_pair (hκ : 0 < κ) (hk : κ < 2) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℝ in atTop, ∀ s : Sample B, s.N = n →
    ∀ σ a b t u : ℝ, 0 < σ → σ ≤ 1 → |a| ≤ (2-κ)*√s.N → |b| ≤ (2-κ)*√s.N →
    Δ*s.N^(σ-1/2 : ℝ) ≤ |a-b| → 0 ≤ t → 0 ≤ u →
    s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤ C*t*u + 2*exp (-c*n^(σ/2)) := by
  obtain ⟨C,hC,c,hc,h⟩ := stretched_exponential ((statements B).separated κ Δ hκ hk hΔ)
  refine ⟨C,hC,c,hc,?_⟩
  filter_upwards [h] with n hn
  intro s he σ a b t u hσ h₁ ha hb hd ht hu
  have H := hn s he σ a b t u hσ h₁ ha hb hd ht hu
  rw [atShift_eq_d,atShift_eq_d,← mul_assoc] at H
  exact H

theorem moving_gap (hκ : 0 < κ) (hk : κ < 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (σ ε : ℝ), 0 < σ → σ ≤ 1 → 0 ≤ ε →
    s.μ.real {ω | gapMin s ω (Icc (κ*s.N^(σ-1/2 : ℝ)) ((2-κ)*√s.N)) ≤
      ↑(ε*s.N^(-3/2 : ℝ))} ≤ C*ε + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := moving_lower_endpoint hκ ((statements B).gaps κ κ hκ hk hκ)
  refine ⟨C,hC,c,hc,?_⟩
  intro s σ ε hσ h₁ hε
  rw [← gapEvent_eq_min,← mul_add]
  exact h s _ _ ⟨σ,hσ,h₁,hε,rfl⟩

theorem moving_relation (hκ : 0 < κ) (hk : κ < 2) (hΔ : 0 < Δ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (σ a D ε : ℝ),
    0 < σ → σ ≤ 1 → |a| ≤ A → 0 ≤ ε →
    s.μ.real {ω | ∃ i j, |eigen s ω i| ≤ (2-κ)*√s.N ∧ |eigen s ω j| ≤ (2-κ)*√s.N ∧
      Δ*s.N^(σ-1/2 : ℝ) ≤ |eigen s ω i-eigen s ω j| ∧
      |eigen s ω i + a*eigen s ω j-D| ≤ ε*s.N^(-3/2 : ℝ)} ≤
      C*ε + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := corollary16 B hκ hk hΔ hA
  refine ⟨C,hC,c,hc,?_⟩
  intro s σ a D ε hσ _ ha hε
  apply le_trans _ (h s a D ε ha hε)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨i,j,hi,hj,hsep,he⟩
  have hh := meso_scale s hσ.le hΔ hsep
  rw [← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm] at hh
  exact ⟨i,j,hi,hj,(div_le_iff₀ (sqrt_pos.mpr s.positive)).mpr hh,he⟩

end TwoPoint.Paper
