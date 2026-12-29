import TwoPoint.ArithmeticProof
import TwoPoint.LeastShift

/-! Direct statements of §1.1. All constants precede the choice of dimension,
entry distribution, deterministic centers and radii. The function d uses
the smallest singular value of the shifted operator. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint.Paper
variable (B : ℝ) {κ K Δ A : ℝ}

theorem proposition11 (hκ : 0 < κ) (hk : κ < 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (a t : ℝ),
    |a| ≤ (2-κ)*√s.N → 0 ≤ t →
    s.μ.real {ω | d s ω a ≤ t} ≤ C*t + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (statements B).oneBulk κ hκ hk
  refine ⟨C,hC,c,hc,?_⟩
  intro s a t ha ht
  rw [← atShift_eq_d]
  simpa only [pow_zero,one_mul,mul_add,err] using h s _ _ ⟨a,t,ha,ht,rfl,rfl⟩

theorem proposition11_bounded (hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (a t : ℝ),
    |a| ≤ K*√s.N → 0 ≤ t →
    s.μ.real {ω | d s ω a ≤ t} ≤ C*s.N^38*t + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (statements B).oneBounded K hK
  refine ⟨C,hC,c,hc,?_⟩
  intro s a t ha ht
  rw [← atShift_eq_d]
  simpa only [mul_add,mul_assoc,err] using h s _ _ ⟨a,t,ha,ht,rfl,rfl⟩

theorem theorem12 (hκ : 0 < κ) (hk : κ < 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (a b t u : ℝ),
    |a| ≤ (2-κ)*√s.N → |b| ≤ (2-κ)*√s.N → a ≠ b → 0 ≤ t → 0 ≤ u →
    s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤
      C*(min 1 (√s.N*|a-b|))⁻¹^36*t*u + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (statements B).twoBulk κ hκ hk
  refine ⟨C,hC,c,hc,?_⟩
  intro s a b t u ha hb hn ht hu
  have H := h s _ _ ⟨a,b,t,u,ha,hb,hn,ht,hu,rfl,rfl⟩
  rw [atShift_eq_d,atShift_eq_d,pow_zero,one_mul,mul_add,← mul_assoc,← mul_assoc] at H
  exact H

theorem corollary13 (hκ : 0 < κ) (hk : κ < 2) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (σ a b t u : ℝ),
    0 < σ → σ ≤ 1 → |a| ≤ (2-κ)*√s.N → |b| ≤ (2-κ)*√s.N →
    Δ*s.N^(σ-1/2 : ℝ) ≤ |a-b| → 0 ≤ t → 0 ≤ u →
    s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤ C*t*u + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (statements B).separated κ Δ hκ hk hΔ
  refine ⟨C,hC,c,hc,?_⟩
  intro s σ a b t u hσ hs ha hb hn ht hu
  have H := h s _ _ ⟨σ,a,b,t,u,hσ,hs,ha,hb,hn,ht,hu,rfl,rfl⟩
  rw [atShift_eq_d,atShift_eq_d,mul_add,← mul_assoc] at H
  exact H

theorem theorem14 (hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (a b t u : ℝ),
    |a| ≤ K*√s.N → |b| ≤ K*√s.N → a ≠ b → 0 ≤ t → 0 ≤ u →
    s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤
      C*(s.N/min 1 (√s.N*|a-b|))^74*t*u + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (statements B).twoBounded K hK
  refine ⟨C,hC,c,hc,?_⟩
  intro s a b t u ha hb hn ht hu
  have H := h s _ _ ⟨a,b,t,u,ha,hb,hn,ht,hu,rfl,rfl⟩
  rw [atShift_eq_d,atShift_eq_d,← mul_pow,← div_eq_mul_inv,mul_add,
    ← mul_assoc,← mul_assoc] at H
  exact H

theorem corollary15 {a : ℝ} (hκ : 0 < κ) (hk : κ < 2) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (ε : ℝ), 0 ≤ ε →
    s.μ.real (gapEvent s (Icc (a/√s.N) ((2-κ)*√s.N)) ε) ≤ C*ε + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (statements B).gaps κ a hκ hk ha
  refine ⟨C,hC,c,hc,?_⟩
  intro s ε hε
  rw [← mul_add]
  exact h s _ _ ⟨hε,rfl⟩

theorem corollary15_full :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (ε : ℝ), 0 ≤ ε →
    s.μ.real (gapEvent s (Ici 0) ε) ≤ C*s.N^(18/5 : ℝ)*ε^(4/285 : ℝ) + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (statements B).full
  refine ⟨C,hC,c,hc,?_⟩
  intro s ε hε
  rw [mul_assoc,← mul_add]
  apply le_trans _ (h s _ _ ⟨ε,hε,rfl,rfl⟩)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨i,j,he,_,_,hd⟩
  exact ⟨i,j,he,trivial,trivial,hd⟩

theorem repeated_eq (s : Sample B) : s.repeated =
    {ω | ∃ i j : s.Index, i ≠ j ∧ singular s ω i = singular s ω j} := by
  ext ω
  obtain ⟨e,he⟩ := s.singular_match ω
  have ht : Function.Injective (fun x : ℝ => √s.N*x) :=
    mul_right_injective₀ (Real.sqrt_pos.mpr s.positive).ne'
  constructor
  · rintro ⟨i,j,hij,h⟩
    refine ⟨e i,e j,e.injective.ne hij,ht ?_⟩
    exact (he i).trans (h.trans (he j).symm)
  · rintro ⟨k,l,hkl,h⟩
    obtain ⟨i,rfl⟩ := e.surjective k
    obtain ⟨j,rfl⟩ := e.surjective l
    refine ⟨i,j,fun hij => hkl (congrArg e hij),?_⟩
    rw [← he,← he]
    exact congrArg (fun x : ℝ => √s.N*x) h

theorem corollary15_simple :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : Sample B,
    s.μ.real {ω | ∃ i j : s.Index, i ≠ j ∧ singular s ω i = singular s ω j} ≤
      C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (statements B).simple
  refine ⟨C,hC,c,hc,?_⟩
  intro s
  rw [← repeated_eq]
  simpa only [zero_add,err] using h s _ _ ⟨rfl,rfl⟩

theorem corollary16 (hκ : 0 < κ) (hk : κ < 2) (hΔ : 0 < Δ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (a D ε : ℝ),
    |a| ≤ A → 0 ≤ ε →
    s.μ.real (relation s (2-κ) Δ a D ε) ≤ C*ε + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (statements B).affine κ Δ A hκ hk hΔ hA
  refine ⟨C,hC,c,hc,?_⟩
  intro s a D ε ha hε
  rw [← mul_add]
  exact h s _ _ ⟨a,D,ha,hε,rfl⟩

end TwoPoint.Paper
