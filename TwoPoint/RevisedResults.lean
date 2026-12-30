import TwoPoint.UniformAffine
import TwoPoint.BulkFactorial
import TwoPoint.Sharpness

/-! §1 of the December 30 revision. The uniform upper bounds in this
module are implications with an explicit `DisjointWindows B` hypothesis.
The lower examples in Sharpness and simplicity do not use that hypothesis. -/
noncomputable section
open MeasureTheory Real Metric Set
namespace TwoPoint.Uniform
open Paper
variable {B : ℝ}

theorem volume_bound_iff {X : Type*} [MetricSpace X] [MeasureSpace X]
    (α : Set X → ℝ) {C e : ℝ} (r : ℝ) (hc : 0 < C) (he : 0 ≤ e) :
    VolumeBound α C r e ↔ ∀ U : Set X, MeasurableSet U →
    ENNReal.ofReal (α U) ≤ ENNReal.ofReal C * volume (cthickening r U) +
      ENNReal.ofReal (C*e) := by
  constructor
  · intro h U hU
    by_cases ht : volume (cthickening r U) = ⊤
    · rw [ht,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc),top_add]
      exact le_top
    have g := h U hU _ ENNReal.toReal_nonneg (ENNReal.ofReal_toReal ht).ge
    rw [mul_add] at g
    apply (ENNReal.ofReal_le_ofReal g).trans
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_toReal ht]
  intro h U hU V hV hv
  have g := (h U hU).trans (add_le_add (mul_le_mul_right hv (ENNReal.ofReal C)) le_rfl)
  rw [← ENNReal.ofReal_mul hc.le,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← mul_add] at g
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp g

theorem theorem14_of_windows (H : DisjointWindows B) :
    ∃ C a c : ℝ, 1 ≤ C ∧ 0 < a ∧ 0 < c ∧ ∀ s : Sample B,
    (∀ U : Set ℝ, MeasurableSet U →
      ENNReal.ofReal (α₁ s U) ≤ ENNReal.ofReal C * volume (cthickening (err a s.N) U) +
        ENNReal.ofReal (C*err c s.N)) ∧
    (∀ U : Set (ℝ × ℝ), MeasurableSet U →
      ENNReal.ofReal (α₂ s U) ≤ ENNReal.ofReal C * volume (cthickening (err a s.N) U) +
        ENNReal.ofReal (C*err c s.N)) := by
  obtain ⟨F⟩ := factorial_of_windows H
  have hc : 0 < F.C := by linarith [F.one]
  exact ⟨F.C,F.a,F.c,F.one,F.radius,F.rate,fun s =>
    ⟨(volume_bound_iff _ _ hc (err_pos _ _).le).mp (F.first s),
     (volume_bound_iff _ _ hc (err_pos _ _).le).mp (F.second s)⟩⟩

theorem proposition11_of_windows (H : DisjointWindows B) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (a t : ℝ), 0 ≤ t →
    s.μ.real {ω | d s ω a ≤ t} ≤ (∫ ω, (pointCount (s.eig ω) (√s.N*a) t : ℝ) ∂s.μ) ∧
    (∫ ω, (pointCount (s.eig ω) (√s.N*a) t : ℝ) ∂s.μ) ≤ C*t+C*exp (-c*s.N) := by
  obtain ⟨F⟩ := factorial_of_windows H
  refine ⟨3*F.C,F.q,by linarith [F.one],F.q_pos,?_⟩
  intro s a t ht
  rw [← atShift_eq_d,atShift_eq,← occurs_one,← expected_count,← mul_add]
  exact ⟨occurs_le_mass _ _ _,F.first_interval s _ _ ht⟩

theorem pair_eq (s : Sample B) (a b t u : ℝ) :
    {ω | d s ω a ≤ t ∧ d s ω b ≤ u} = s.pair (√s.N*a) (√s.N*b) t u := by
  rw [Sample.pair,← atShift_eq,← atShift_eq,atShift_eq_d,atShift_eq_d]
  rfl

theorem theorem12_of_windows (H : DisjointWindows B) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (a b t u : ℝ), 0 ≤ t → 0 ≤ u →
    (s.μ.real (distinctHit s (√s.N*a) (√s.N*b) t u) ≤ C*t*u+C*exp (-c*s.N)) ∧
    (s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤
      C*(t*u+√s.N*volume.real (interval s a t ∩ interval s b u))+C*exp (-c*s.N)) ∧
    (a ≠ b → s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤
      C*(min 1 (√s.N*|a-b|))⁻¹*t*u+C*exp (-c*s.N)) := by
  obtain ⟨F⟩ := factorial_of_windows H
  have hc : 0 < F.C := by linarith [F.one]
  refine ⟨80*F.C,F.q,by linarith [F.one],F.q_pos,?_⟩
  intro s a b t u ht hu
  have he := err_pos F.q s.N
  rw [pair_eq,← overlap_eq]
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc (80*F.C),← mul_add]
    exact (F.distinct s _ _ _ _ ht hu).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by change 0 ≤ t*u+err F.q s.N; positivity))
  · rw [← mul_add]
    apply (F.pair s _ _ _ _ ht hu).trans
    exact mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg (add_nonneg (mul_nonneg ht hu) (le_max_left _ _)) he.le)
  intro hab
  have hg : 0 < min 1 (√s.N*|a-b|) :=
    lt_min zero_lt_one (mul_pos (sqrt_pos.mpr s.positive) (abs_pos.mpr (sub_ne_zero.mpr hab)))
  have hd : min 1 (√s.N*|a-b|) ≤ |√s.N*a-√s.N*b| := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact min_le_right _ _
  simpa only [mul_add,← mul_assoc,err] using F.inverse s ht hu hg (min_le_left _ _) hd

theorem corollary13_of_windows (H : DisjointWindows B) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (Δ σ a b t u : ℝ),
    0 < Δ → 0 ≤ σ → σ ≤ 1 → Δ*s.N^(σ-1/2:ℝ) ≤ |a-b| → 0 ≤ t → 0 ≤ u →
    s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤
      C*max 1 Δ⁻¹*t*u+C*exp (-c*s.N) := by
  obtain ⟨F⟩ := factorial_of_windows H
  refine ⟨80*F.C,F.q,by linarith [F.one],F.q_pos,?_⟩
  intro s Δ σ a b t u hΔ hσ _ hd ht hu
  have he : (min 1 Δ)⁻¹ = max 1 Δ⁻¹ := by
    rcases le_total 1 Δ with hh|hh
    · rw [min_eq_left hh,inv_one,max_eq_left ((inv_le_one₀ hΔ).mpr hh)]
    rw [min_eq_right hh,max_eq_right ((one_le_inv₀ hΔ).mpr hh)]
  rw [pair_eq,← he]
  simpa only [mul_add,← mul_assoc,err] using F.inverse s ht hu (lt_min zero_lt_one hΔ)
    (min_le_left _ _) ((min_le_right _ _).trans (meso_scale s hσ hΔ hd))

theorem corollary16_of_windows (H : DisjointWindows B) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (s : Sample B) (b D ε : ℝ), |b| ≤ A → 0 ≤ ε →
    s.μ.real {ω | ∃ i j, i ≠ j ∧ |eigen s ω i+b*eigen s ω j-D| ≤ ε*s.N^(-3/2:ℝ)} ≤
      C*ε+C*exp (-c*s.N) := by
  obtain ⟨c,hc,h⟩ := affine_of_factorial (factorial_of_windows H)
  refine ⟨c,hc,?_⟩
  intro A hA
  obtain ⟨C,hC,g⟩ := h A hA
  refine ⟨C,hC,?_⟩
  intro s b D ε hb hε
  rw [affine_original,← mul_add]
  exact g _ _ _ _ hb hε

theorem corollary15_of_windows (H : DisjointWindows B) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (ε : ℝ), 0 ≤ ε →
      s.μ.real {ω | gapMin s ω univ ≤ ↑(ε*s.N^(-3/2:ℝ))} ≤
        C*ε+C*exp (-c*s.N) :=
  gap_of_affine (affine_of_factorial (factorial_of_windows H))
end TwoPoint.Uniform
