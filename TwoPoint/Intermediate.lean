import TwoPoint.MainTheorems

/-! Individual entry points for the probabilistic inputs and starting
estimates, with all structural hypotheses discharged. -/
noncomputable section
open Real MeasureTheory
namespace TwoPoint.Paper
variable (B : ℝ) {K κ : ℝ}

theorem lemma21 :
    ∃ b : ℝ, 0 < b ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : Sample B,
    s.μ.real {ω | ¬ Delocalized (s.normalized ω) b} ≤ C*exp (-c*s.N) := by
  obtain ⟨b,hb,C,hC,c,hc,h⟩ := TwoPoint.lemma21 B
  exact ⟨b,hb,C,hC,c,hc,fun s => by simpa only [zero_add,err] using h s _ _ ⟨rfl,rfl⟩⟩

theorem theorem31 (hK : 1 ≤ K) :
    ∃ p : Tolerances, ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (s : Sample B) (w : Vec s.n), ‖w‖ = 1 →
    s.μ.real {ω | ¬ GoodSpans p (s.normalized ω) w K} ≤ C*exp (-c*s.N) := by
  obtain ⟨p,C,hC,c,hc,h⟩ := TwoPoint.theorem31 B K (by linarith)
  refine ⟨p,C,hC,c,hc,?_⟩
  intro s w hw
  simpa only [zero_add,err] using h s _ _ ⟨w,hw,rfl,rfl⟩

theorem lemma32 (hK : 2*threshold B ≤ K) :
    ∃ p : Tolerances, ∃ q C c : ℝ, 0 < q ∧ q ≤ p.μ ∧ q < 1/4 ∧ 1 ≤ C ∧ 0 < c ∧
      ∀ s : Sample B, s.μ.real {ω | ¬ s.goodMinor p K q C c ω} ≤ C*exp (-c*s.N) :=
  TwoPoint.lemma32 hK (arithmetic_input B K hK)

theorem proposition61 (hκ : 0 < κ) (hk : κ < 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (a t : ℝ),
    |a| ≤ (2-κ)*√s.N → 0 ≤ t → t ≤ 1 →
    s.μ.real {ω | d s ω a ≤ t} ≤ C*t^(8/15 : ℝ) + C*exp (-c*s.N) := by
  have win : Window 0 (2-κ) := ⟨by linarith,Or.inl ⟨rfl,by linarith⟩⟩
  obtain ⟨C,hC,c,hc,h⟩ := seed_of_tests ((arithmetic_input B).all_seeds (TwoPoint.lemma41 B) win)
  refine ⟨C,hC,c,hc,?_⟩
  intro s a t ha ht hu
  rw [← atShift_eq_d,atShift_eq,← mul_add]
  exact h s _ _ ⟨_,t,center s ha,ht,hu,rfl,by simp⟩

theorem proposition61_bounded (hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (a t : ℝ),
    |a| ≤ K*√s.N → 0 ≤ t → t ≤ 1 →
    s.μ.real {ω | d s ω a ≤ t} ≤ C*s.N^(4/3 : ℝ)*t^(8/15 : ℝ) + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (arithmetic_input B).start hK
  refine ⟨C,hC,c,hc,?_⟩
  intro s a t ha ht hu
  rw [← atShift_eq_d,atShift_eq,mul_assoc,← mul_add]
  exact h s _ _ ⟨_,t,center s ha,ht,hu,rfl,rfl⟩

theorem proposition62 (hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (a b t : ℝ),
    |a| ≤ K*√s.N → |b| ≤ K*√s.N → a ≠ b → 0 ≤ t → t ≤ 1 →
    s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ t} ≤
      C*s.N^(8/3 : ℝ)*(min 1 (√s.N*|a-b|))⁻¹^2*t^(16/15 : ℝ) + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (arithmetic_input B).equal hK
  refine ⟨C,hC,c,hc,?_⟩
  intro s a b t ha hb hn ht hu
  have hh : √s.N*a ≠ √s.N*b := (mul_right_injective₀ (sqrt_pos.mpr s.positive).ne').ne hn
  have H := h s _ _ ⟨_,_,t,center s ha,center s hb,hh,ht,hu,rfl,rfl⟩
  have hsep : sep (√s.N*a) (√s.N*b) = min 1 (√s.N*|a-b|) := by
    rw [sep,← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  rw [Sample.pair,← atShift_eq,← atShift_eq,atShift_eq_d,atShift_eq_d,
    hsep,mul_add,← mul_assoc,← mul_assoc] at H
  exact H

def eigenGap {B : ℝ} (s : Sample B) (ε : ℝ) : Set s.Ω :=
  {ω | ∃ i j : s.Index, i.val+1 = j.val ∧
    (s.hermitian ω).eigenvalues₀ i - (s.hermitian ω).eigenvalues₀ j ≤ ε*s.N^(-3/2 : ℝ)}

theorem eigenGap_eq {B : ℝ} (s : Sample B) (ε : ℝ) : eigenGap s ε = s.closeEig ε := by
  ext ω
  have hs := sqrt_pos.mpr s.positive
  have he (i j : s.Index) : s.ordered ω i - s.ordered ω j ≤ ε/s.N ↔
      (s.hermitian ω).eigenvalues₀ i - (s.hermitian ω).eigenvalues₀ j ≤ ε*s.N^(-3/2 : ℝ) := by
    rw [Sample.ordered,Sample.ordered,← mul_sub,← scale_radius,mul_le_mul_iff_right₀ hs]
  constructor
  · rintro ⟨k,l,hkl,h⟩
    obtain ⟨e,h₁⟩ := s.ordered_match ω
    obtain ⟨i,rfl⟩ := e.surjective k
    obtain ⟨j,rfl⟩ := e.surjective l
    have hij : e i < e j := Fin.val_fin_lt.mp (by omega)
    refine ⟨i,j,fun heq => hij.ne (congrArg e heq),?_⟩
    rw [← h₁,← h₁,abs_of_nonneg (sub_nonneg.mpr (s.ordered_antitone ω hij.le))]
    exact (he _ _).mpr h
  · intro h
    obtain ⟨k,_,l,hkl,hu⟩ := Set.mem_iUnion₂.mp (adjacent_cover s ε h)
    exact ⟨k,l,hkl,(he _ _).mp hu⟩

theorem lemma81 :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (ε : ℝ), 0 ≤ ε →
    s.μ.real (eigenGap s ε) ≤ C*ε + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := like_of_arithmetic (arithmetic_input B _ le_rfl)
  refine ⟨C,hC,c,hc,?_⟩
  intro s ε hε
  rw [eigenGap_eq,← mul_add]
  exact h s _ _ ⟨hε,rfl⟩

end TwoPoint.Paper
