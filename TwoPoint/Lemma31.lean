import TwoPoint.BoxMonomial
/-! Lemma 3.1. The same minor event serves all centers, widths, real
orders and test vectors. Constants in the moment estimate can depend
on the order. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {p : ℕ} {z : ℂ} {m : Sample B} {W : m.Ω}
  {F : Col m.n → ℂ} {A S : Finset (Fin m.n)} {i : Fin m.n}
variable {T : Operator m.n} {g d r C L : ℝ}
variable {q : ℕ}

def weightAt {n : ℕ} (v : Vec n) (s : ℝ) (X : Col n) := 1+|pick v X|^s

theorem ordinary_majorant {s : ℝ} (hs : 1 ≤ s) {k : ℕ} (hk : s ≤ ↑(2*k:ℕ))
    {n : ℕ} (v : Vec n) (X : Col n) :
    weightAt v s X ≤ 2*power v 0 X+power v (2*k) X := by
  rw [weightAt,power,power,pow_zero,mul_one]
  rcases le_total |pick v X| 1 with hx|hx
  · have h := Real.rpow_le_one (abs_nonneg _) hx (zero_le_one.trans hs)
    rw [pow_mul]
    linarith [pow_nonneg (sq_nonneg (pick v X)) k]
  have h := Real.rpow_le_rpow_of_exponent_le hx hk
  rw [Real.rpow_natCast,pow_mul,sq_abs] at h
  rw [pow_mul]
  linarith

def Tests (m : Sample B) (W : m.Ω) (q : ℕ) (s C d : ℝ) :=
  ∀ A : Finset (Fin m.n), A.card ≤ q → ∀ y t, (∀ i ∈ A, 0 ≤ t i) →
    (m.law.cols m.n).real (projBox m W A y t) ≤ C*(widths A t+err d m.N) ∧
      ∀ v : Vec m.n, ‖v‖ ≤ 1 → Integrable (weightAt v s) (m.law.cols m.n) ∧
        (∫ X in projBox m W A y t, weightAt v s X ∂m.law.cols m.n) ≤
          C*(widths A t+err d m.N)

theorem tests (B : ℝ) (q : ℕ) (hb : 0 < b) (hc : 0 < c) (ha : 0 < a)
    {s : ℝ} (hs : 1 ≤ s) : ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (m : Sample B) (W : m.Ω), LinearMinor m W q b c a → Tests m W q s C d := by
  let k := ⌈s⌉₊
  have hk : s ≤ ↑(2*k:ℕ) := by push_cast; linarith [show s ≤ (k:ℝ) from Nat.le_ceil _]
  obtain ⟨C,hC,h⟩ := power_box B q (2*k) hb hc ha
  refine ⟨3*C,_,by positivity,resolution_pos (powerRate_pos hb hc ha (2*k)) q,?_⟩
  intro m W hW A hA y t ht
  have hh := h m W hW A hA y t ht
  have he := (hh 0 (by simp) 0 (by simp)).2
  simp only [power,mul_zero,pow_zero,setIntegral_const,smul_eq_mul,mul_one] at he
  constructor
  · linarith [measureReal_nonneg (μ := m.law.cols m.n) (s := projBox m W A y t)]
  intro v hv
  obtain ⟨hi,h₁⟩ := hh v hv k le_rfl
  obtain ⟨hj,h₂⟩ := hh v hv 0 (by simp)
  have ht' := (hj.const_mul (2:ℝ)).add hi
  have hp : 0 ≤ s := zero_le_one.trans hs
  have hw : Integrable (weightAt v s) (m.law.cols m.n) := by
    have hcont : Continuous (weightAt v s) :=
      continuous_const.add ((pick_cont v).abs.rpow_const fun _ => Or.inr hp)
    apply ht'.mono' hcont.aestronglyMeasurable
    filter_upwards with X
    rw [Real.norm_of_nonneg (show 0 ≤ weightAt v s X by unfold weightAt; positivity)]
    exact ordinary_majorant hs hk _ _
  refine ⟨hw,(integral_mono hw.integrableOn ht'.integrableOn (ordinary_majorant hs hk v)).trans ?_⟩
  rw [integral_add' (hj.const_mul _).integrableOn hi.integrableOn,integral_const_mul]
  linarith

theorem lemma31 (B : ℝ) (q : ℕ) :
    ∃ C a : ℝ, 1 ≤ C ∧ 0 < a ∧ ∃ E : (m : Sample B) → Set m.Ω,
      (∀ m : Sample B, m.μ.real (E m) ≤ C*err a m.N) ∧
      ∀ s : ℝ, 1 ≤ s → ∃ D d : ℝ, 0 < D ∧ 0 < d ∧
        ∀ (m : Sample B) (W : m.Ω), W ∉ E m → Tests m W q s D d := by
  obtain ⟨b,c,C,a,hb,hc,hC,ha,h⟩ := linear_minor B q
  choose E hE he using h
  refine ⟨C,a,hC,ha,E,hE,?_⟩
  intro s hs
  obtain ⟨D,d,hD,hd,hh⟩ := tests B q hb hc ha hs
  exact ⟨D,d,hD,hd,fun m W hW => hh m W (he m W hW)⟩
end TwoPoint.Uniform.Fresnel
