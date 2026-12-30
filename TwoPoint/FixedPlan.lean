import TwoPoint.FixedSmall
import TwoPoint.FixedRows

/-! Constants for a fixed rank and a fixed positive proportion of coordinates. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint.Uniform.Many
variable {n r : ℕ} {B δ η K M γ a b t L W : ℝ}

structure Plan (r : ℕ) (B δ η K M γ : ℝ) where
  α : ℝ
  p : ℝ
  F : ℝ
  L : ℝ
  a : ℝ
  b : ℝ
  hd : 0 < δ
  he : 0 < η
  hK : 0 < K
  hM : 0 < M
  hp : 0 < p
  hp₁ : p ≤ δ/2
  hp₂ : p ≤ 1/2
  hp₃ : p ≤ α/4
  hF : 0 < F
  hL : 1 ≤ L
  large : exp 20*(F*priceEq r K M) ≤ L
  ha : 0 < a
  small : a ≤ 1
  saving : Discount r γ (codeBase r*(priceEq r K M*L)) a
  cut : b ≤ 1/factor (params r)
  hb : 0 < b
  hb₁ : b ≤ 1
  hb₂ : b ≤ log 2
  nets : ∀ᶠ N : ℝ in atTop, ∀ ν : EntryLaw B, ∀ n : ℕ, (n:ℝ) = N →
    UpperNets r ν n α (p/2) (rowCutoff r δ) (blockGain r p δ η) (width r K M) L F b

theorem plan (B : ℝ) (r : ℕ) (hg : 0 < γ) (hd : 0 < δ) (he : 0 < η) (hK : 0 < K) (hM : 0 < M) :
    Nonempty (Plan r B δ η K M γ) := by
  obtain ⟨C,s,α,H⟩ := rectangle_control B
  have hα := H.positive.2.2
  let p := min (δ/2) (min (1/2) (α/4))
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1/2 ∧ p ≤ α/4 := le_min_iff.mp (min_le_right _ _)
  let m := blockGain r p δ η
  have hm : 0 < m := blockGain_pos r hp hd he
  let F := factor r*levelFactor B C s m
  let L := max 8 (max (4/√m) (exp 20*(F*priceEq r K M)))
  have h₁ : 8 ≤ L := le_max_left _ _
  have h₂ : 4/√m ≤ L ∧ exp 20*(F*priceEq r K M) ≤ L := max_le_iff.mp (le_max_right _ _)
  obtain ⟨b₀,hb₀,hnet⟩ := upper_nets r H (rowCutoff_pos r hd) hm (half_pos hp) h₁ h₂.1 (width r K M)
  have hf := factor_pos (params r)
  let b := min (min b₀ (1/factor (params r))) (min 1 (log 2))
  have hb : 0 < b := by have := log_pos (by norm_num : (1:ℝ) < 2); unfold b; positivity
  have hb' : b ≤ 1 ∧ b ≤ log 2 := le_min_iff.mp (min_le_right _ _)
  have hh' : b ≤ b₀ ∧ b ≤ 1/factor (params r) := le_min_iff.mp (min_le_left _ _)
  obtain ⟨a,ha,ha',hh⟩ := discount_exists r hg (mul_pos (zero_lt_one.trans_le (code_one r))
    (mul_pos (price_pos r hK hM) (by linarith : 0 < L)))
  refine ⟨⟨α,p,F,L,a,b,hd,he,hK,hM,hp,min_le_left _ _,hp'.1,hp'.2,mul_pos (factor_pos _) (levelFactor_pos _ _ _ _),
    by linarith,h₂.2,ha,ha',hh,hh'.2,hb,hb'.1,hb'.2,?_⟩⟩
  filter_upwards [hnet] with N h
  intro ν n hn hr₀ D hD t ht ht'
  exact h ν n hn hr₀ D hD t
    ((err_mono hh'.1 (Nat.cast_nonneg n)).trans ht) ht'

namespace Plan
variable (P : Plan r B δ η K M γ)

def Ready (s : Sample B) :=
  2 ≤ P.p*s.N ∧ 2*rowNetCost r (rowCutoff r δ) η ≤ P.p/2*s.N ∧ 1 ≤ P.a*√s.N ∧
  UpperNets r s.law s.n P.α (P.p/2) (rowCutoff r δ) (blockGain r P.p δ η)
    (width r K M) P.L P.F P.b

theorem ready_eventually : ∀ᶠ N : ℝ in atTop, ∀ s : Sample B, s.N = N → P.Ready s := by
  have hp := P.hp
  have ha := P.ha
  filter_upwards [P.nets,eventually_ge_atTop (2/P.p),
    eventually_ge_atTop (2*rowNetCost r (rowCutoff r δ) η/(P.p/2)),
    eventually_ge_atTop ((1/P.a)^2)] with N h h₁ h₂ h₃
  intro s he
  refine ⟨?_,?_,?_,h _ _ he⟩
  · rw [he,mul_comm]
    exact (div_le_iff₀ hp).mp h₁
  · rw [he,mul_comm (P.p/2)]
    exact (div_le_iff₀ (by positivity)).mp h₂
  · rw [he,mul_comm]
    exact (div_le_iff₀ ha).mp (Real.le_sqrt_of_sq_le h₃)

theorem select_block {s : Sample B} (h : P.Ready s) (hr₀ : 0 < r)
    {V : Fin s.n → Vec r} (hV : IsFrame V) (hh : FrameSpread δ η V) :
    ∃ D : Finset (Fin s.n), AdmissibleBlock P.α (P.p/2) D ∧
      FrameRegular s.N (rowCutoff r δ) (blockGain r P.p δ η) (splitFrame D V).1 := by
  let d := ⌊P.p*s.N⌋₊
  have hn := s.positive
  have hp := P.hp
  have hl : P.p/2*s.N ≤ d := by
    linarith [h.1,show P.p*s.N < (d:ℝ)+1 from Nat.lt_floor_add_one _]
  have hu : (d:ℝ) ≤ P.p*s.N := Nat.floor_le (by positivity)
  have hd : (d:ℝ) ≤ δ*s.N/2 := by linarith [mul_le_mul_of_nonneg_right P.hp₁ hn.le]
  obtain ⟨D,hD,hreg⟩ := lemma73 P.hd P.he hd (h.2.1.trans hl) hl s.pos hr₀ hV hh
  refine ⟨D,?_,hreg⟩
  have he : (D.card:ℝ)+Dᶜ.card = s.N := card_split D
  rw [hD] at he
  have h₁ : s.N ≤ 2*Dᶜ.card := by linarith [mul_le_mul_of_nonneg_right P.hp₂ hn.le]
  have hα : 0 < P.α := by linarith [P.hp₃]
  unfold AdmissibleBlock
  rw [hD,Nat.cast_add]
  exact ⟨hl,h₁,by linarith [mul_le_mul_of_nonneg_right P.hp₃ hn.le,
    mul_le_mul_of_nonneg_left h₁ hα.le]⟩
end Plan
end TwoPoint.Uniform.Many
