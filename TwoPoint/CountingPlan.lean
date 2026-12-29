import TwoPoint.SmallLevel

/-! Order of choice of the constants in §13. Fix the aspect ratio and
the factor in Lemma 12.5 before choosing L, then the lattice precision
and finally the exponential cutoff. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint
variable {B δ η K M : ℝ}

theorem spreadScale_pos (hd : 0 < δ) (he : 0 < η) : 0 < spreadScale δ η := by
  unfold spreadScale
  positivity

structure CountingPlan (B δ η K M : ℝ) where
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
  large : exp 20*(F*equationFactor K M) ≤ L
  ha : 0 < a
  precision : a ≤ spreadScale δ η/10
  saving : gridLoss (spreadScale δ η) (equationFactor K M) L ^ 4*a ≤ exp (-40)
  hb : 0 < b
  hb₁ : b ≤ 1
  hb₂ : b ≤ log 2
  nets : ∀ᶠ N : ℝ in atTop, ∀ ν : EntryLaw B, ∀ n : ℕ, (n:ℝ) = N →
    UpperNets ν n α (p/2) (rowCutoff δ) (blockGain p δ η) (stepWidth K M) L F b

theorem counting_plan (B : ℝ) (hd : 0 < δ) (he : 0 < η) (hK : 0 < K) (hM : 0 < M) :
    Nonempty (CountingPlan B δ η K M) := by
  obtain ⟨C,s,α,H⟩ := rectangle_control B
  have hα := H.positive.2.2
  let p := min (δ/2) (min (1/2) (α/4))
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1/2 ∧ p ≤ α/4 := le_min_iff.mp (min_le_right _ _)
  let m := blockGain p δ η
  have hm : 0 < m := blockGain_pos hp hd he
  let F := levelFactor B C s m
  let L := max 8 (max (4/√m) (exp 20*(F*equationFactor K M)))
  have h₁ : 8 ≤ L := le_max_left _ _
  have h₂ : 4/√m ≤ L ∧ exp 20*(F*equationFactor K M) ≤ L := max_le_iff.mp (le_max_right _ _)
  obtain ⟨b₀,hb₀,hnet⟩ := H.upper_nets (rowCutoff_pos hd) hm (half_pos hp) h₁ h₂.1 (stepWidth K M)
  let b := min b₀ (min 1 (log 2))
  have hb : 0 < b := by have := log_pos (by norm_num : (1:ℝ) < 2); unfold b; positivity
  have hb' : b ≤ 1 ∧ b ≤ log 2 := le_min_iff.mp (min_le_right _ _)
  let D := gridLoss (spreadScale δ η) (equationFactor K M) L
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let a := min (spreadScale δ η/10) (exp (-40)/D^4)
  have ha : 0 < a := by have := spreadScale_pos hd he; unfold a; positivity
  have hh : D^4*a ≤ exp (-40) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨⟨α,p,F,L,a,b,hd,he,hK,hM,hp,min_le_left _ _,hp'.1,hp'.2,levelFactor_pos _ _ _ _,
    by linarith,h₂.2,ha,min_le_left _ _,hh,hb,hb'.1,hb'.2,?_⟩⟩
  filter_upwards [hnet] with N h
  intro ν n hn r hr₀ hr D hD t ht ht'
  exact h ν n hn r hr₀ hr D hD t
    ((err_mono (show b ≤ b₀ from min_le_left _ _) (Nat.cast_nonneg n)).trans ht) ht'

namespace CountingPlan
variable (P : CountingPlan B δ η K M)

def tolerances : Tolerances where
  μ := min (δ/8) (1/16)
  ρ := η
  γ := η/4
  α := P.a
  b := P.b
  positive := by have := P.hd; have := P.he; exact ⟨by positivity,P.he,by positivity,P.ha,P.hb⟩

def Ready (s : Sample B) :=
  2 ≤ P.p*s.N ∧ 2*rowNetCost (rowCutoff δ) η ≤ P.p/2*s.N ∧ 1 ≤ P.a*√s.N ∧
  UpperNets s.law s.n P.α (P.p/2) (rowCutoff δ) (blockGain P.p δ η)
    (stepWidth K M) P.L P.F P.b

theorem ready_eventually : ∀ᶠ N : ℝ in atTop, ∀ s : Sample B, s.N = N → P.Ready s := by
  have hp := P.hp
  have ha := P.ha
  filter_upwards [P.nets,eventually_ge_atTop (2/P.p),
    eventually_ge_atTop (2*rowNetCost (rowCutoff δ) η/(P.p/2)),
    eventually_ge_atTop ((1/P.a)^2)] with N h h₁ h₂ h₃
  intro s he
  refine ⟨?_,?_,?_,h _ _ he⟩
  · rw [he,mul_comm]
    exact (div_le_iff₀ hp).mp h₁
  · rw [he,mul_comm (P.p/2)]
    exact (div_le_iff₀ (by positivity)).mp h₂
  · rw [he,mul_comm]
    exact (div_le_iff₀ ha).mp (Real.le_sqrt_of_sq_le h₃)

theorem select_block {s : Sample B} (h : P.Ready s) {r : ℕ} (hr₀ : 0 < r) (hr : r ≤ 2)
    {V : Fin s.n → Vec r} (hV : IsFrame V) (hh : FrameSpread δ η V) :
    ∃ D : Finset (Fin s.n), AdmissibleBlock P.α (P.p/2) D ∧
      FrameRegular s.N (rowCutoff δ) (blockGain P.p δ η) (splitFrame D V).1 := by
  let d := ⌊P.p*s.N⌋₊
  have hn := s.positive
  have hp := P.hp
  have hl : P.p/2*s.N ≤ d := by
    linarith [h.1,show P.p*s.N < (d:ℝ)+1 from Nat.lt_floor_add_one _]
  have hu : (d:ℝ) ≤ P.p*s.N := Nat.floor_le (by positivity)
  have hd : (d:ℝ) ≤ δ*s.N/2 := by linarith [mul_le_mul_of_nonneg_right P.hp₁ hn.le]
  obtain ⟨D,hD,hreg⟩ := lemma121 P.hd P.he hd (h.2.1.trans hl) hl s.pos hr₀ hr hV hh
  refine ⟨D,?_,hreg⟩
  have he : (D.card:ℝ)+Dᶜ.card = s.N := card_split D
  rw [hD] at he
  have h₁ : s.N ≤ 2*Dᶜ.card := by linarith [mul_le_mul_of_nonneg_right P.hp₂ hn.le]
  have hα : 0 < P.α := by linarith [P.hp₃]
  unfold AdmissibleBlock
  rw [hD,Nat.cast_add]
  exact ⟨hl,h₁,by linarith [mul_le_mul_of_nonneg_right P.hp₃ hn.le,
    mul_le_mul_of_nonneg_left h₁ hα.le]⟩
end CountingPlan
end TwoPoint
