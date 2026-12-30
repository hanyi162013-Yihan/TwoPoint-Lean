import TwoPoint.FixedPlan
import TwoPoint.CountLevels
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint.Uniform.Many
variable {n r : ℕ} {B δ η K M γ a b t L W : ℝ}
namespace Plan
variable (P : Plan r B δ η K M γ) (s : Sample B) (u : ℝ)
  (A : (I : Finset (Fin s.n)) → Finset (Vec I.card))

def levelEvent (w : Vec s.n) (j : Fin r) (i : LevelIndex s.n) : Set s.Ω :=
  let D := i.1
  let I := i.2.1
  let k := i.2.2.val
  let t := err P.b s.N*2^k
  {ω | (AdmissibleBlock P.α (P.p/2) D ∧ t ≤ 1/P.L ∧
      ω ∈ s.classEvent w K M (upperLevel s.law D r P.L (width r K M) (rowCutoff r δ)
        (blockGain r P.p δ η) t)) ∨
    (γ*s.N ≤ I.card ∧ (A I).card ≤ (codeBase r/u*P.a)^I.card ∧
      ω ∈ s.classEvent w K M (low s.law D I j P.L P.b u (A I)))}

def cost (r : ℕ) (M : ℝ) := 2*(1+2*M)^params r

theorem level_bound (h : P.Ready s) {w : Vec s.n} (hw : ‖w‖ = 1)
    (hu : err P.b s.N ≤ u) (hu' : u ≤ 1) (j : Fin r) (i : LevelIndex s.n) :
    s.μ.real (P.levelEvent s u A w j i) ≤ cost r M * err 14 s.N := by
  let D := i.1
  let I := i.2.1
  let k := i.2.2.val
  let t := err P.b s.N*2^k
  let U := s.classEvent w K M (upperLevel s.law D r P.L (width r K M) (rowCutoff r δ)
    (blockGain r P.p δ η) t)
  let V := s.classEvent w K M (low s.law D I j P.L P.b u (A I))
  let X := {ω | AdmissibleBlock P.α (P.p/2) D ∧ t ≤ 1/P.L ∧ ω ∈ U}
  let Y := {ω | γ*s.N ≤ I.card ∧ (A I).card ≤ (codeBase r/u*P.a)^I.card ∧ ω ∈ V}
  have hh : 0 < r := Nat.zero_lt_of_lt j.isLt
  have hM := P.hM
  have hX : s.μ.real X ≤ (1+2*M)^params r * err 14 s.N := by
    rcases X.eq_empty_or_nonempty with he|⟨ω,hD,ht,_⟩
    · rw [he,measureReal_empty]
      have := err_pos 14 s.N
      positivity
    have hl : err P.b s.N ≤ t := le_mul_of_one_le_right (err_pos _ _).le
      (one_le_pow₀ (by norm_num))
    apply (measureReal_mono (show X ⊆ U from fun _ hx => hx.2.2) (measure_ne_top _ _)).trans
    exact large_level s hw P.hK P.hM P.hF P.hL P.large P.hb P.cut hl ht hh hD h.2.2.2
  have hY : s.μ.real Y ≤ (1+2*M)^params r * err 14 s.N := by
    rcases Y.eq_empty_or_nonempty with he|⟨ω,hI,hR,_⟩
    · rw [he,measureReal_empty]
      have := err_pos 14 s.N
      positivity
    apply (measureReal_mono (show Y ⊆ V from fun _ hy => hy.2.2) (measure_ne_top _ _)).trans
    exact small_level s hw P.hK P.hM (zero_lt_one.trans_le P.hL) P.hb P.cut
      P.ha P.saving hu hu' j D I hI (A I) hR
  change s.μ.real (X ∪ Y) ≤ _
  apply (measureReal_union_le X Y).trans
  unfold cost
  linarith

def allLevels (w : Vec s.n) (j : Fin r) := ⋃ i, P.levelEvent s u A w j i

theorem allLevels_bound (h : P.Ready s) {w : Vec s.n} (hw : ‖w‖ = 1)
    (hu : err P.b s.N ≤ u) (hu' : u ≤ 1) (j : Fin r) :
    s.μ.real (P.allLevels s u A w j) ≤ cost r M * err 11 s.N := by
  have hM := P.hM
  have ht : 0 < cost r M := by unfold cost; positivity
  apply (measureReal_iUnion_fintype_le _).trans
  apply (sum_le_sum (s := univ) fun i _ => P.level_bound s u A h hw hu hu' j i).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (index_count s.n)
    (mul_pos ht (err_pos _ _)).le).trans
  rw [mul_left_comm,err,err,← exp_add]
  exact le_of_eq (by unfold Sample.N; congr 2; ring)
end Plan
end TwoPoint.Uniform.Many
