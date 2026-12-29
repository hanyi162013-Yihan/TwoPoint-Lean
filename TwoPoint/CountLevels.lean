import TwoPoint.CountingPlan

/-! Finite union of levels from both ranges. The same index includes
the chosen principal block, coordinate restriction and dyadic index. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {B δ η K M : ℝ} {n r : ℕ}

abbrev LevelIndex (n : ℕ) := Finset (Fin n) × Finset (Fin n) × Fin (n+1)

theorem index_count (n : ℕ) : (Fintype.card (LevelIndex n):ℝ) ≤ exp (3*n) := by
  simp only [LevelIndex,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have h : (2:ℝ)^n ≤ exp n := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) n
    rwa [← exp_nat_mul,mul_one] at hh
  rw [show 3*(n:ℝ) = n+(n+n) by ring,exp_add,exp_add]
  exact mul_le_mul h (mul_le_mul h (add_one_le_exp _) (by positivity) (exp_pos _).le)
    (by positivity) (exp_pos _).le

namespace CountingPlan
variable (P : CountingPlan B δ η K M) (s : Sample B)

def levelEvent (w : Vec s.n) (j : Fin r) (i : LevelIndex s.n) : Set s.Ω :=
  let D := i.1
  let I := i.2.1
  let k := i.2.2.val
  let t := err P.b s.N*2^k
  let R := spreadScale δ η*√s.N*2^k
  {ω | (AdmissibleBlock P.α (P.p/2) D ∧ t ≤ 1/P.L ∧
      ω ∈ s.classEvent w K M (upperLevel s.law D r P.L (stepWidth K M) (rowCutoff δ)
        (blockGain P.p δ η) t)) ∨
    (s.N ≤ 2*I.card ∧ R ≤ exp (P.b*s.N) ∧
      ω ∈ s.classEvent w K M (lowerLevel s.law D I j P.L P.b P.a R))}

def totalCost (δ η M : ℝ) := (1+gridFactor (spreadScale δ η))*(1+2*M)^6

theorem level_bound (h : P.Ready s) {w : Vec s.n} (hw : ‖w‖ = 1)
    (hr : r ≤ 2) (j : Fin r) (i : LevelIndex s.n) :
    s.μ.real (P.levelEvent s w j i) ≤ totalCost δ η M * err 13 s.N := by
  let D := i.1
  let I := i.2.1
  let k := i.2.2.val
  let t := err P.b s.N*2^k
  let R := spreadScale δ η*√s.N*2^k
  let U := s.classEvent w K M (upperLevel s.law D r P.L (stepWidth K M) (rowCutoff δ)
    (blockGain P.p δ η) t)
  let V := s.classEvent w K M (lowerLevel s.law D I j P.L P.b P.a R)
  let X := {ω | AdmissibleBlock P.α (P.p/2) D ∧ t ≤ 1/P.L ∧ ω ∈ U}
  let Y := {ω | s.N ≤ 2*I.card ∧ R ≤ exp (P.b*s.N) ∧ ω ∈ V}
  have hh : 0 < r := Nat.zero_lt_of_lt j.isLt
  have hc := spreadScale_pos P.hd P.he
  have hg := gridFactor_pos hc
  have hM := P.hM
  have hX : s.μ.real X ≤ (1+2*M)^6 * err 13 s.N := by
    rcases X.eq_empty_or_nonempty with he|⟨ω,hD,ht,_⟩
    · rw [he,measureReal_empty]
      have := err_pos 13 s.N
      positivity
    have hl : err P.b s.N ≤ t := le_mul_of_one_le_right (err_pos _ _).le
      (one_le_pow₀ (by norm_num))
    apply (measureReal_mono (show X ⊆ U from fun _ hx => hx.2.2) (measure_ne_top _ _)).trans
    apply (s.large_level hw P.hK P.hM P.hF P.hL P.large P.hb₁ hl ht hh hr hD h.2.2.2).trans
    exact mul_le_mul_of_nonneg_left (err_mono (by norm_num) s.positive.le) (by positivity)
  have hY : s.μ.real Y ≤ gridFactor (spreadScale δ η)*(1+2*M)^6 * err 13 s.N := by
    rcases Y.eq_empty_or_nonempty with he|⟨ω,hI,hR,_⟩
    · rw [he,measureReal_empty]
      have := err_pos 13 s.N
      positivity
    have hl : spreadScale δ η*√s.N ≤ R :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    apply (measureReal_mono (show Y ⊆ V from fun _ hy => hy.2.2) (measure_ne_top _ _)).trans
    exact s.small_level hw P.hK P.hM hc (zero_lt_one.trans_le P.hL) P.hb₁
      P.ha P.precision P.saving h.2.2.1 hl hR hr j D I hI
  change s.μ.real (X ∪ Y) ≤ _
  apply (measureReal_union_le X Y).trans
  unfold totalCost
  linarith

def allLevels (w : Vec s.n) (j : Fin r) := ⋃ i, P.levelEvent s w j i

theorem allLevels_bound (h : P.Ready s) {w : Vec s.n} (hw : ‖w‖ = 1)
    (hr : r ≤ 2) (j : Fin r) :
    s.μ.real (P.allLevels s w j) ≤ totalCost δ η M * err 10 s.N := by
  have hM := P.hM
  have hg := gridFactor_pos (spreadScale_pos P.hd P.he)
  have ht : 0 < totalCost δ η M := by unfold totalCost; positivity
  apply (measureReal_iUnion_fintype_le _).trans
  apply (sum_le_sum (s := univ) fun i _ => P.level_bound s h hw hr j i).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (index_count s.n)
    (mul_pos ht (err_pos _ _)).le).trans
  rw [mul_left_comm,err,err,← exp_add]
  exact le_of_eq (by unfold Sample.N; congr 2; ring)
end CountingPlan
end TwoPoint
