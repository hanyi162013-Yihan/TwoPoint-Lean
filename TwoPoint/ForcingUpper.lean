import TwoPoint.Mask

/-! The norm bound for the auxiliary vector. We realize one iid vector
as the first column of a fresh symmetric matrix, so the already verified
operator bound supplies the upper tail. -/
noncomputable section
open MeasureTheory Real Finset
open scoped Matrix
namespace TwoPoint
variable {B q : ℝ} {n : ℕ}

def column (x : Fin n → ℝ) : Vec n := WithLp.toLp 2 x

theorem column_tail (ν : EntryLaw B) (hn : 0 < n) :
    (iid ν (Fin n)).real {x | 2*threshold B*√(n:ℝ) < ‖column x‖} ≤ 2*err 4 n := by
  let s : Sample B := ⟨n,hn,ν⟩
  let j : Fin n := ⟨0,hn⟩
  let e : Fin n ↪ Fin n × Fin n := ⟨fun i => (j,i),fun _ _ h => congrArg Prod.snd h⟩
  let S := {x : Fin n → ℝ | 2*threshold B*√(n:ℝ) < ‖column x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).norm.measurable
  let v : Vec n := PiLp.single 2 j (1:ℝ)
  have hv : ‖v‖ = 1 := by rw [show v = _ from rfl,PiLp.norm_single,norm_one]
  have he : ∀ ω : s.Ω, s.op ω v = column (fun i => ω (e i)) := by
    intro ω
    ext i
    change (s.matrix ω *ᵥ Pi.single j 1) i = ω (j,i)
    rw [Matrix.mulVec_single_one]
    have hj : j ≤ i := Nat.zero_le _
    change ω (min i j,max i j) = _
    rw [min_eq_right hj,max_eq_left hj]
  change ((iid ν (Fin n)) S).toReal ≤ _
  rw [← (iid_coordinates ν e).measure_preimage hS.nullMeasurableSet]
  change s.μ.real ((fun ω : s.Ω => fun i => ω (e i)) ⁻¹' S) ≤ _
  apply le_trans _ (op_tail s)
  apply measureReal_mono _ (measure_ne_top (iid ν (Fin n × Fin n)) _)
  intro ω hω
  have hl := (s.op ω).le_opNorm v
  rw [he,hv,mul_one] at hl
  exact lt_of_lt_of_le hω hl

theorem forcing_norm (ω : Masks n) :
    ‖forcing ω‖ ≤ ‖column (fun i => (ω i).2.1)‖ + ‖column (fun i => (ω i).2.2)‖ := by
  apply le_trans _ (norm_sub_le _ _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← coord_energy,← coord_energy]
  apply sum_le_sum
  intro i _
  change (masked (ω i))^2 ≤ ((ω i).2.1 - (ω i).2.2)^2
  unfold masked
  split
  · exact le_rfl
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg ((ω i).2.1 - (ω i).2.2)

theorem EntryLaw.forcing_upper (ν : EntryLaw B) [IsProbabilityMeasure (maskLaw q)] (hn : 0 < n) :
    (ν.auxiliary q n).real {ω | 4*threshold B*√(n:ℝ) < ‖forcing ω‖} ≤ 4*err 4 n := by
  let S := {x : Fin n → ℝ | 2*threshold B*√(n:ℝ) < ‖column x‖}
  let f := fun ω : Masks n => fun i => (ω i).2.1
  let g := fun ω : Masks n => fun i => (ω i).2.2
  have hsub : {ω | 4*threshold B*√(n:ℝ) < ‖forcing ω‖} ⊆ (f ⁻¹' S) ∪ (g ⁻¹' S) := by
    intro ω hω
    change 4*threshold B*√(n:ℝ) < ‖forcing ω‖ at hω
    by_contra h
    have h₁ : ‖column (f ω)‖ ≤ 2*threshold B*√(n:ℝ) := le_of_not_gt fun h' => h (Or.inl h')
    have h₂ : ‖column (g ω)‖ ≤ 2*threshold B*√(n:ℝ) := le_of_not_gt fun h' => h (Or.inr h')
    unfold f at h₁
    unfold g at h₂
    linarith [forcing_norm ω]
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  have h₁ := (preimage_prob (ν.first_marginal (q := q) n) S (measure_ne_top _ _)).trans (column_tail ν hn)
  have h₂ := (preimage_prob (ν.second_marginal (q := q) n) S (measure_ne_top _ _)).trans (column_tail ν hn)
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))
end TwoPoint
