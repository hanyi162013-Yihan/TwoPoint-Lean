import TwoPoint.Blocks

/-! Lemma 10.1, step 1. The scalar coefficient net is deterministic
and finite with size depending only on B. -/
noncomputable section
open Real MeasureTheory Set Finset
namespace TwoPoint
variable {B : ℝ}

theorem scalar_net (K : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : Finset ℝ, ∀ x : ℝ, |x| ≤ K → ∃ a ∈ N, |x-a| < δ := by
  obtain ⟨T,_,ht,hs⟩ := (isCompact_Icc (a := -K) (b := K)).finite_cover_balls hd
  refine ⟨ht.toFinset,fun x hx => ?_⟩
  obtain ⟨a,ha,hxa⟩ := Set.mem_iUnion₂.mp (hs (abs_le.mp hx))
  exact ⟨a,ht.mem_toFinset.mpr ha,by rwa [Metric.mem_ball,Real.dist_eq] at hxa⟩

theorem normalized_upper (s : Sample B) (ω : s.Ω) {K : ℝ}
    (h : ‖s.op ω‖ ≤ K*√s.N) (x : Vec s.n) : ‖s.normalized ω x‖ ≤ K*‖x‖ := by
  change ‖(√s.N)⁻¹ • s.op ω x‖ ≤ _
  have hp := Real.sqrt_pos.mpr s.positive
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp]
  exact ((s.op ω).le_opNorm x).trans
    ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (by exact le_of_eq (by ring)))

theorem first_distance (B : ℝ) :
    Bound B fun s p z => ∃ w : Vec s.n, ‖w‖ = 1 ∧
      p = s.μ.real {ω | ∃ a : ℝ, ‖s.normalized ω w-a • w‖ ≤ blockRate B/2} ∧ z = 0 := by
  let c := blockRate B
  let K := 2*threshold B
  have hc : 0 < c := blockRate_pos B
  obtain ⟨N,hN⟩ := scalar_net (K+c) (show 0 < c/2 by positivity)
  have h4 : c ≤ 4 := by unfold c blockRate; linarith [(smallConst_bounds B).2]
  refine ⟨2+N.card*2,by have := Nat.cast_nonneg (α := ℝ) N.card; linarith,c,hc,?_⟩
  rintro s _ _ ⟨w,hw,rfl,rfl⟩
  let O := {ω | K*√s.N < ‖s.op ω‖}
  let A := fun b : ℝ => {ω | ‖s.normalized ω w-b • w‖ ≤ c}
  have hs : {ω | ∃ a : ℝ, ‖s.normalized ω w-a • w‖ ≤ c/2} ⊆ O ∪ ⋃ b ∈ N, A b := by
    rintro ω ⟨a,ha⟩
    by_cases ho : ω ∈ O
    · exact Or.inl ho
    right
    have hupper := normalized_upper s ω (K := K) (le_of_not_gt ho) w
    have ht := norm_sub_norm_le (a • w) (s.normalized ω w)
    rw [norm_smul,Real.norm_eq_abs,hw,mul_one,norm_sub_rev] at ht
    rw [hw,mul_one] at hupper
    obtain ⟨b,hb,hab⟩ := hN a (by linarith)
    refine Set.mem_iUnion₂.mpr ⟨b,hb,?_⟩
    change ‖s.normalized ω w-b • w‖ ≤ c
    apply (norm_sub_le_norm_sub_add_norm_sub _ (a • w) _).trans
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,hw,mul_one]
    linarith
  have ha : s.μ.real (⋃ b ∈ N, A b) ≤ N.card*(2*err c s.N) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    simpa using (sum_le_sum (s := N) (fun b _ => fixed_vector s hw (b • w)))
  have ho : s.μ.real O ≤ 2*err c s.N := (op_tail s).trans
    (mul_le_mul_of_nonneg_left (err_mono h4 s.positive.le) (by norm_num))
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  exact (add_le_add ho ha).trans (by exact le_of_eq (by ring))
end TwoPoint
