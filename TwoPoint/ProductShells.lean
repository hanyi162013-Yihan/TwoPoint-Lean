import TwoPoint.TruncatedMoment

/-! Lemma 7.2. Product-tail covering by rectangles. Zero indices mean that
the corresponding marginal is unrestricted. This includes an infinite
factor, which occurs at an exact pole. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint.Truncation
variable {Ω : Type*} {S T : Ω → ENNReal} {u : ℝ}

def slice (S : Ω → ENNReal) (i : ℕ) : Set Ω := {ω | i = 0 ∨ ω ∈ above S (exp i)}

theorem product_cover (hu : 1 ≤ u) :
    above (S*T) u ⊆ ⋃ i ∈ range (⌊log u⌋₊+1),
      slice S i ∩ slice T (⌊log u⌋₊-i-1) := by
  let n := ⌊log u⌋₊
  have hp : 0 < u := by linarith
  have hn : exp n ≤ u := by
    calc
      _ ≤ exp (log u) := exp_le_exp.mpr (Nat.floor_le (log_nonneg hu))
      _ = _ := exp_log hp
  intro ω hω
  apply Set.mem_iUnion₂.mpr
  by_cases h : ω ∈ above S (exp n)
  · exact ⟨n,mem_range.mpr (by omega),Or.inr h,Or.inl (by omega)⟩
  obtain ⟨i,hi,hi₁,hi₂⟩ := cell_cover n ω h
  refine ⟨i,hi,hi₁,?_⟩
  change n-i-1 = 0 ∨ ENNReal.ofReal (exp ↑(n-i-1)) < T ω
  by_cases hj : n-i-1 = 0
  · exact Or.inl hj
  right
  by_contra! ht
  change ENNReal.ofReal u < S ω*T ω at hω
  refine not_le.mpr hω ?_
  apply (mul_le_mul' hi₂ ht).trans
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  have hh : (i:ℝ)+1+↑(n-i-1) = (n:ℝ) := by exact_mod_cast (show i+1+(n-i-1)=n by omega)
  rw [hh]
  exact ENNReal.ofReal_le_ofReal hn

theorem coarse_cover (hu : 1 ≤ u) :
    above (S*T) u ⊆ above S (√u) ∪ above T (√u) := by
  intro ω h
  by_contra hn
  have h₁ : S ω ≤ ENNReal.ofReal (√u) := le_of_not_gt (fun ht => hn (Or.inl ht))
  have h₂ : T ω ≤ ENNReal.ofReal (√u) := le_of_not_gt (fun ht => hn (Or.inr ht))
  change ENNReal.ofReal u < S ω*T ω at h
  refine not_le.mpr h ?_
  apply (mul_le_mul' h₁ h₂).trans
  rw [← ENNReal.ofReal_mul (sqrt_nonneg _),mul_self_sqrt (by linarith)]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {C Q α E m a c : ℝ}

theorem coarse_product (hS : coarse μ S C m a 1 c) (hT : coarse μ T C m a 1 c) :
    coarse μ (S*T) (2*C) m a (1/2) c := by
  intro u hu
  have hr : 1 ≤ √u := Real.one_le_sqrt.mpr hu
  apply (measureReal_mono (coarse_cover hu) (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (hS _ hr) (hT _ hr)).trans
  rw [Real.rpow_neg_one,Real.rpow_neg (by linarith : 0 ≤ u),sqrt_eq_rpow]
  exact le_of_eq (by ring)

def rectangles (μ : Measure Ω) (S T : Ω → ENNReal) (C Q α E : ℝ) :=
  ∀ i j : ℕ, μ.real (slice S i ∩ slice T j) ≤ C*(Q*err α (i+j : ℝ)+E)

theorem product_log (hc : 0 ≤ C) (hq : 0 ≤ Q) (ha : 0 ≤ α) (ha' : α ≤ 1) (he : 0 ≤ E)
    (h : rectangles μ S T C Q α E) :
    logarithmic μ (S*T) (C*exp 2) Q α E := by
  intro u hu
  let n := ⌊log u⌋₊
  have hp : 0 < u := by linarith
  have hh : log u < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hg : (n:ℝ) ≤ log u := Nat.floor_le (log_nonneg hu)
  have he' : 1 ≤ exp 2 := one_le_exp (by norm_num)
  apply (measureReal_mono (product_cover hu) (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (sum_le_card_nsmul _ _ (C*exp 2*(Q*u^(-α)+E)) ?_).trans
  · rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm (↑n+1 : ℝ),
      mul_assoc,mul_left_comm]
    have hl : (n:ℝ)+1 ≤ 1+log u := by linarith
    calc
      _ = C*exp 2*((n:ℝ)+1)*(Q*u^(-α)+E) := by unfold n; ring
      _ ≤ _ := by gcongr
  intro i hi
  let j := n-i-1
  have hl : log u ≤ (i:ℝ)+j+2 := by
    have hn : (n:ℝ) ≤ (i:ℝ)+j+1 := by exact_mod_cast (show n ≤ i+j+1 by unfold j; omega)
    linarith
  have hb : err α (i+j : ℝ) ≤ exp 2*u^(-α) := by
    rw [err,Real.rpow_def_of_pos hp,← exp_add,exp_le_exp]
    nlinarith
  apply (h i j).trans
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hc
  linarith [mul_le_mul_of_nonneg_left hb hq,mul_le_mul_of_nonneg_right he' he]

end TwoPoint.Truncation
