import TwoPoint.Widths

/-! Random widths in Proposition 5.3. Unit-width bins are used here
in place of dyadic bins. The coefficient is finite and uniform in the
number of eigenvectors. The loss is quadratic in the bin index. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint

def widthCost := 1 + 12*exp 1 * ∑' j : ℕ, (1+(j:ℝ)^2)*exp (-(j:ℝ))

theorem random_widths {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hr : Fintype.card ι ≤ 2)
    (A : Set Ω) (D : ℕ → Set Ω) (V : Ω → ℝ) (X : κ → Ω → ℝ) (p : ι → κ → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ i j, 0 ≤ p i j) (hm : ∀ i, ∑ j, p i j ≤ 1)
    (hi : ∀ j, Integrable (fun ω => tilt (X j ω)) μ)
    (hx : ∀ j, Measurable (X j)) (hd : ∀ n, MeasurableSet (D n))
    (hv : ∀ ω ∈ A, 0 ≤ V ω ∧ ∃ i, V ω^2 = ∑ j, p i j*(X j ω)^2)
    (hcover : ∀ ω ∈ A, ∀ n : ℕ, V ω < (n:ℝ)+1 → ω ∈ D n)
    (hzero : μ.real (D 0) ≤ M)
    (hfixed : ∀ (n : ℕ), 1 ≤ n → ∀ j,
      (∫ ω in D n, tilt (X j ω) ∂μ) ≤ (1+(n:ℝ)^2)*M) :
    μ.real A ≤ widthCost*M := by
  let S := fun (n : ℕ) (i : ι) => D n ∩ {ω | (n:ℝ)^2 ≤ ∑ j, p i j*(X j ω)^2}
  let B := fun n : ℕ => if n = 0 then (∅ : Set Ω) else ⋃ i, S n i
  have hsub : A ⊆ D 0 ∪ ⋃ n, B n := by
    intro ω hw
    obtain ⟨hw0,i,he⟩ := hv ω hw
    let n := ⌊V ω⌋₊
    have hω := hcover ω hw n (Nat.lt_floor_add_one _)
    by_cases hn : n = 0
    · exact Or.inl (hn ▸ hω)
    right
    apply Set.mem_iUnion.mpr
    refine ⟨n,?_⟩
    unfold B
    rw [ite_eq_right hn]
    exact Set.mem_iUnion.mpr ⟨i,hω,(pow_le_pow_left₀
      (Nat.cast_nonneg n) (Nat.floor_le hw0) 2).trans_eq he⟩
  let f := fun n : ℕ => (1+(n:ℝ)^2)*exp (-(n:ℝ))
  have hb : ∀ n : ℕ, μ.real (B n) ≤ (12*exp 1*M)*f n := by
    intro n
    unfold B
    by_cases h : n = 0
    · rw [ite_eq_left h,measureReal_empty]
      unfold f
      positivity
    rw [ite_eq_right h]
    have hn : 1 ≤ n := by omega
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hs : ∀ i, MeasurableSet (S n i) := by
      intro i
      exact (hd n).inter (measurableSet_le measurable_const (by fun_prop))
    have hi' : ∀ i, μ.real (S n i) ≤ 6*exp 1*exp (-(n:ℝ))*((1+(n:ℝ)^2)*M) :=
      fun i => weighted_piece μ (p i) X (hp i) (hm i) hn' (by positivity)
        (hs i) (hd n) Set.inter_subset_left (fun _ hω => hω.2) hi (hfixed n hn)
    apply (measureReal_iUnion_fintype_le _).trans
    apply (sum_le_sum fun i _ => hi' i).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    have hcard : (Fintype.card ι : ℝ) ≤ 2 := by exact_mod_cast hr
    apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤
      6*exp 1*exp (-(n:ℝ))*((1+(n:ℝ)^2)*M))).trans
    unfold f
    exact le_of_eq (by ring)
  have htail := union_series μ ((width_summable 2).mul_left (12*exp 1*M)) B hb
  rw [tsum_mul_left] at htail
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add hzero htail).trans
  unfold widthCost
  exact le_of_eq (by ring)

theorem conditional_cap {p M E : ℝ} (h : p ≤ widthCost*(M+E))
    (hp : p ≤ 1) (he : 0 ≤ widthCost*E) :
    p ≤ min 1 (widthCost*M) + widthCost*E := by
  rw [← min_add_add_right]
  rw [mul_add] at h
  exact le_min (hp.trans (le_add_of_nonneg_right he)) h

theorem width_resolvent {W : ℝ} (hw : 0 < W) :
    W * W^(-1/8:ℝ) = W^(7/8:ℝ) := by
  rw [show (7/8:ℝ) = 1+ -1/8 by norm_num, Real.rpow_add hw, Real.rpow_one]

end TwoPoint
