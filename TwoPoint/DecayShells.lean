import TwoPoint.Smoothing
/-! Integration of exceptional frequency sets, §5. No nesting is
required. A finite positive majorant handles the last dyadic level. -/
noncomputable section
open MeasureTheory Real Set Finset
namespace TwoPoint.Uniform
variable {X : Type*} [MeasurableSpace X]
  {A L D q C e : ℝ} {J : ℕ} {W : Set X} {f : X → ℝ}

structure DecayShells (μ : Measure X) (W : Set X) (f : X → ℝ) (C e : ℝ) where
  J : ℕ
  D : ℝ
  q : ℝ
  A : ℝ
  L : ℝ
  E : ℕ → Set X
  growth : 1 ≤ D
  rate : 0 < q
  gap : D*q ≤ 1/2
  vol : 0 < A
  height : 0 < L
  cost : A*L*D ≤ C
  stop : L*q^J ≤ e
  initial : ∀ x ∈ W, f x ≤ L+e
  size : ∀ j ≤ J, μ (E j) ≤ ENNReal.ofReal (A*D^j)
  decay : ∀ j ≤ J, ∀ x ∈ W, x ∉ E j → f x ≤ L*q^j+e

theorem DecayShells.majorant {μ : Measure X} (S : DecayShells μ W f C e) :
    ∃ G : X → ℝ, Integrable G μ ∧ (∀ x, 0 ≤ G x) ∧ (∫ x, G x ∂μ) ≤ 2*C ∧
      ∀ x ∈ W, f x ≤ G x + 2*e := by
  let B := fun j => toMeasurable μ (S.E (j+1))
  let g := fun (j : ℕ) => (B j).indicator (fun _ => S.L*S.q^j)
  let I := range S.J
  let G := fun x => ∑ j ∈ I, g j x
  have hD : 0 < S.D := lt_of_lt_of_le zero_lt_one S.growth
  have hq := S.rate
  have hA := S.vol
  have hL := S.height
  have hc : 0 < C := lt_of_lt_of_le (by positivity) S.cost
  have he : 0 < e := lt_of_lt_of_le (by positivity) S.stop
  have hm (j) : MeasurableSet (B j) := measurableSet_toMeasurable _ _
  have hv (j) (hj : j ∈ I) : μ (B j) ≤ ENNReal.ofReal (S.A*S.D^(j+1)) := by
    unfold B
    rw [measure_toMeasurable]
    exact S.size _ (Nat.succ_le_of_lt (mem_range.mp hj))
  have hi (j) (hj : j ∈ I) : Integrable (g j) μ :=
    (integrable_indicator_iff (hm j)).mpr
      (integrableOn_const ((hv j hj).trans_lt ENNReal.ofReal_lt_top).ne)
  have hp (j x) : 0 ≤ g j x := Set.indicator_nonneg (fun _ _ => by positivity) _
  have hG (x) : 0 ≤ G x := sum_nonneg fun j _ => hp j x
  refine ⟨G,integrable_finsetSum _ hi,hG,?_,?_⟩
  · have hg : (∑ j ∈ I, (1/2:ℝ)^j) ≤ 2 := by
      simpa [I] using (show (∑ j ∈ Finset.Ico 0 S.J, (1/2:ℝ)^j) ≤ 2 by
        apply (geom_sum_Ico_le_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans
        norm_num)
    unfold G
    rw [integral_finsetSum _ hi,mul_comm 2]
    apply le_trans _ (mul_le_mul_of_nonneg_left hg hc.le)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    unfold g
    rw [integral_indicator (hm j),setIntegral_const,smul_eq_mul]
    have hμ := (ENNReal.le_ofReal_iff_toReal_le
      ((hv j hj).trans_lt ENNReal.ofReal_lt_top).ne (by positivity)).mp (hv j hj)
    apply (mul_le_mul_of_nonneg_right hμ (show 0 ≤ S.L*S.q^j by positivity)).trans
    rw [show S.A*S.D^(j+1)*(S.L*S.q^j) = S.A*S.L*S.D*(S.D*S.q)^j by rw [pow_succ,mul_pow]; ring]
    exact mul_le_mul S.cost
      (pow_le_pow_left₀ (by positivity) S.gap _) (by positivity) hc.le
  intro x hx
  have step (j : ℕ) (hj : j ≤ S.J) :
      f x ≤ G x + e ∨ f x ≤ S.L*S.q^j+e := by
    induction j with
    | zero => right; simpa using S.initial x hx
    | succ j ih =>
      rcases ih (by omega) with h|h
      · exact Or.inl h
      by_cases h' : x ∈ S.E (j+1)
      · left
        have he' : S.L*S.q^j ≤ G x := by
          apply le_trans _ (single_le_sum (f := fun l => g l x) (fun l _ => hp l x)
            (show j ∈ I by exact mem_range.mpr (by omega)))
          unfold g
          rw [indicator_of_mem (show x ∈ B j from subset_toMeasurable _ _ h')]
        exact h.trans (add_le_add he' le_rfl)
      exact Or.inr (S.decay _ hj x hx h')
  rcases step S.J le_rfl with h|h
  · linarith
  linarith [S.stop,hG x]
end TwoPoint.Uniform
