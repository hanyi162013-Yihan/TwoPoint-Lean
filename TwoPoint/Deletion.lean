import TwoPoint.Model

/-! §2. The last coordinate of the full unit vector is α.
The vector z is R X and r is 1/√m. These calculations only use the
block eigenpair equations, so they do not select an eigenbasis. -/
noncomputable section
open MeasureTheory Finset
open scoped RealInnerProductSpace
namespace TwoPoint

theorem common_rows {n : ℕ} (I J : Finset (Fin n))
    (hI : 7*n ≤ 8*I.card) (hJ : 7*n ≤ 8*J.card) :
    3*n ≤ 4*(I ∩ J).card := by
  have h := card_inter_add_card_union I J
  have hu := card_le_univ (I ∪ J)
  rw [Fintype.card_fin] at hu
  omega

theorem row_average {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {A E : Set Ω}
    (B : Fin n → Set Ω) (hm : MeasurableSet (A \ E))
    (hm' : ∀ j, MeasurableSet (A ∩ B j))
    (h : ∀ ω ∈ A \ E, 3*(n:ℝ) ≤ 4*∑ j, (A ∩ B j).indicator (1 : Ω → ℝ) ω) :
    μ.real A ≤ 4/(3*n) * (∑ j, μ.real (A ∩ B j)) + μ.real E := by
  have hb : ∀ j, Integrable ((A ∩ B j).indicator (1 : Ω → ℝ)) μ :=
    fun j => (integrable_const (1:ℝ)).indicator (hm' j)
  have hsum := integrable_finsetSum univ (fun j _ => hb j)
  have ha : Integrable ((A \ E).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hm
  have hi := integral_mono (ha.const_mul (3*(n:ℝ))) (hsum.const_mul 4) (by
    intro ω
    dsimp only
    by_cases hw : ω ∈ A \ E
    · rw [Set.indicator_of_mem hw, Pi.one_apply,mul_one]
      exact h ω hw
    · rw [Set.indicator_of_notMem hw,mul_zero]
      apply mul_nonneg (by norm_num)
      exact sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [integral_const_mul,integral_const_mul,integral_indicator_one hm,
    integral_finsetSum _ (fun j _ => hb j)] at hi
  simp_rw [integral_indicator_one (hm' _)] at hi
  have hs : A ⊆ (A \ E) ∪ E := by intro ω hω; by_cases hw : ω ∈ E <;> simp [hw,hω]
  refine (measureReal_mono hs (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ le_rfl))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

section Block
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : E →ₗ[ℝ] E} {u X v z : E} {η α a l b N δ r η' : ℝ}

/-- (2.5) does not assume invertibility. -/
theorem linear_test (hs : ∀ x y, ⟪x,T y⟫ = ⟪T x,y⟫)
    (ht : T u + α • X = η • u) (hv : T v = η' • v)
    (hu : ‖u‖ ≤ 1) (hv1 : ‖v‖ = 1) (hb : 0 < b) (hn : 0 < N)
    (hα : b/N ≤ |α|) :
    |⟪v,X⟫| ≤ (N/b)*|η-η'| := by
  have he := congrArg (fun y => ⟪v,y⟫) ht
  simp only [inner_add_right,hs v u,hv,real_inner_smul_left,real_inner_smul_right] at he
  have hid : α*⟪v,X⟫ = (η-η')*⟪v,u⟫ := by linarith
  have hi := abs_real_inner_le_norm v u
  rw [hv1,one_mul] at hi
  have h : b/N * |⟪v,X⟫| ≤ |η-η'| := by
    apply (mul_le_mul_of_nonneg_right hα (abs_nonneg _)).trans
    rw [← abs_mul,hid,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hi.trans hu)
  rw [div_mul_eq_mul_div, div_le_iff₀ hn] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  linarith

theorem quadratic_identity (hs : ∀ x y, ⟪x,T y⟫ = ⟪T x,y⟫)
    (ht : T u + α • X = η • u) (hb : ⟪X,u⟫ + a*α = η*α)
    (hz : T z = l • z + r • X) :
    α*(⟪z,X⟫ - r*(a-l)) = (η-l)*(⟪z,u⟫ - r*α) := by
  have he := congrArg (fun y => ⟪z,y⟫) ht
  simp only [inner_add_right,hs z u,hz,inner_add_left,
    real_inner_smul_left,real_inner_smul_right] at he
  linear_combination he - r*hb

theorem quadratic_test (hs : ∀ x y, ⟪x,T y⟫ = ⟪T x,y⟫)
    (ht : T u + α • X = η • u) (ha : ⟪X,u⟫ + a*α = η*α)
    (hz : T z = l • z + r • X) (hr : 0 ≤ r)
    (hu : ‖u‖ ≤ 1) (hα1 : |α| ≤ 1) (hb : 0 < b) (hn : 0 < N)
    (hα : b/N ≤ |α|) (hη : |η-l| ≤ δ/N) :
    |⟪z,X⟫ - r*(a-l)| ≤ (δ/b)*(r+‖z‖) := by
  have hid := quadratic_identity hs ht ha hz
  have haux : |⟪z,u⟫ - r*α| ≤ r + ‖z‖ := by
    have hi := (abs_real_inner_le_norm z u).trans
      (mul_le_of_le_one_right (norm_nonneg _) hu)
    have ht' := abs_add_le ⟪z,u⟫ (-(r*α))
    rw [← sub_eq_add_neg,abs_neg,abs_mul,abs_of_nonneg hr] at ht'
    linarith [mul_le_of_le_one_right hr hα1]
  have h : b/N * |⟪z,X⟫ - r*(a-l)| ≤ δ/N*(r+‖z‖) := by
    apply (mul_le_mul_of_nonneg_right hα (abs_nonneg _)).trans
    rw [← abs_mul,hid,abs_mul]
    exact mul_le_mul hη haux (abs_nonneg _) ((abs_nonneg _).trans hη)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  linarith
end Block
end TwoPoint
