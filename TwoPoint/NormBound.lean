import TwoPoint.LinearTail

/-! §9.2 for the full matrix. This is an unconditional bound for
the product law, uniform in the dimension and entry distribution. -/
noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint

theorem net_operator {n : ℕ} (T : Vec n →L[ℝ] Vec n) (N : Finset (Vec n))
    (hu : ∀ a ∈ N, ‖a‖ = 1) (hnet : ∀ x, ‖x‖ = 1 → ∃ a ∈ N, ‖x-a‖ ≤ 1/4)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ a ∈ N, ∀ b ∈ N, |⟪a,T b⟫| ≤ M) :
    ‖T‖ ≤ 2*M := by
  have h0 := norm_nonneg T
  have ht : ‖T‖ ≤ M+‖T‖/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro y hy
    by_cases hz : T y = 0
    · rw [hz,norm_zero]; positivity
    have hz' := norm_pos_iff.mpr hz
    let x := ‖T y‖⁻¹ • T y
    have hx : ‖x‖ = 1 := by
      unfold x
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hz'.ne']
    have he : ⟪x,T y⟫ = ‖T y‖ := by
      unfold x
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hz'.ne']
    obtain ⟨a,ha,hxa⟩ := hnet x hx
    obtain ⟨b,hb,hyb⟩ := hnet y hy
    have h₁ := abs_real_inner_le_norm (x-a) (T y)
    have h₂ := abs_real_inner_le_norm a (T (y-b))
    rw [inner_sub_left,he] at h₁
    rw [map_sub,inner_sub_right,hu a ha,one_mul] at h₂
    have hty := T.le_opNorm y
    rw [hy,mul_one] at hty
    have h₃ := h₁.trans (mul_le_mul hxa hty (norm_nonneg _) (by norm_num))
    have hbnd := (T.le_opNorm (y-b)).trans (mul_le_mul_of_nonneg_left hyb h0)
    rw [map_sub] at hbnd
    have h₄ := h₂.trans hbnd
    linarith [(abs_le.mp h₃).2,(abs_le.mp h₄).2,(abs_le.mp (h a ha b hb)).2]
  linarith

variable {B : ℝ}
def Sample.op (s : Sample B) (ω : s.Ω) :=
  (s.matrix ω).toEuclideanLin.toContinuousLinearMap

theorem eigenvalue_le_norm (s : Sample B) (ω : s.Ω) (i : Fin s.n) :
    |(s.hermitian ω).eigenvalues i| ≤ ‖s.op ω‖ := by
  let v := (s.hermitian ω).eigenvectorBasis i
  have he : s.op ω v = (s.hermitian ω).eigenvalues i • v := by
    ext j
    exact congrFun ((s.hermitian ω).mulVec_eigenvectorBasis i) j
  have hv : ‖v‖ = 1 := OrthonormalBasis.norm_eq_one _ _
  have h := (s.op ω).le_opNorm v
  rwa [he,norm_smul,Real.norm_eq_abs,hv,mul_one,mul_one] at h

theorem pay_net {k n : ℕ} (hk : k ≤ 9^n) :
    (k:ℝ)*((k:ℝ)*(2*err 20 n)) ≤ 2*err 4 n := by
  have he : (9:ℝ) ≤ exp 8 := by linarith [Real.add_one_le_exp 8]
  have h : (k:ℝ) ≤ exp ((n:ℝ)*8) := by
    rw [exp_nat_mul]
    exact (show (k:ℝ) ≤ 9^n by exact_mod_cast hk).trans (pow_le_pow_left₀ (by norm_num) he n)
  calc
    _ ≤ exp ((n:ℝ)*8)*(exp ((n:ℝ)*8)*(2*err 20 n)) :=
      mul_le_mul h (mul_le_mul_of_nonneg_right h (by have := err_pos 20 n; positivity))
        (by have := err_pos 20 n; positivity) (exp_pos _).le
    _ = _ := by
      unfold err
      rw [mul_left_comm (exp _) 2, mul_left_comm (exp _) 2, ← exp_add,← exp_add]
      congr 2
      ring

theorem op_tail (s : Sample B) :
    s.μ.real {ω | 2*threshold B*√s.N < ‖s.op ω‖} ≤ 2*err 4 s.N := by
  obtain ⟨N,hN,hu,hn⟩ := sphere_net s.n
  let A := fun x y : Vec s.n =>
    {ω : s.Ω | threshold B * √s.N ≤ |⟪x,(s.matrix ω).toEuclideanLin y⟫|}
  have hs : {ω | 2*threshold B*√s.N < ‖s.op ω‖} ⊆ ⋃ x ∈ N, ⋃ y ∈ N, A x y := by
    intro ω hw
    change 2*threshold B*√s.N < ‖s.op ω‖ at hw
    by_contra h
    have hM : 0 ≤ threshold B * √s.N := by unfold threshold; positivity
    rw [mul_assoc] at hw
    apply hw.not_ge
    apply net_operator (s.op ω) N hu hn hM
    intro x hx y hy
    by_contra! ht
    exact h (Set.mem_iUnion₂.mpr ⟨x,hx,Set.mem_iUnion₂.mpr ⟨y,hy,ht.le⟩⟩)
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply le_trans _ (pay_net hN)
  have hi : ∀ x ∈ N, s.μ.real (⋃ y ∈ N, A x y) ≤ N.card*(2*err 20 s.N) := by
    intro x hx
    apply (measureReal_biUnion_finset_le _ _).trans
    simpa using (sum_le_sum (s := N) fun y hy => bilinear_tail s (hu x hx) (hu y hy))
  simpa using sum_le_sum hi

theorem norm_bound (B : ℝ) : NormBound B (2*threshold B) := by
  refine ⟨2,by norm_num,4,by norm_num,?_⟩
  rintro s _ _ ⟨rfl,rfl⟩
  rw [zero_add]
  apply le_trans _ (op_tail s)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨i,hi⟩
  have hs := s.positive
  have hv := eigenvalue_le_norm s ω i
  unfold Sample.eig at hi
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)] at hi
  change 2*threshold B*√s.N < ‖s.op ω‖
  apply lt_of_mul_lt_mul_left _ (Real.sqrt_nonneg s.N)
  rw [mul_left_comm,Real.mul_self_sqrt hs.le]
  exact hi.trans_le (mul_le_mul_of_nonneg_left hv (sqrt_nonneg _))

end TwoPoint
