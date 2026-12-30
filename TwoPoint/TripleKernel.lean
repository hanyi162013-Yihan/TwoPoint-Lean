import TwoPoint.TripleEvent
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Signs
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
variable {B : ℝ} {s : Sample B} {ω : s.Ω}

theorem axis_difference (h : ω ∈ equalRows s) {i k : Fin s.n} (hi : i.val < 3)
    (hk : k.val < 3) (j : Fin s.n) (hj : s.ev ω j ≠ 0) :
    ⟪s.basis ω j,axis i-axis k⟫ = 0 := by
  rw [inner_sub_right,inner_axis,inner_axis,sub_eq_zero]
  apply mul_left_cancel₀ hj
  have he := s.op_basis ω j
  have h' : s.op ω (s.basis ω j) i = s.op ω (s.basis ω j) k := by
    change (s.matrix ω i) ⬝ᵥ (s.basis ω j).ofLp = (s.matrix ω k) ⬝ᵥ (s.basis ω j).ofLp
    rw [show s.matrix ω i = s.matrix ω k from funext (h i k hi hk)]
  rw [he] at h'
  exact h'

theorem three_null (h : ω ∈ equalRows s) (hn : 3 ≤ s.n) :
    ∃ i j, i ≠ j ∧ s.ev ω i = 0 ∧ s.ev ω j = 0 := by
  let a : Fin s.n := ⟨0,by omega⟩
  let b : Fin s.n := ⟨1,by omega⟩
  let c : Fin s.n := ⟨2,by omega⟩
  have ha : a.val < 3 := by simp [a]
  have hb : b.val < 3 := by simp [b]
  have hc : c.val < 3 := by simp [c]
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  let x := axis a-axis b
  let y := axis a-axis c
  have hx : x b = -1 := by simp [x,axis,hab.symm]
  have hy : y b = 0 := by simp [y,axis,hab.symm,hbc]
  have hz : y c = -1 := by simp [y,axis,hac.symm]
  obtain ⟨i,hi⟩ : ∃ i, ⟪s.basis ω i,y⟫ ≠ 0 := by
    by_contra! h'
    have hh : y = 0 := basis_ext (s.basis ω) (fun i => by rw [h',inner_zero_right])
    simp [hh] at hz
  have hi' : s.ev ω i = 0 := by
    by_contra h'
    exact hi (axis_difference h ha hc _ h')
  by_contra! h'
  have he : ⟪s.basis ω i,y⟫ • x = ⟪s.basis ω i,x⟫ • y := by
    apply basis_ext (s.basis ω)
    intro j
    rw [real_inner_smul_right,real_inner_smul_right]
    by_cases hij : i = j
    · rw [hij,mul_comm]
    have hj : s.ev ω j ≠ 0 := h' i j hij hi'
    rw [show ⟪s.basis ω j,x⟫ = 0 from axis_difference h ha hb j hj,
      show ⟪s.basis ω j,y⟫ = 0 from axis_difference h ha hc j hj,mul_zero,mul_zero]
  have hv := congrArg (fun v : Vec s.n => v b) he
  change ⟪s.basis ω i,y⟫ * x b = ⟪s.basis ω i,x⟫ * y b at hv
  rw [hx,hy,mul_zero,mul_neg_one,neg_eq_zero] at hv
  exact hi hv

theorem bernoulli_obstruction (d : ℕ) :
    (sample d).μ.real (equalRows (sample d)) = 2/2^(2*(d+3)) ∧
    2/2^(2*(d+3)) ≤ (sample d).μ.real (sample d).repeated := by
  refine ⟨triple_probability d,?_⟩
  rw [← triple_probability]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hw
  obtain ⟨i,j,hij,hi,hj⟩ := three_null hw (show 3 ≤ d+3 by omega)
  refine ⟨i,j,hij,?_⟩
  change |√(sample d).N*(sample d).ev ω i| = |√(sample d).N*(sample d).ev ω j|
  rw [hi,hj]
end TwoPoint.Uniform.Signs
