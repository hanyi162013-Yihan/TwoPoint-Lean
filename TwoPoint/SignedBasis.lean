import TwoPoint.ProjectionDamping
import TwoPoint.DirectSimplicity
/-! On the simple-spectrum event arbitrary orthonormal lists of
eigenvectors are signed sublists of the chosen spectral basis. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {m : Sample B} {W : m.Ω}
  {A S : Finset (Fin m.n)} {i : Fin m.n}
variable {g d r C L : ℝ} {q n : ℕ}
variable {k : ℕ}

theorem eigen_label (hw : W ∉ m.repeated) {v : Vec m.n} (hv : ‖v‖ = 1)
    (he : ∃ t : ℝ, m.op W v = t • v) :
    ∃ i : Fin m.n, ∃ u : ℝ, |u| = 1 ∧ v = u • m.basis W i := by
  obtain ⟨t,ht⟩ := he
  have hinj : Function.Injective (m.ev W) := by
    intro i j hij
    by_contra h'
    exact hw ⟨i,j,h',by change |√m.N*m.ev W i| = |√m.N*m.ev W j|; rw [hij]⟩
  obtain ⟨i,hi⟩ := m.residual_eigenvalue W (a := t) (e := 0)
    (show v ≠ 0 by intro he; simp [he] at hv) (by simp [ht])
  have hi' := sub_eq_zero.mp (abs_nonpos_iff.mp hi)
  have h : v = ⟪m.basis W i,v⟫ • m.basis W i := by
    apply basis_ext (m.basis W)
    intro j
    rw [real_inner_smul_right]
    by_cases hj : j = i
    · rw [hj,real_inner_self_eq_norm_sq,(m.basis W).norm_eq_one,one_pow,mul_one]
    rw [(m.basis W).orthonormal.inner_eq_zero hj,mul_zero]
    have hh : m.ev W j*⟪m.basis W j,v⟫ = t*⟪m.basis W j,v⟫ := by
      rw [← m.op_inner,ht,real_inner_smul_right]
    exact (mul_eq_zero.mp (show (m.ev W j-t)*⟪m.basis W j,v⟫ = 0 by
      rw [sub_mul,hh,sub_self])).resolve_left (sub_ne_zero.mpr (hi' ▸ hinj.ne hj))
  have hu := congrArg norm h
  rw [hv,norm_smul,Real.norm_eq_abs,(m.basis W).norm_eq_one,mul_one] at hu
  exact ⟨i,_,hu.symm,h⟩

theorem eigen_list (hw : W ∉ m.repeated) {v : Fin k → Vec m.n}
    (hv : Orthonormal ℝ v) (he : ∀ j, ∃ t : ℝ, m.op W (v j) = t • v j) :
    ∃ e : Fin k ↪ Fin m.n, ∃ u : Fin k → ℝ, ∀ j, |u j| = 1 ∧ v j = u j • m.basis W (e j) := by
  choose e u hu hh using fun j => eigen_label hw (hv.1 j) (he j)
  have hi : Function.Injective e := by
    intro i j hij
    by_contra h
    have ho := hv.inner_eq_zero h
    rw [hh i,hh j,hij,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,(m.basis W).norm_eq_one,one_pow,mul_one] at ho
    have ht := congrArg abs ho
    rw [abs_mul,hu,hu,abs_zero] at ht
    norm_num at ht
  exact ⟨⟨e,hi⟩,u,fun j => ⟨hu j,hh j⟩⟩

def listBox (v : Fin k → Vec n) (y t : Fin k → ℝ) :=
  {X : Col n | ∀ i, |pick (v i) X-y i| ≤ t i}

theorem signed_box (e : Fin k ↪ Fin m.n) (u : Fin k → ℝ) {v : Fin k → Vec m.n}
    (hu : ∀ j, |u j| = 1 ∧ v j = u j • m.basis W (e j)) (y t : Fin k → ℝ) :
    ∃ y' t' : Fin m.n → ℝ, (∀ j, t' (e j) = t j) ∧
      listBox v y t = projBox m W (univ.map e) y' t' := by
  classical
  let y' := Function.extend e (fun i => u i*y i) (fun _ => 0)
  let t' := Function.extend e t (fun _ => 0)
  have ht (i) : t' (e i) = t i := e.injective.extend_apply _ _ _
  have hy (i) : y' (e i) = u i*y i := e.injective.extend_apply _ _ _
  refine ⟨y',t',ht,?_⟩
  ext X
  simp only [listBox,projBox,Set.mem_ofPred_eq,Finset.forall_mem_map,mem_univ,true_implies,ht,hy]
  apply forall_congr'
  intro j
  rw [(hu j).2,pick,pick,real_inner_smul_left]
  have hs : u j^2 = 1 := by rw [← sq_abs,(hu j).1,one_pow]
  rw [show u j*⟪m.basis W (e j),column X⟫-y j =
    u j*(⟪m.basis W (e j),column X⟫-u j*y j) by
      rw [mul_sub,← mul_assoc,← sq,hs,one_mul],abs_mul,(hu j).1,one_mul]
end TwoPoint.Uniform.Fresnel
