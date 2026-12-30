import TwoPoint.ShortSpan
import TwoPoint.FrequencyEllipses
/-! Generators for the column sum and the selected eigenvectors. -/
noncomputable section
open Real Finset Filter
open scoped RealInnerProductSpace Topology
namespace TwoPoint.Uniform
variable {B N K x y h : ℝ} {n q r : ℕ} {H : Operator n} {u v w : Vec n}

theorem closed_add (hu : u ∈ closure (generated H w K q))
    (hv : v ∈ closure (generated H w K r)) :
    u+v ∈ closure (generated H w K (q+r)) := by
  have he : IsClosed {p : Vec n × Vec n | p.1+p.2 ∈ closure (generated H w K (q+r))} :=
    isClosed_closure.preimage (continuous_fst.add continuous_snd)
  have hs : generated H w K q ×ˢ generated H w K r ⊆
      {p : Vec n × Vec n | p.1+p.2 ∈ closure (generated H w K (q+r))} :=
    fun _ hp => subset_closure (short_add hp.1 hp.2)
  have h := closure_minimal hs he
  rw [closure_prod_eq] at h
  exact h (show (u,v) ∈ _ from ⟨hu,hv⟩)

theorem sum_generated (A : Finset (Fin n)) (f : Fin n → Vec n)
    (hf : ∀ i ∈ A, Summand H w K (f i)) :
    (∑ i ∈ A, f i) ∈ generated H w K A.card := by
  let e := A.equivFin.symm
  refine ⟨fun i => f (e i),fun i => hf _ (e i).property,?_⟩
  exact (Fintype.sum_equiv e _ (fun i => f i) (fun _ => rfl)).trans (sum_finset_coe f A)

variable (m : Sample B) (W : m.Ω)

theorem basis_summand (ho : ‖m.op W‖ ≤ K*√m.N) (w : Vec m.n) (i : Fin m.n) :
    Summand (m.normalized W) w K (m.basis W i) := by
  have hn := sqrt_pos.mpr m.positive
  refine ⟨m.ev W i/√m.N,0,?_,?_⟩
  · rw [abs_div,abs_of_pos hn,div_le_iff₀ hn]
    exact (eigenvalue_le_norm m W i).trans ho
  rw [zero_smul,add_zero,m.basis_eigen,inv_mul_eq_div]

def clear (N z : ℝ) := ∀ i, z-√N*m.ev W i ≠ 0

theorem away_clear (hh : 0 < h) (hx : away m W N x h) : clear m W N x :=
  fun i => abs_pos.mp (hh.trans_le (hx i))

theorem resolvent_summand (hN : 0 < N) (hx : clear m W N x)
    (hk : |x| ≤ K*(√m.N*√N)) (w : Vec m.n) :
    Summand (m.normalized W) w K (inverseAt m W N x w) := by
  have hm := sqrt_pos.mpr m.positive
  have hn := sqrt_pos.mpr hN
  refine ⟨x/(√m.N*√N),-1/(√m.N*√N),?_,?_⟩
  · rwa [abs_div,abs_of_pos (mul_pos hm hn),div_le_iff₀ (mul_pos hm hn)]
  apply basis_ext (m.basis W)
  intro i
  change ⟪m.basis W i,(√m.N)⁻¹ • m.op W (inverseAt m W N x w)⟫ = _
  rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    m.op_inner,inverseAt,multiplier_inner]
  have hi := hx i
  field_simp
  linear_combination -⟪m.basis W i,w⟫ * (mul_inv_cancel₀ hi)
end TwoPoint.Uniform
