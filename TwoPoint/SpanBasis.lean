import TwoPoint.SplitFrame
import TwoPoint.SmallScales

/-! Choosing an orthonormal frame with a prescribed first column in
the actual dimension of a solution span. -/
noncomputable section
open Real Finset Submodule
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n r : ℕ} {L : Submodule ℝ (Vec n)} {δ η : ℝ}

def basisRows (e : OrthonormalBasis (Fin r) ℝ L) : Fin n → Vec r :=
  fun i => column (fun j => (e j : Vec n) i)

theorem basis_column (e : OrthonormalBasis (Fin r) ℝ L) (j : Fin r) :
    frameColumn (basisRows e) j = (e j : Vec n) := rfl

theorem basis_project (e : OrthonormalBasis (Fin r) ℝ L) (v : Vec r) (i : Fin n) :
    ⟪basisRows e i,v⟫ = (e.repr.symm v : Vec n) i := by
  rw [← e.sum_repr_symm,Submodule.coe_sum,← axis_inner,inner_sum,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial,Submodule.coe_smul_of_tower,
    real_inner_smul_right,axis_inner]
  rfl

theorem basis_isFrame (e : OrthonormalBasis (Fin r) ℝ L) : IsFrame (basisRows e) := by
  intro v
  simp_rw [basis_project,coord_energy]
  exact congrArg (fun x : ℝ => x^2) (e.repr.symm.norm_map v)

theorem basis_spread (e : OrthonormalBasis (Fin r) ℝ L) (hη : 0 < η)
    (h : ∀ x ∈ L, ‖x‖ = 1 → ∀ S : Finset (Fin n), (S.card:ℝ) ≤ δ*n → η ≤ ‖cut Sᶜ x‖) :
    FrameSpread δ η (basisRows e) := by
  intro u hu S hS
  have hn : ‖(e.repr.symm u : Vec n)‖ = 1 := (e.repr.symm.norm_map u).trans hu
  have hh := pow_le_pow_left₀ hη.le (h _ (e.repr.symm u).property hn S hS) 2
  rw [cut_sq] at hh
  simp_rw [basis_project]
  exact hh

theorem first_basis {v : Vec n} (hv : v ∈ L) (hu : ‖v‖ = 1)
    (hr : Module.finrank ℝ L = r) (hp : 0 < r) :
    ∃ e : OrthonormalBasis (Fin r) ℝ L, frameColumn (basisRows e) ⟨0,hp⟩ = v := by
  let i : Fin r := ⟨0,hp⟩
  let x : L := ⟨v,hv⟩
  let f := fun _ : Fin r => x
  have h : Orthonormal ℝ (({i} : Set (Fin r)).domRestrict f) := by
    apply orthonormal_iff_ite.mpr
    intro a b
    have he : a = b := Subtype.ext ((show a.val = i from a.property).trans
      (show b.val = i from b.property).symm)
    rw [ite_eq_left he]
    change ⟪x,x⟫ = 1
    rw [real_inner_self_eq_norm_sq,show ‖x‖ = 1 from hu,one_pow]
  obtain ⟨e,he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (hr.trans (Fintype.card_fin r).symm) h
  refine ⟨e,?_⟩
  rw [basis_column,he i (Set.mem_singleton _)]

theorem pair_dimension {x y : Vec n} (hx : ‖x‖ = 1) :
    let S := span ℝ ({x,y} : Set (Vec n))
    0 < Module.finrank ℝ S ∧ Module.finrank ℝ S ≤ 2 := by
  classical
  intro S
  constructor
  · apply (Module.finrank_pos_iff_of_free _ _).mpr
    let z : S := ⟨x,subset_span (by simp)⟩
    exact ⟨z,0,fun hz => (norm_ne_zero_iff.mp (by rw [show ‖z‖ = 1 from hx]; norm_num)) hz⟩
  · apply (finrank_span_le_card ({x,y} : Set (Vec n))).trans
    by_cases h : x = y <;> simp [h]
end TwoPoint
