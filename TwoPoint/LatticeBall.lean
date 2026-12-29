import TwoPoint.LatticeWeight

/-! Finite lattice balls at a prescribed root mean square scale. -/
noncomputable section
open Real Finset
namespace TwoPoint
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℝ}

def latticeBall (ι : Type*) [Fintype ι] [DecidableEq ι] (R : ℝ) : Finset (ι → ℤ) :=
  let M := ⌈√(Fintype.card ι*R^2)⌉
  (Fintype.piFinset (fun _ : ι => Icc (-M) M)).filter
    (fun z => ∑ i, (z i:ℝ)^2 ≤ Fintype.card ι*R^2)

theorem mem_latticeBall (z : ι → ℤ) :
    z ∈ latticeBall ι R ↔ ∑ i, (z i:ℝ)^2 ≤ Fintype.card ι*R^2 := by
  unfold latticeBall
  rw [mem_filter]
  refine ⟨And.right,fun h => ⟨Fintype.mem_piFinset.mpr fun i => ?_,h⟩⟩
  have ht := (single_le_sum (f := fun j => (z j:ℝ)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  have hh := (Real.sqrt_le_sqrt ht).trans (Int.le_ceil _)
  rw [Real.sqrt_sq_eq_abs,abs_le] at hh
  rw [mem_Icc]
  exact_mod_cast hh

theorem latticeBall_card (ι : Type*) [Fintype ι] [DecidableEq ι] (hR : 0 < R) :
    ((latticeBall ι R).card:ℝ) ≤ (exp 1*(2*(1+R)))^Fintype.card ι :=
  lattice_count _ hR fun z hz => (mem_latticeBall z).mp hz

end TwoPoint
