import TwoPoint.LatticeBall
import TwoPoint.FramePerturbation

/-! A deterministic finite set of matrices for testing small singular
directions. The construction depends on the dimensions and the mesh,
and is independent of the random rectangle. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Rounding
variable {n k : ℕ} {η h : ℝ}

def grid (h : ℝ) (p : GridIndex n k → ℤ) (i : Fin n) : Vec k :=
  column (fun j => h*(p (i,j):ℝ))

def gridCost (η : ℝ) := exp 1*(2*(1+2/η))

open Classical in
def gridTests (n k : ℕ) (η : ℝ) :=
  ((latticeBall (GridIndex n k) (2/η)).image (grid (η/√(n:ℝ)))).filter TestRows

open Classical in
theorem gridTests_valid {U : Fin n → Vec k} (hU : U ∈ gridTests n k η) : TestRows U :=
  (mem_filter.mp hU).2

theorem gridTests_card (n k : ℕ) (hη : 0 < η) :
    ((gridTests n k η).card:ℝ) ≤ gridCost η^(n*k) := by
  classical
  unfold gridTests
  apply (Nat.cast_le.mpr ((card_filter_le _ _).trans card_image_le)).trans
  simpa only [GridIndex,Fintype.card_prod,Fintype.card_fin,gridCost] using
    latticeBall_card (GridIndex n k) (by positivity : 0 < 2/η)

theorem grid_energy (p : GridIndex n k → ℤ) (h : ℝ) :
    energy (grid h p) = h^2*∑ q, (p q:ℝ)^2 := by
  unfold energy
  simp_rw [← coord_energy]
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_pow h (p (i,j):ℝ) 2

theorem grid_mem (p : GridIndex n k → ℤ) (hn : 0 < n) (hη : 0 < η)
    (hU : TestRows (grid (η/√(n:ℝ)) p)) (he : energy (grid (η/√(n:ℝ)) p) ≤ 4*k) :
    grid (η/√(n:ℝ)) p ∈ gridTests n k η := by
  classical
  refine mem_filter.mpr ⟨mem_image.mpr ⟨p,(mem_latticeBall p).mpr ?_,rfl⟩,hU⟩
  rw [grid_energy] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (η/√(n:ℝ))^2)
  apply he.trans_eq
  simp only [GridIndex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,div_pow,
    sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  ring

def coordinates (h : ℝ) (V : Fin n → Vec k) (q : GridIndex n k) := V q.1 q.2 / h

theorem grid_eq (V : Fin n → Vec k) (hh : 0 < h) (b : GridIndex n k → Bool) :
    grid h (fun q => edge (coordinates h V q) (b q)) = V + h • noise (coordinates h V) b := by
  funext i
  ext j
  change h*↑(edge (coordinates h V (i,j)) (b (i,j))) =
    V i j + h*diff (coordinates h V (i,j)) (b (i,j))
  unfold diff
  rw [mul_sub,show h*coordinates h V (i,j) = V i j from mul_div_cancel₀ _ hh.ne']
  ring

theorem noise_energy (z : GridIndex n k → ℝ) (b : GridIndex n k → Bool) :
    energy (noise z b) ≤ (n:ℝ)*k := by
  unfold energy
  simp_rw [← coord_energy]
  have hu (i : Fin n) (j : Fin k) : (noise z b i j)^2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (diff_abs _ _) 2).trans_eq (one_pow _)
  simpa using sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hu i j

end TwoPoint.Rounding
