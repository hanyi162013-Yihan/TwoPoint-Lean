import TwoPoint.LightBlock

/-! A principal block and its off-diagonal rectangle as maps of Euclidean
spaces. The sorted inclusion gives an exact rectangular decomposition. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B : ℝ} {n : ℕ}

def idx (I : Finset (Fin n)) := I.orderEmbOfFin (k := I.card) rfl

theorem idx_mem (I : Finset (Fin n)) (i : Fin I.card) : idx I i ∈ I :=
  I.orderEmbOfFin_mem rfl i

theorem idx_sum (I : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ i, f (idx I i) = ∑ i ∈ I, f i := by
  refine sum_bij (fun i _ => idx I i) (fun i _ => idx_mem _ i)
    (fun _ _ _ _ h => (idx I).injective h) ?_ (fun _ _ => rfl)
  intro i hi
  have hr : i ∈ Set.range (idx I) := by rw [idx,range_orderEmbOfFin]; exact hi
  obtain ⟨j,hj⟩ := hr
  exact ⟨j,mem_univ _,hj⟩

def cut (I : Finset (Fin n)) : Vec n →ₗ[ℝ] Vec I.card where
  toFun x := WithLp.toLp 2 (fun i => x (idx I i))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem cut_apply (I : Finset (Fin n)) (x : Vec n) (i : Fin I.card) :
    cut I x i = x (idx I i) := rfl

theorem cut_sq (I : Finset (Fin n)) (x : Vec n) :
    ‖cut I x‖^2 = ∑ i ∈ I, (x i)^2 := by
  rw [← coord_energy,← idx_sum I]
  rfl

theorem cut_le (I : Finset (Fin n)) (x : Vec n) : ‖cut I x‖ ≤ ‖x‖ := by
  have h : ‖cut I x‖^2 ≤ ‖x‖^2 := by
    rw [cut_sq,← coord_energy]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  exact le_of_sq_le_sq h (norm_nonneg _)

theorem cut_compl (I : Finset (Fin n)) (x : Vec n) :
    ‖cut I x‖^2 + ‖cut Iᶜ x‖^2 = ‖x‖^2 := by
  rw [cut_sq,cut_sq,add_comm,sum_compl_add_sum,coord_energy]

namespace Sample
variable (s : Sample B) (I : Finset (Fin s.n))

def rect (ω : s.Ω) (i : Fin I.card) (j : Fin Iᶜ.card) :=
  s.matrix ω (idx I i) (idx Iᶜ j)

def diagOp (ω : s.Ω) := s.blockOp (idx I) ω

theorem cut_normalized (ω : s.Ω) (w : Vec s.n) :
    cut I (s.normalized ω w) =
      s.diagOp I ω (cut I w) + scaledBlock s.N (s.rect I ω) (cut Iᶜ w) := by
  ext i
  change (√s.N)⁻¹*(∑ j, s.matrix ω (idx I i) j*w j) =
    (√s.N)⁻¹*(∑ j, s.matrix ω (idx I i) (idx I j)*w (idx I j)) +
    (√s.N)⁻¹*(∑ j, s.matrix ω (idx I i) (idx Iᶜ j)*w (idx Iᶜ j))
  rw [idx_sum I (fun j => s.matrix ω (idx I i) j*w j),
    idx_sum Iᶜ (fun j => s.matrix ω (idx I i) j*w j),
    ← mul_add,add_comm,sum_compl_add_sum]

theorem diagOp_eq (hk : 0 < I.card) (ω : s.Ω) :
    s.diagOp I ω = (scaledBlock s.N ((s.blockSample hk).matrix
      (s.restrictEntries (idx I) ω))).toContinuousLinearMap := by
  unfold diagOp blockOp
  rw [s.block_eq hk]
  rfl

end Sample
end TwoPoint
