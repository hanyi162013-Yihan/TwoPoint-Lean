import TwoPoint.Original

/-! The shift event in §1, expressed both by the last singular value of the
shifted operator and by the distance to the real spectrum. -/
noncomputable section
open Real LinearMap Finset
namespace TwoPoint

theorem shifted_singular {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) (a : ℝ) :
    ∃ e : Equiv.Perm (Fin n), ∀ i : Fin n,
    (T - a • LinearMap.id).singularValues (e i) = |hT.eigenvalues hn i - a| := by
  have hS := hT.sub (LinearMap.IsSymmetric.smul (c := a) (by simp) .id)
  have hm : univ.val.map (fun i => hT.eigenvalues hn i - a) =
      univ.val.map (hS.eigenvalues hn) := by
    let b := (hT.eigenvectorBasis hn).toBasis
    have hs : (T - a • LinearMap.id).charpoly.roots = univ.val.map (hS.eigenvalues hn) := by
      simpa [Function.comp_def] using hS.roots_charpoly_eq_eigenvalues hn
    rw [← hs,← charpoly_toMatrix _ b,map_sub,map_smul,
      toMatrix_id,← Matrix.diagonal_one,← Matrix.diagonal_smul]
    unfold b
    rw [hT.toMatrix_eigenvectorBasis hn,Matrix.diagonal_sub,Matrix.charpoly_diagonal,
      Polynomial.roots_prod _ _ (by exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _))]
    simp [-map_sub]
  obtain ⟨e,he⟩ := match_lists _ _ hm
  obtain ⟨f,hf⟩ := symmetric_singular hS hn
  exact ⟨e.trans f,fun i => by rw [Equiv.trans_apply,hf,he]⟩

namespace Paper
variable {B : ℝ} (s : Sample B)

/-- The singular values are indexed from zero. -/
def least (ω : s.Ω) (a : ℝ) : ℝ :=
  ((s.matrix ω).toEuclideanLin - a • LinearMap.id).singularValues (s.n-1)

def d (ω : s.Ω) (a : ℝ) : ℝ := √s.N * least s ω a

theorem least_isMin (ω : s.Ω) (a : ℝ) :
    (∃ i, |eigen s ω i - a| = least s ω a) ∧ ∀ i, least s ω a ≤ |eigen s ω i - a| := by
  have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr (s.hermitian ω)
  obtain ⟨e,he⟩ := shifted_singular h finrank_euclideanSpace a
  let f : Fin s.n ≃ s.Index := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have hh (i : Fin s.n) :
      ((s.matrix ω).toEuclideanLin - a • LinearMap.id).singularValues (e (f i)) =
        |eigen s ω i - a| := he (f i)
  have hn : 0 < s.n := s.pos
  let j : s.Index := ⟨s.n - 1,by rw [Fintype.card_fin]; omega⟩
  constructor
  · obtain ⟨i,hi⟩ := (f.trans e).surjective j
    exact ⟨i,by rw [← hh,← Equiv.trans_apply,hi]; rfl⟩
  · intro i
    rw [← hh]
    apply LinearMap.singularValues_antitone
    have hi := (e (f i)).isLt
    have heq := Fintype.card_fin s.n
    omega

theorem least_eq_infDist (ω : s.Ω) (a : ℝ) :
    least s ω a = Metric.infDist a (spectrum ℝ (s.matrix ω)) := by
  rw [(s.hermitian ω).spectrum_real_eq_range_eigenvalues]
  obtain ⟨⟨i,hi⟩,h⟩ := least_isMin s ω a
  apply le_antisymm
  · apply (Metric.le_infDist (s := Set.range (s.hermitian ω).eigenvalues) ⟨_,i,rfl⟩).mpr
    rintro _ ⟨j,rfl⟩
    rw [Real.dist_eq,abs_sub_comm]
    exact h j
  · rw [← hi,abs_sub_comm,← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem ⟨i,rfl⟩

theorem atShift_eq_d (a t : ℝ) : atShift s a t = {ω | d s ω a ≤ t} := by
  ext ω
  obtain ⟨⟨i,hi⟩,h⟩ := least_isMin s ω a
  constructor
  · rintro ⟨j,hj⟩
    exact (mul_le_mul_of_nonneg_left (h j) (sqrt_nonneg _)).trans hj
  · intro ht
    exact ⟨i,by rw [hi]; exact ht⟩

end Paper
end TwoPoint
