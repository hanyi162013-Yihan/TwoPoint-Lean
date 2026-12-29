import TwoPoint.Model

/-! The absolute eigenvalue list and Mathlib's singular values agree
up to a permutation. The permutation is essential at repeated values.
We also justify the use of arbitrary pairs in the gap event. -/
noncomputable section
open LinearMap Finset
namespace TwoPoint

theorem match_lists {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (h : univ.val.map f = univ.val.map g) :
    ∃ e : Equiv.Perm ι, ∀ i, g (e i) = f i := by
  have he : ∀ c, Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := by
    intro c
    have hh := congrArg (Multiset.count c) h
    rw [Multiset.count_map,Multiset.count_map] at hh
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [eq_comm (a := c),Finset.card,Finset.filter_val] using hh
  let e := fun c => Fintype.equivOfCardEq (he c)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

theorem symmetric_singular {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) :
    ∃ e : Equiv.Perm (Fin n), ∀ i : Fin n, T.singularValues (e i) = |hT.eigenvalues hn i| := by
  have hchar : (adjoint T ∘ₗ T).charpoly.roots =
      univ.val.map (fun i => (hT.eigenvalues hn i)^2) := by
    let b := (hT.eigenvectorBasis hn).toBasis
    rw [← charpoly_toMatrix _ b,toMatrix_comp b b b,hT.adjoint_eq]
    unfold b
    rw [hT.toMatrix_eigenvectorBasis hn,Matrix.diagonal_mul_diagonal,
      Matrix.charpoly_diagonal,Polynomial.roots_prod _ _ (by
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _))]
    simp [sq, -map_mul]
  rw [T.isSymmetric_adjoint_comp_self.roots_charpoly_eq_eigenvalues hn] at hchar
  have hm : univ.val.map (fun i => (hT.eigenvalues hn i)^2) =
      univ.val.map (T.isSymmetric_adjoint_comp_self.eigenvalues hn) := by
    simpa [Function.comp_def] using hchar.symm
  obtain ⟨e,he⟩ := match_lists _ _ hm
  exact ⟨e,fun i => by rw [T.singularValues_fin hn, he, Real.sqrt_sq_eq_abs]⟩

variable {B : ℝ}

namespace Sample
variable (s : Sample B)
abbrev Index := Fin (Fintype.card (Fin s.n))
def sv (ω : s.Ω) (i : s.Index) :=
  Real.sqrt s.N * (s.matrix ω).toEuclideanLin.singularValues i

theorem sv_antitone (ω : s.Ω) : Antitone (s.sv ω) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left ((s.matrix ω).toEuclideanLin.singularValues_antitone
    (show i.val ≤ j.val from hij)) (Real.sqrt_nonneg _)

theorem singular_match (ω : s.Ω) :
    ∃ e : Fin s.n ≃ s.Index, ∀ i, s.sv ω (e i) = |s.eig ω i| := by
  let h := Matrix.isSymmetric_toEuclideanLin_iff.mpr (s.hermitian ω)
  obtain ⟨e,he⟩ := symmetric_singular h finrank_euclideanSpace
  let f : s.Index ≃ Fin s.n := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨f.symm.trans e,fun i => ?_⟩
  unfold sv eig
  rw [Equiv.trans_apply,he,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  rfl

def ordered (ω : s.Ω) (i : s.Index) :=
  Real.sqrt s.N * (s.hermitian ω).eigenvalues₀ i

theorem ordered_antitone (ω : s.Ω) : Antitone (s.ordered ω) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left ((s.hermitian ω).eigenvalues₀_antitone hij)
    (Real.sqrt_nonneg _)

theorem ordered_match (ω : s.Ω) :
    ∃ e : Fin s.n ≃ s.Index, ∀ i, s.ordered ω (e i) = s.eig ω i :=
  ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm,fun _ => rfl⟩
end Sample

theorem adjacent_pair {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f)
    {J : Set ℝ} (hJ : Set.OrdConnected J) {t : ℝ} {i j : Fin n}
    (hij : i ≠ j) (hi : f i ∈ J) (hj : f j ∈ J) (h : |f i - f j| ≤ t) :
    ∃ k l : Fin n, k.val+1 = l.val ∧ f k ∈ J ∧ f l ∈ J ∧ f k - f l ≤ t := by
  suffices ∀ a b : Fin n, a < b → f a ∈ J → f b ∈ J → |f a-f b| ≤ t →
      ∃ k l : Fin n, k.val+1 = l.val ∧ f k ∈ J ∧ f l ∈ J ∧ f k - f l ≤ t by
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact this i j h' hi hj h
    · exact this j i h' hj hi (by rwa [abs_sub_comm])
  intro a b hab ha hb ht
  let l : Fin n := ⟨a.val+1,by omega⟩
  have hal : a ≤ l := Nat.le_succ _
  have hlb : l ≤ b := Nat.succ_le_of_lt (Fin.val_fin_lt.mpr hab)
  have hm := hJ.out hb ha (show f l ∈ Set.Icc (f b) (f a) from ⟨hf hlb,hf hal⟩)
  exact ⟨a,l,rfl,ha,hm,by linarith [hf hlb,le_abs_self (f a-f b)]⟩

theorem gap_iff_consecutive (s : Sample B) (ω : s.Ω) {J : Set ℝ}
    (hJ : Set.OrdConnected J) (ε : ℝ) :
    ω ∈ s.gap J ε ↔ ∃ i j : s.Index, i.val+1 = j.val ∧ s.sv ω i ∈ J ∧ s.sv ω j ∈ J ∧
      s.sv ω i - s.sv ω j ≤ ε/s.N := by
  obtain ⟨e,he⟩ := s.singular_match ω
  constructor
  · rintro ⟨i,j,hij,hi,hj,h⟩
    exact adjacent_pair (s.sv_antitone ω) hJ (e.injective.ne hij)
      (by rwa [he]) (by rwa [he]) (by rwa [he,he])
  · rintro ⟨i,j,hij,hi,hj,h⟩
    obtain ⟨k,rfl⟩ := e.surjective i
    obtain ⟨l,rfl⟩ := e.surjective j
    have hkl : e k < e l := Fin.val_fin_lt.mp (by omega)
    have ha := s.sv_antitone ω hkl.le
    refine ⟨k,l,fun hk => hkl.ne (congrArg e hk),by rwa [← he],by rwa [← he],?_⟩
    rwa [← he,← he,abs_of_nonneg (sub_nonneg.mpr ha)]

end TwoPoint
