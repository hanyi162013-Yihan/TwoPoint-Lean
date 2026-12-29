import TwoPoint.PoleDistance

/-! The full joint law in (2.1), including the deleted diagonal, and
the bottom coordinate of the eigenvector equation. -/
noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace Matrix
namespace TwoPoint
variable {n : ℕ} {B : ℝ} (j : Fin n)

theorem rowIndex_ne (p : squareIdx (keep j) ⊕ Fin (keep j).card) :
    rowIndex j p ≠ (j,j) := by
  cases p with
  | inl p => exact fun h => keep_ne j p.1 (congrArg Prod.fst h)
  | inr i =>
    change (min (idx (keep j) i) j,max (idx (keep j) i) j) ≠ (j,j)
    rcases lt_or_gt_of_ne (keep_ne j i) with h|h
    · rw [min_eq_left h.le]
      exact fun he => h.ne (congrArg Prod.fst he)
    · rw [max_eq_left h.le]
      exact fun he => h.ne' (congrArg Prod.snd he)

def fullIndex : squareIdx (keep j) ⊕ (Unit ⊕ Fin (keep j).card) ↪ Fin n × Fin n where
  toFun := Sum.elim (fun p => rowIndex j (.inl p))
    (Sum.elim (fun _ => (j,j)) (fun i => rowIndex j (.inr i)))
  inj' := by
    rintro (p|(_|i)) (q|(_|k)) h
    · exact congrArg Sum.inl (Sum.inl.inj ((rowIndex j).injective h))
    · exact (rowIndex_ne j (.inl p) h).elim
    · exact (Sum.inl_ne_inr ((rowIndex j).injective h)).elim
    · exact (rowIndex_ne j (.inl q) h.symm).elim
    · rfl
    · exact (rowIndex_ne j (.inr k) h.symm).elim
    · exact (Sum.inr_ne_inl ((rowIndex j).injective h)).elim
    · exact (rowIndex_ne j (.inr i) h).elim
    · exact congrArg Sum.inr (congrArg Sum.inr (Sum.inr.inj ((rowIndex j).injective h)))

namespace Sample
variable (s : Sample B) (k : Fin s.n)
def deletedData (ω : s.Ω) := ((s.deletion k ω).1,ω (k,k),(s.deletion k ω).2)

theorem deletedData_law (hk : 0 < (keep k).card) :
    MeasurePreserving (s.deletedData k) s.μ
      ((s.blockSample hk).μ.prod (s.law.μ.prod (s.law.cols (keep k).card))) := by
  have h := iid_coordinates s.law (fullIndex k)
  have h₁ := measurePreserving_sumPiEquivProdPi
    (fun _ : squareIdx (keep k) ⊕ (Unit ⊕ Fin (keep k).card) => s.law.μ)
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ Fin (keep k).card => s.law.μ)
  have h₃ := (measurePreserving_eval (fun _ : Unit => s.law.μ) ()).prod
    (MeasurePreserving.id (s.law.cols (keep k).card))
  exact ((MeasurePreserving.id (iid s.law (squareIdx (keep k)))).prod (h₃.comp h₂)).comp (h₁.comp h)

theorem deletion_lower (ω : s.Ω) (v : Vec s.n) :
    ⟪column (s.deletion k ω).2,cut (keep k) v⟫ + ω (k,k)*v k = s.op ω v k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial]
  let I := keep k
  change (∑ i, v (idx I i)*s.matrix ω (idx I i) k)+ω (k,k)*v k =
    ∑ l, s.matrix ω k l*v l
  have he : ∀ l, v l*s.matrix ω l k = s.matrix ω k l*v l := by
    intro l
    simp [matrix,mul_comm,min_comm,max_comm]
  simp_rw [he]
  rw [idx_sum I (fun l => s.matrix ω k l*v l)]
  simpa only [I,keep,sum_singleton,matrix,Matrix.of_apply,min_self,max_self] using
    sum_compl_add_sum ({k} : Finset (Fin s.n)) (fun l => s.matrix ω k l*v l)

theorem deleted_bottom (ω : s.Ω) (i : Fin s.n) :
    ⟪column (s.deletion k ω).2,cut (keep k) (s.basis ω i)⟫ + ω (k,k)*s.basis ω i k =
      s.ev ω i*s.basis ω i k := by
  rw [s.deletion_lower k,s.op_basis]
  rfl

theorem op_symmetric (ω : s.Ω) (x y : Vec s.n) : ⟪x,s.op ω y⟫ = ⟪s.op ω x,y⟫ :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (s.hermitian ω)) x y).symm
end Sample
end TwoPoint
