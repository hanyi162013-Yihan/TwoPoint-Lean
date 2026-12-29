import TwoPoint.MinorBound

/-! Delete one index without assuming an abstract block law. Both the
independence assertion and the upper block equation use the original
upper-triangle sampling map. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {B : ℝ} {n : ℕ} (j : Fin n)

def keep := ({j} : Finset (Fin n))ᶜ
theorem keep_card : (keep j).card = n-1 := by rw [keep,card_compl,Fintype.card_fin,card_singleton]
theorem keep_ne (i : Fin (keep j).card) : idx (keep j) i ≠ j := by
  simpa [keep] using idx_mem (keep j) i

def rowIndex : squareIdx (keep j) ⊕ Fin (keep j).card ↪ Fin n × Fin n :=
  let e : squareIdx (keep j) ⊕ Fin (keep j).card ↪
      ((keep j) × (keep j)) ⊕ ((keep j) × ↥(keep j)ᶜ) :=
    { toFun := Sum.elim
        (fun p => Sum.inl (⟨idx (keep j) p.1,idx_mem _ _⟩,⟨idx (keep j) p.2,idx_mem _ _⟩))
        (fun i => Sum.inr (⟨idx (keep j) i,idx_mem _ _⟩,⟨j,by simp [keep]⟩))
      inj' := by
        rintro (p|i) (q|k) h
        · exact congrArg Sum.inl (Prod.ext
            ((idx (keep j)).injective (congrArg (fun z => z.1.val) (Sum.inl.inj h)))
            ((idx (keep j)).injective (congrArg (fun z => z.2.val) (Sum.inl.inj h))))
        · contradiction
        · contradiction
        · exact congrArg Sum.inr ((idx (keep j)).injective
            (congrArg (fun z => z.1.val) (Sum.inr.inj h))) }
  e.trans (sectionIndex (keep j))

theorem keep_energy (v : Vec n) :
    ‖cut (keep j) v‖^2 + (v j)^2 = ‖v‖^2 := by
  rw [cut_sq,keep,← coord_energy]
  simpa using sum_compl_add_sum ({j} : Finset (Fin n)) (fun i => (v i)^2)

namespace Sample
variable (s : Sample B) (k : Fin s.n)
def deletion (ω : s.Ω) :=
  (s.restrictEntries (idx (keep k)) ω,fun i => s.matrix ω (idx (keep k) i) k)

theorem deletion_law (hk : 0 < (keep k).card) :
    MeasurePreserving (s.deletion k) s.μ
      ((s.blockSample hk).μ.prod (iid s.law (Fin (keep k).card))) := by
  have h := iid_coordinates s.law (rowIndex k)
  have h' := measurePreserving_sumPiEquivProdPi
    (fun _ : squareIdx (keep k) ⊕ Fin (keep k).card => s.law.μ)
  exact h'.comp h

theorem deletion_eq (hk : 0 < (keep k).card) (ω : s.Ω) (v : Vec s.n) :
    cut (keep k) (s.op ω v) =
      (show Vec (keep k).card from (s.blockSample hk).op (s.deletion k ω).1 (cut (keep k) v)) +
      v k • WithLp.toLp 2 (s.deletion k ω).2 := by
  let I := keep k
  ext i
  change (∑ l, s.matrix ω (idx I i) l * v l) =
    (∑ l, (s.blockSample hk).matrix (s.restrictEntries (idx I) ω) i l * v (idx I l)) +
    v k * s.matrix ω (idx I i) k
  rw [← s.block_eq hk]
  change _ = (∑ l, s.matrix ω (idx I i) (idx I l) * v (idx I l)) + _
  rw [idx_sum I (fun l => s.matrix ω (idx I i) l * v l),mul_comm (v k)]
  simpa [I,keep] using (sum_compl_add_sum ({k} : Finset (Fin s.n))
    (fun l => s.matrix ω (idx I i) l*v l)).symm

theorem deleted_basis (hk : 0 < (keep k).card) (ω : s.Ω) (i : Fin s.n) :
    (show Vec (keep k).card from (s.blockSample hk).op (s.deletion k ω).1 (cut (keep k) (s.basis ω i))) +
      (s.basis ω i) k • WithLp.toLp 2 (s.deletion k ω).2 =
      s.ev ω i • cut (keep k) (s.basis ω i) := by
  rw [← s.deletion_eq k hk,s.op_basis,map_smul]
end Sample
end TwoPoint
