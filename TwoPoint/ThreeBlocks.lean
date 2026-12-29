import TwoPoint.Cut

/-! Exact product law of the two diagonal blocks and the intervening
rectangle. The diagonal blocks use redundant unused coordinates. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B : ℝ} {n : ℕ} (I : Finset (Fin n))

abbrev squareIdx (J : Finset (Fin n)) := Fin J.card × Fin J.card
abbrev rectIdx := Fin I.card × Fin Iᶜ.card

def squareIn (J : Finset (Fin n)) (p : squareIdx J) := (idx J p.1,idx J p.2)
def rectIn (p : rectIdx I) := (min (idx I p.1) (idx Iᶜ p.2),max (idx I p.1) (idx Iᶜ p.2))

theorem sq_inj (J : Finset (Fin n)) : Function.Injective (squareIn J) :=
  fun _ _ h => Prod.ext ((idx J).injective (congrArg Prod.fst h))
    ((idx J).injective (congrArg Prod.snd h))

theorem idx_ne (i : Fin I.card) (j : Fin Iᶜ.card) : idx I i ≠ idx Iᶜ j :=
  fun h => (mem_compl.mp (idx_mem Iᶜ j)) (h ▸ idx_mem I i)

theorem rect_inj : Function.Injective (rectIn I) := by
  let a : Fin I.card → I := fun i => ⟨idx I i,idx_mem _ _⟩
  let b : Fin Iᶜ.card → ↥Iᶜ := fun i => ⟨idx Iᶜ i,idx_mem _ _⟩
  intro p q h
  have he : (a p.1,b p.2) = (a q.1,b q.2) := cross_injective I h
  exact Prod.ext ((idx I).injective (congrArg (fun z => z.1.val) he))
    ((idx Iᶜ).injective (congrArg (fun z => z.2.val) he))

theorem rect_other (p : rectIdx I) (q : squareIdx I) (r : squareIdx Iᶜ) :
    rectIn I p ≠ squareIn I q ∧ rectIn I p ≠ squareIn Iᶜ r := by
  unfold rectIn squareIn
  rcases le_total (idx I p.1) (idx Iᶜ p.2) with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact ⟨fun he => idx_ne I q.2 p.2 (congrArg Prod.snd he.symm),
      fun he => idx_ne I p.1 r.1 (congrArg Prod.fst he)⟩
  · rw [min_eq_right h,max_eq_left h]
    exact ⟨fun he => idx_ne I q.1 p.2 (congrArg Prod.fst he.symm),
      fun he => idx_ne I p.1 r.2 (congrArg Prod.snd he)⟩

def threeIn : ((squareIdx Iᶜ ⊕ rectIdx I) ⊕ squareIdx I) ↪ Fin n × Fin n where
  toFun := Sum.elim (Sum.elim (squareIn Iᶜ) (rectIn I)) (squareIn I)
  inj' := by
    rintro ((p|p)|p) ((q|q)|q) h
    · exact congrArg Sum.inl (congrArg Sum.inl (sq_inj Iᶜ h))
    · exact (rect_other I q (q.1,q.1) p).2 h.symm |>.elim
    · exact (idx_ne I q.1 p.1 (congrArg Prod.fst h.symm)).elim
    · exact (rect_other I p (p.1,p.1) q).2 h |>.elim
    · exact congrArg Sum.inl (congrArg Sum.inr (rect_inj I h))
    · exact (rect_other I p q (p.2,p.2)).1 h |>.elim
    · exact (idx_ne I p.1 q.1 (congrArg Prod.fst h)).elim
    · exact (rect_other I q p (q.2,q.2)).1 h.symm |>.elim
    · exact congrArg Sum.inr (sq_inj I h)

namespace Sample
variable (s : Sample B) (J : Finset (Fin s.n))

theorem rect_law :
    MeasurePreserving (s.rect J) s.μ (rows s.law (Fin J.card) (Fin Jᶜ.card)) := by
  exact (row_curry s.law).comp (iid_coordinates s.law ⟨rectIn J,rect_inj J⟩)

abbrev exposedLaw := (iid s.law (squareIdx Jᶜ)).prod (rows s.law (Fin J.card) (Fin Jᶜ.card))

def expose (ω : s.Ω) :=
  ((s.restrictEntries (idx Jᶜ) ω,s.rect J ω),s.restrictEntries (idx J) ω)

theorem expose_law : MeasurePreserving (s.expose J) s.μ
    ((s.exposedLaw J).prod (iid s.law (squareIdx J))) := by
  have h₀ := iid_coordinates s.law (threeIn J)
  have h₁ := measurePreserving_sumPiEquivProdPi
    (fun _ : (squareIdx Jᶜ ⊕ rectIdx J) ⊕ squareIdx J => s.law.μ)
  have h₂ := measurePreserving_sumPiEquivProdPi
    (fun _ : squareIdx Jᶜ ⊕ rectIdx J => s.law.μ)
  have h₃ := (MeasurePreserving.id (iid s.law (squareIdx Jᶜ))).prod
    (row_curry (κ := Fin J.card) (ι := Fin Jᶜ.card) s.law)
  exact ((h₃.comp h₂).prod (MeasurePreserving.id (iid s.law (squareIdx J)))).comp (h₁.comp h₀)
end Sample
end TwoPoint
