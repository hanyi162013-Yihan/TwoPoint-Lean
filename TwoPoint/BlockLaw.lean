import TwoPoint.Rows

/-! Splitting the symmetric matrix into independent blocks. The
off-diagonal rectangle uses the upper-triangular coordinate in either
orientation. The diagonal block reuses no coordinate from that rectangle. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B : ℝ} {n : ℕ}

theorem product_probability {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (X × Y)} (hs : MeasurableSet S) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x, ν.real (Prod.mk x ⁻¹' S) ≤ C) : (μ.prod ν).real S ≤ C := by
  apply ENNReal.toReal_le_of_le_ofReal hc
  rw [Measure.prod_apply hs]
  apply le_trans (b := ∫⁻ _ : X, ENNReal.ofReal C ∂μ)
  · exact lintegral_mono fun x =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr (h x)
  · simp

theorem choose_half (u : Fin n → ℝ) (hn : 2 ≤ n) :
    ∃ I : Finset (Fin n), n ≤ 3*I.card ∧
      (∑ i, (u i)^2) ≤ 2*∑ i ∈ Iᶜ, (u i)^2 := by
  obtain ⟨I,_,hI⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := n/2) (by simp; omega)
  have hc := card_compl I
  rw [Fintype.card_fin] at hc
  have ht := sum_compl_add_sum I (fun i => (u i)^2)
  rcases le_total (∑ i ∈ I, (u i)^2) (∑ i ∈ Iᶜ, (u i)^2) with h|h
  · exact ⟨I,by omega,by linarith⟩
  · exact ⟨Iᶜ,by omega,by rw [compl_compl]; linarith⟩

def crossIndex (I : Finset (Fin n)) (p : I × ↥Iᶜ) : Fin n × Fin n :=
  (min p.1.val p.2.val,max p.1.val p.2.val)

theorem outside_ne (I : Finset (Fin n)) (i : I) (j : ↥Iᶜ) : i.val ≠ j.val :=
  fun h => (mem_compl.mp j.property) (h ▸ i.property)

theorem cross_injective (I : Finset (Fin n)) : Function.Injective (crossIndex I) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have hne := outside_ne I i l
  simp only [crossIndex,Prod.mk.injEq] at h
  obtain ⟨h₁,h₂⟩ := h
  apply Prod.ext <;> apply Subtype.ext <;> dsimp <;>
    simp only [min_def,max_def] at h₁ h₂ <;> split_ifs at h₁ h₂ <;> omega

def sectionIndex (I : Finset (Fin n)) : ((I × I) ⊕ (I × ↥Iᶜ)) ↪ Fin n × Fin n where
  toFun := Sum.elim (fun p => (p.1.val,p.2.val)) (crossIndex I)
  inj' := by
    have hd : ∀ (i k j : I) (l : ↥Iᶜ), (i.val,k.val) ≠ crossIndex I (j,l) := by
      intro i k j l h
      simp only [crossIndex,Prod.mk.injEq] at h
      have hi := outside_ne I i l
      have hk := outside_ne I k l
      simp only [min_def,max_def] at h
      split_ifs at h <;> omega
    rintro (⟨i,k⟩|⟨i,k⟩) (⟨j,l⟩|⟨j,l⟩) h
    · simp only [Sum.elim_inl,Prod.mk.injEq] at h
      exact congrArg Sum.inl (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    · exact (hd i k j l h).elim
    · exact (hd j l i k h.symm).elim
    · exact congrArg Sum.inr (cross_injective I h)

theorem block_independence (s : Sample B) (I : Finset (Fin s.n)) :
    MeasurePreserving (fun ω : s.Ω =>
      ((fun p : I × I => ω (p.1.val,p.2.val)),
       (fun (i : I) (j : ↥Iᶜ) => s.matrix ω i.val j.val)))
      s.μ ((iid s.law (I × I)).prod (rows s.law I ↥Iᶜ)) := by
  have hs := iid_coordinates s.law (sectionIndex I)
  have hp := measurePreserving_sumPiEquivProdPi
    (fun _ : (I × I) ⊕ (I × ↥Iᶜ) => s.law.μ)
  have hr := (MeasurePreserving.id (iid s.law (I × I))).prod
    (row_curry (κ := I) (ι := ↥Iᶜ) s.law)
  exact hr.comp (hp.comp hs)
end TwoPoint
