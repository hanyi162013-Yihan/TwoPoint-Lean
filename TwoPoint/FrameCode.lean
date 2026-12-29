import TwoPoint.LatticeDirection

/-! An internal net obtained by retaining one frame per occupied tuple
of lattice point, scalar, omitted coordinates and remaining columns. -/
noncomputable section
open Real Finset
namespace TwoPoint
variable {n r : ℕ} {t R : ℝ} {S : Set (Fin n → Vec r)}

theorem net_by_code {ι : Type} [Fintype ι] (hcard : (Fintype.card ι:ℝ) ≤ R)
    (P : ι → (Fin n → Vec r) → Prop) (h : ∀ V ∈ S, ∃ i, P i V)
    (hdiam : ∀ i V W, P i V → P i W → energy (V-W) ≤ (8*t)^2) :
    FrameNet S t R := by
  classical
  let I := {i : ι // ∃ V : S, P i V.val}
  choose f hf using fun i : I => i.property
  refine ⟨univ.image f,?_,?_⟩
  · have hh : (univ.image f).card ≤ Fintype.card ι :=
      card_image_le.trans (by rw [card_univ]; exact Fintype.card_subtype_le _)
    exact (Nat.cast_le.mpr hh).trans hcard
  · intro V
    obtain ⟨i,hi⟩ := h V.val V.property
    let u : I := ⟨i,V,hi⟩
    exact ⟨f u,mem_image_of_mem f (mem_univ u),hdiam i _ _ hi (hf u)⟩

theorem IsFrame.column_norm {V : Fin n → Vec r} (hV : IsFrame V) (j : Fin r) :
    ‖frameColumn V j‖ = 1 := by
  have hh := hV (axis j)
  simp only [inner_axis,show ‖axis j‖ = 1 by simp [axis,PiLp.norm_single],one_pow] at hh
  have he : ‖frameColumn V j‖^2 = 1 := by rw [← coord_energy]; exact hh
  nlinarith [norm_nonneg (frameColumn V j)]

abbrev others (j : Fin r) := (univ : Finset (Fin r)).erase j

def CodeFits (I : Finset (Fin n)) (j : Fin r) (t : ℝ)
    (x : Vec I.card) (y : Vec Iᶜ.card) (Z : ↥(others j) → Vec n) (V : Fin n → Vec r) :=
  ‖cut I (frameColumn V j)-x‖ ≤ 3*t ∧ ‖cut Iᶜ (frameColumn V j)-y‖ ≤ t ∧
    ∀ k : ↥(others j), ‖frameColumn V k.val-Z k‖ ≤ t

private theorem close_pair {k : ℕ} {x y z : Vec k} {b : ℝ} (h₁ : ‖x-z‖ ≤ b) (h₂ : ‖y-z‖ ≤ b) :
    ‖x-y‖^2 ≤ (2*b)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_sub_rev] at h₂
  linarith [norm_sub_le_norm_sub_add_norm_sub x z y]

theorem frameColumn_sub (V W : Fin n → Vec r) (j : Fin r) :
    frameColumn (V-W) j = frameColumn V j - frameColumn W j := rfl

set_option maxHeartbeats 400000 in
theorem code_diameter {I : Finset (Fin n)} {j : Fin r} {x : Vec I.card} {y : Vec Iᶜ.card}
    {Z : ↥(others j) → Vec n} {V W : Fin n → Vec r} (hr : r ≤ 2)
    (hv : CodeFits I j t x y Z V) (hw : CodeFits I j t x y Z W) :
    energy (V-W) ≤ (8*t)^2 := by
  have h₁ := close_pair hv.1 hw.1
  have h₂ := close_pair hv.2.1 hw.2.1
  rw [← map_sub] at h₁ h₂
  have hh : ‖frameColumn (V-W) j‖^2 ≤ 40*t^2 := by
    rw [frameColumn_sub]
    linarith only [h₁,h₂,cut_compl I (frameColumn V j-frameColumn W j)]
  have ho : ∑ k ∈ others j, ‖frameColumn (V-W) k‖^2 ≤ ∑ _k ∈ others j, (2*t)^2 :=
    sum_le_sum fun k hk => by
      rw [frameColumn_sub]
      exact close_pair (hv.2.2 ⟨k,hk⟩) (hw.2.2 ⟨k,hk⟩)
  rw [sum_const,nsmul_eq_mul] at ho
  have hc : ((others j).card:ℝ) ≤ 2 := by
    exact_mod_cast ((card_le_univ (others j)).trans (by simpa using hr))
  rw [← frameColumn_energy,energy,← sum_erase_add _ _ (mem_univ j)]
  change (∑ k ∈ others j, ‖frameColumn (V-W) k‖^2) + ‖frameColumn (V-W) j‖^2 ≤ _
  linarith only [hh,ho,mul_le_mul_of_nonneg_right hc (sq_nonneg (2*t)),sq_nonneg t]
end TwoPoint
