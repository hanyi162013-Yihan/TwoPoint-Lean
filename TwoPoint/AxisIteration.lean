import TwoPoint.AxisDecay
/-! A finite family of orthogonal frequency directions. The two
constants propagate separately through any order of elimination. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {p : ℕ} {z : ℂ} {m : Sample B} {W : m.Ω}
  {F : Col m.n → ℂ} {A S : Finset (Fin m.n)} {i : Fin m.n}

def Control (m : Sample B) (W : m.Ω) (A : Finset (Fin m.n)) (F : Col m.n → ℂ) (c a b : ℝ) :=
  Integrable F (m.law.cols m.n) ∧ 0 ≤ a ∧ 0 ≤ b ∧
    ∀ v, Supported m W A v → ‖corr (m.law.cols m.n) F v‖ ≤ profile c a b v

theorem Control.finish (H : Control m W A F c a b) :
    ‖∫ X, F X ∂m.law.cols m.n‖ ≤ a+b := by
  simpa [corr_zero,profile] using H.2.2.2 0 (by intro i _; exact inner_zero_right _)

theorem Control.add_axis (y : ℝ) (H : Control m W A F c a b) (hi : i ∈ A)
    (hr : 0 < z.re) (hh : 1 ≤ h) (hu : 1 ≤ U) (hz : h*U ≤ √‖z‖) (hp : p ≤ 16)
    (hc : 0 < c) (hd : 1 ≤ D) (hD : 1 ≤ (dual z).re*D^2) :
    Control m W (A.erase i) (fun X => F X*insertPhase (m.basis W i) z h p y X) c
      (a*factor c*price h U p) (b*(D^18*factor 1)*price h U p) := by
  have hh' := zero_lt_one.trans_le hh
  have hu' := zero_lt_one.trans_le hu
  have hq : 0 < price h U p := by unfold price; positivity
  have ht (v) (hv : Supported m W (A.erase i) v) :=
    insert_decay y H.1 hr hh hu hz hp hc hd hD H.2.1 H.2.2.1
      ((m.basis W).norm_eq_one i) (hv i (notMem_erase _ _))
      (fun t => H.2.2.2 _ (by
        intro j hj
        have hji : j ≠ i := fun he => hj (he.symm ▸ hi)
        rw [inner_add_right,real_inner_smul_right,
          hv j (fun h => hj (mem_erase.mp h).2),
          (m.basis W).orthonormal.inner_eq_zero hji,mul_zero,add_zero]))
  have ha := H.2.1
  have hb := H.2.2.1
  have h₁ := factor_one c
  have h₂ := factor_one 1
  refine ⟨(ht 0 (fun _ _ => inner_zero_right _)).1,by positivity,by positivity,
    fun v hv => (ht v hv).2.trans ?_⟩
  unfold gain profile
  exact le_of_eq (by ring)

def phaseProd (m : Sample B) (W : m.Ω) (S : Finset (Fin m.n))
    (z : Fin m.n → ℂ) (h : Fin m.n → ℝ) (p : Fin m.n → ℕ) (y : Fin m.n → ℝ) (X : Col m.n) :=
  ∏ j ∈ S, insertPhase (m.basis W j) (z j) (h j) (p j) (y j) X

theorem Control.iterate (y : Fin m.n → ℝ) (H : Control m W A F c a b) (hc : 0 < c) (hd : 1 ≤ D)
    {z : Fin m.n → ℂ} {h U : Fin m.n → ℝ} {p : Fin m.n → ℕ}
    (hs : S ⊆ A) (hw : ∀ j ∈ S, 0 < (z j).re ∧ 1 ≤ h j ∧ 1 ≤ U j ∧
      h j*U j ≤ √‖z j‖ ∧ p j ≤ 16 ∧ 1 ≤ (dual (z j)).re*D^2) :
    Control m W (A \ S) (fun X => F X*phaseProd m W S z h p y X) c
      (a*factor c^S.card*∏ j ∈ S, price (h j) (U j) (p j))
      (b*(D^18*factor 1)^S.card*∏ j ∈ S, price (h j) (U j) (p j)) := by
  induction S using Finset.induction_on with
  | empty => simpa [phaseProd]
  | @insert i S hi ih =>
    obtain ⟨hr,hh,hu,hz,hp,hD⟩ := hw i (mem_insert_self _ _)
    have h₀ := ih (fun _ hj => hs (mem_insert_of_mem hj))
      (fun j hj => hw j (mem_insert_of_mem hj))
    have h₁ := h₀.add_axis (y i) (mem_sdiff.mpr ⟨hs (mem_insert_self _ _),hi⟩) hr hh hu hz hp hc hd hD
    have he : A \ insert i S = (A \ S).erase i := by ext; simp; tauto
    rw [he,card_insert_of_notMem hi,prod_insert hi,pow_succ,pow_succ]
    convert h₁ using 1
    · ext X
      rw [phaseProd,prod_insert hi,phaseProd]
      ring
    · ring
    · ring
end TwoPoint.Uniform.Fresnel
