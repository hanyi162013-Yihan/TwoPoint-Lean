import TwoPoint.PhaseBox

/-! Lemma 3.3, equation (3.7), in both dimensions. The exact constants
include the band width in the squared Fourier kernel. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B K q C c A D u t : ℝ} {n : ℕ} {p : Tolerances}

def test (R : Operator n) (a u : ℝ) := {x : Col n | |phase R (column x)-a| ≤ u}
theorem test_measurable (R : Operator n) (a u : ℝ) : MeasurableSet (test R a u) :=
  measurableSet_le ((((phase_continuous R).comp column_continuous).measurable.sub
    measurable_const).abs) measurable_const

theorem phase_linear (R T : Operator n) (x : Vec n) (a b : ℝ) :
    phase (a • R+b • T) x = a*phase R x+b*phase T x := by
  simp only [phase,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,real_inner_smul_right]

theorem band_finite (u : ℝ) : volume (bandBox u) ≠ ⊤ := by
  rw [bandBox,Real.volume_Ioc]
  finiteness

theorem phaseBand_finite (u : ℝ) : volume (phaseBand u) ≠ ⊤ := by
  rw [phaseBand,Real.volume_Icc]
  finiteness

namespace Sample
variable (s : Sample B) (ω : s.Ω)

theorem lemma33_one (hg : s.goodMinor p K q C c ω)
    (hq : 0 < q) (hq' : q ≤ 1) (hμ : q ≤ p.μ) (hC : 0 ≤ C)
    (hroom : frequencyRoom B p s.N) {v : Vec s.n} (hv : ‖v‖ ≤ 1)
    {R : Operator s.n} (hR : ResponseOp (s.normalized ω) K A R)
    (a : ℝ) (hu : 0 < u) (hu' : A*err (p.b/2) s.N ≤ u) :
    (∫ x in test R a u, weight v x ∂s.law.cols s.n) ≤
      32*tiltBound B*u*(∫ θ in phaseBand u,
        (kernelF s.law q (columnRate B p) (θ • R))^(3/8:ℝ)) +
      4*phaseCost B C*err (phaseRate B c p) s.N := by
  let f := fun x (θ : ℝ) => θ*(phase R (column x)-a)
  have hm : Measurable (Function.uncurry f) := by
    have hf := ((phase_continuous R).comp column_continuous).measurable
    exact measurable_snd.mul ((hf.comp measurable_fst).sub measurable_const)
  have hF : Measurable (fun z : ℝ × Col s.n => (z.1 • R) (column z.2)) :=
    measurable_fst.smul ((R.continuous_of_finiteDimensional.comp column_continuous).measurable.comp
      measurable_snd)
  have hp : 0 < volume.real (bandBox u) := by rw [band_volume hu]; positivity
  have hph : ∀ θ r, ∃ b, ∀ x, f x θ-f x r = phase ((θ-r) • R) (column x)-b := by
    intro θ r
    refine ⟨(θ-r)*a,?_⟩
    intro x
    simp only [f,phase,LinearMap.smul_apply,real_inner_smul_right]
    ring
  have h := s.weighted_box ω hg hq hq' hμ hC hv volume (bandBox u) (phaseBand u)
    measurableSet_Ioc (band_finite u) hp measurableSet_Icc (phaseBand_finite u)
    (fun _ ht _ hr => phaseBand_sub hu ht hr) (fun θ => θ • R) hF
    (fun _ ht => response_single s ω hroom hR hu hu' ht) f hm (test_measurable R a u)
    (fun _ hx _ ht => (phase_close hu ht hx).trans (by norm_num)) hph
  rw [band_volume hu] at h
  exact h.trans (le_of_eq (by field_simp; ring))

theorem lemma33_two (hg : s.goodMinor p K q C c ω)
    (hq : 0 < q) (hq' : q ≤ 1) (hμ : q ≤ p.μ) (hC : 0 ≤ C)
    (hroom : frequencyRoom B p s.N) {v : Vec s.n} (hv : ‖v‖ ≤ 1)
    {R T : Operator s.n} (hR : ResponseOp (s.normalized ω) K A R)
    (hT : ResponseOp (s.normalized ω) K D T)
    (a b : ℝ) (hu : 0 < u) (ht : 0 < t)
    (hu' : A*err (p.b/2) s.N ≤ u) (ht' : D*err (p.b/2) s.N ≤ t) :
    (∫ x in test R a u ∩ test T b t, weight v x ∂s.law.cols s.n) ≤
      256*tiltBound B*u*t*(∫ θ in phaseBand u ×ˢ phaseBand t,
        (kernelF s.law q (columnRate B p) (θ.1 • R+θ.2 • T))^(3/8:ℝ)) +
      4*phaseCost B C*err (phaseRate B c p) s.N := by
  let f := fun x (θ : ℝ × ℝ) => θ.1*(phase R (column x)-a)+θ.2*(phase T (column x)-b)
  let P := fun θ : ℝ × ℝ => θ.1 • R + θ.2 • T
  let S := test R a u ∩ test T b t
  let L := bandBox u ×ˢ bandBox t
  let W := phaseBand u ×ˢ phaseBand t
  have hm : Measurable (Function.uncurry f) := by
    have hf := ((phase_continuous R).comp column_continuous).measurable
    have hg' := ((phase_continuous T).comp column_continuous).measurable
    exact ((measurable_fst.comp measurable_snd).mul
      ((hf.comp measurable_fst).sub measurable_const)).add
      ((measurable_snd.comp measurable_snd).mul ((hg'.comp measurable_fst).sub measurable_const))
  have hF : Measurable (fun z : (ℝ × ℝ) × Col s.n => P z.1 (column z.2)) := by
    have h₁ := (R.continuous_of_finiteDimensional.comp column_continuous).measurable
    have h₂ := (T.continuous_of_finiteDimensional.comp column_continuous).measurable
    exact ((measurable_fst.comp measurable_fst).smul (h₁.comp measurable_snd)).add
      ((measurable_snd.comp measurable_fst).smul (h₂.comp measurable_snd))
  have hL : volume L ≠ ⊤ := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top (band_finite _) (band_finite _)
  have hW : volume W ≠ ⊤ := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top (phaseBand_finite _) (phaseBand_finite _)
  have hvL : volume.real L = 1/(8*u)*(1/(8*t)) := by
    rw [Measure.volume_eq_prod,measureReal_prod_prod,band_volume hu,band_volume ht]
  have hp : 0 < volume.real L := by rw [hvL]; positivity
  have hph : ∀ θ r, ∃ c, ∀ x, f x θ-f x r = phase (P (θ-r)) (column x)-c := by
    intro θ r
    refine ⟨(θ.1-r.1)*a+(θ.2-r.2)*b,?_⟩
    intro x
    simp only [f,P,Prod.fst_sub,Prod.snd_sub,phase_linear]
    ring
  have hclose : ∀ x ∈ S, ∀ θ ∈ L, |2*π*f x θ| ≤ 1 := by
    intro x hx θ hθ
    unfold f
    rw [mul_add]
    exact (abs_add_le _ _).trans ((add_le_add (phase_close hu hθ.1 hx.1)
      (phase_close ht hθ.2 hx.2)).trans (by norm_num))
  have h := s.weighted_box ω hg hq hq' hμ hC hv volume L W
    (measurableSet_Ioc.prod measurableSet_Ioc) hL hp
    (measurableSet_Icc.prod measurableSet_Icc) hW
    (fun _ h₁ _ h₂ => ⟨phaseBand_sub hu h₁.1 h₂.1,phaseBand_sub ht h₁.2 h₂.2⟩)
    P hF (fun _ hθ => response_pair s ω hroom hR hT hu ht hu' ht' hθ.1 hθ.2)
    f hm ((test_measurable R a u).inter (test_measurable T b t)) hclose hph
  rw [hvL] at h
  unfold P W at h
  exact h.trans (le_of_eq (by field_simp; ring))
end Sample
end TwoPoint
