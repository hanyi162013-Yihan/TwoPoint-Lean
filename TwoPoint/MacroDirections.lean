import TwoPoint.KernelDecay
import TwoPoint.Macroscopic
import TwoPoint.Intervals

/-! The bounded-window direction count in Lemma 5.1. -/
noncomputable section
open Finset Real
namespace TwoPoint
def macroLevel (A K : ℝ) := 1/(16*A*(K+A)^3)

namespace Sample
variable {B A K a b x y : ℝ} (s : Sample B) {ω : s.Ω}

theorem eig_scaled (ω : s.Ω) (i : Fin s.n) :
    s.eig ω i = s.N*s.scaledEig ω i := by
  have hs := s.positive
  rw [eig,scaledEig,← mul_div_assoc,eq_div_iff (sqrt_pos.mpr hs).ne']
  nlinarith [congrArg (fun t => t*(s.hermitian ω).eigenvalues i) (sq_sqrt hs.le)]

theorem macro_bound (h : s.Macro A ω) (ha : |a| ≤ K*s.N) (i : Fin s.n) :
    |s.eig ω i-a| ≤ (K+A)*s.N := by
  have hs := s.positive
  apply (abs_sub _ _).trans
  rw [s.eig_scaled,abs_mul,abs_of_pos hs]
  linarith [mul_le_mul_of_nonneg_left (h.1 i) hs.le]

theorem macro_directions (h : s.Macro A ω) (hA : 0 < A) (hK : 0 < K)
    (ha : |a| ≤ K*s.N) (hb : |b| ≤ K*s.N)
    (h₁ : s.offSpectrum ω a) (h₂ : s.offSpectrum ω b) (hab : a ≠ b)
    (hx : s.N^2/sep a b ≤ |x|) (y : ℝ) :
    ∃ J : Finset (Fin s.n), s.N/(16*A^2) ≤ J.card ∧
      ∀ i ∈ J, macroLevel A K ≤ |coeff a b x y (s.eig ω i)| := by
  let I := univ.filter fun i => s.scaledEig ω i ≤ -(1/(16*A))
  let J := univ.filter fun i => 1/(16*A) ≤ s.scaledEig ω i
  let L := s.N/(8*A)
  let D := (K+A)*s.N
  have hs := s.positive
  have hg := sep_pos hab
  have hD : 0 < D := by unfold D; positivity
  have hL : 0 < L := by unfold L; positivity
  have hx' : 0 < |x| := lt_of_lt_of_le (by positivity) hx
  have hxy : s.N^2 ≤ |x| * |a-b| := ((div_le_iff₀ hg).mp hx).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hx'.le)
  have hin := interval_choice (q := y) hx' hab hD hL
    (s.eig ω '' (I : Set (Fin s.n))) (s.eig ω '' (J : Set (Fin s.n)))
    (by rintro _ ⟨i,_,rfl⟩; rw [abs_sub_comm]; exact s.macro_bound h ha i)
    (by rintro _ ⟨i,_,rfl⟩; exact s.macro_bound h ha i) (by
      rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      rw [s.eig_scaled,s.eig_scaled]
      apply le_trans _ (le_abs_self _)
      calc
        L = s.N*(1/(16*A))-s.N*(-(1/(16*A))) := by unfold L; ring
        _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hj' hs.le)
          (mul_le_mul_of_nonneg_left hi' hs.le))
  have improve (i : Fin s.n) (hi : L*(|x| * |a-b|)/(2*D) ≤ |num a b x y (s.eig ω i)|) :
      macroLevel A K ≤ |coeff a b x y (s.eig ω i)| := by
    refine le_trans ?_ (bounded_coeff (h₁ i) (h₂ i)
      (s.macro_bound h ha i) (s.macro_bound h hb i) (by positivity) hi)
    calc
      _ = L*s.N^2/(2*D)/D^2 := by unfold macroLevel L D; field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hL.le)
          (by positivity)) (sq_nonneg _)
  rcases hin with hI | hJ
  · exact ⟨I,h.2.2,fun i hi => improve i (hI _ ⟨i,hi,rfl⟩)⟩
  · exact ⟨J,h.2.1,fun i hi => improve i (hJ _ ⟨i,hi,rfl⟩)⟩

theorem macro_two (h : s.Macro A ω) (hA : 0 < A) (hK : 0 < K)
    (ha : |a| ≤ K*s.N) (hb : |b| ≤ K*s.N)
    (h₁ : s.offSpectrum ω a) (h₂ : s.offSpectrum ω b) (hab : a ≠ b)
    (hxy : s.N^2/sep a b ≤ max |x| |y|) :
    ∃ J : Finset (Fin s.n), s.N/(16*A^2) ≤ J.card ∧
      ∀ i ∈ J, macroLevel A K ≤ |coeff a b x y (s.eig ω i)| := by
  rcases le_max_iff.mp hxy with hx | hy
  · exact s.macro_directions h hA hK ha hb h₁ h₂ hab hx y
  · rw [show sep a b = sep b a by unfold sep; rw [abs_sub_comm]] at hy
    obtain ⟨J,hJ,hj⟩ := s.macro_directions h hA hK hb ha h₂ h₁ hab.symm hy x
    refine ⟨J,hJ,fun i hi => ?_⟩
    simpa only [coeff,add_comm] using hj i hi

theorem macro_one (h : s.Macro A ω) (hA : 0 < A) (hK : 0 < K)
    (ha : |a| ≤ K*s.N) (h₁ : s.offSpectrum ω a) (hx : s.N^2 ≤ |x|) (i : Fin s.n) :
    1/(K+A) ≤ |x/(s.eig ω i-a)| := by
  have hs := s.positive
  have hd := abs_pos.mpr (sub_ne_zero.mpr (h₁ i))
  rw [abs_div,div_le_div_iff₀ (by positivity) hd,one_mul]
  apply (s.macro_bound h ha i).trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((show s.N ≤ s.N^2 by nlinarith [s.one]).trans hx)
    (by positivity)
end Sample
end TwoPoint
