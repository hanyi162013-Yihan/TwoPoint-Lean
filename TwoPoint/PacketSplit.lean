import TwoPoint.GramPacket
/-! Separate the coordinates included in the scalar Fourier integrals
from those still in the quadratic form. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U L ε R : ℝ} {n k : ℕ} {m : Sample B} {W : m.Ω}
  {A S H F : Finset (Fin m.n)} {i : Fin m.n} {T : Operator m.n}
variable {p : Fin m.n → ℕ} {s r u : Fin m.n → ℝ}

def params (H : Finset (Fin n)) (ε : ℝ) (s r : Fin n → ℝ) (i : Fin n) :=
  dampingParam (if i ∈ H then s i^2 else ε) (r i)

theorem spectral_outside (m : Sample B) (W : m.Ω) (r : Fin m.n → ℝ) (A : Finset (Fin m.n))
    (X : Col m.n) :
    carrier (multiplier (m.basis W) (outside m A r)) X =
      ∏ i ∈ Aᶜ, wave (2*π*(r i*coord m W X i^2)) := by
  rw [spectral_product,← prod_filter_of_ne (s := univ) (p := fun i => i ∉ A)]
  · rw [show univ.filter (fun i => i ∉ A) = Aᶜ by ext; simp]
    refine prod_congr rfl fun i hi => ?_
    rw [outside,ite_eq_right (mem_compl.mp hi)]
  intro i _ h hi
  exact h (by simp [outside,hi,wave])

theorem insert_eval (w : Vec n) (s d r : ℝ) (p : ℕ) (X : Col n) :
    insertPhase w (dampingParam d r) s p 0 X =
      ↑((s*pick w X)^p) * ↑(exp (-d*pick w X^2)) * wave (2*π*(r*pick w X^2)) := by
  rw [insertPhase,sub_zero,damp_eval,Complex.ofReal_pow,Complex.ofReal_mul]
  ring

theorem damp_split (m : Sample B) (W : m.Ω) (H A : Finset (Fin m.n))
    (hs : H ⊆ A) (s : Fin m.n → ℝ) (ε : ℝ) (X : Col m.n) :
    (∏ i ∈ A, exp (-(if i ∈ H then s i^2 else ε)*(coord m W X i)^2)) =
      bell m W H s 0 X*exp (-ε*sqSum m W (A \ H) X) := by
  rw [← prod_sdiff hs,mul_comm,sqSum,mul_sum,exp_sum]
  congr 1
  · apply prod_congr rfl
    intro i hi
    rw [ite_eq_left hi,Pi.zero_apply,sub_zero,mul_pow,neg_mul]
    rfl
  apply prod_congr rfl
  intro i hi
  rw [ite_eq_right (mem_sdiff.mp hi).2]

theorem packet_split (m : Sample B) (W : m.Ω) (H A : Finset (Fin m.n))
    (hs : H ⊆ A) (s r : Fin m.n → ℝ) (he : ∀ i ∉ H, s i = 1) (p : Fin m.n → ℕ)
    (ε : ℝ) (X : Col m.n) :
    packet m W H s r p X * ↑(exp (-ε*sqSum m W (A \ H) X)) =
      (↑(raw m W Aᶜ p X)*carrier (multiplier (m.basis W) (outside m A r)) X)*
        phaseProd m W A (params H ε s r) s p 0 X := by
  have hh : raw m W Aᶜ p X = ∏ i ∈ Aᶜ, (s i*coord m W X i)^(p i) := by
    apply prod_congr rfl
    intro i hi
    rw [he i (fun h => mem_compl.mp hi (hs h)),one_mul]
  rw [hh,spectral_outside,packet,spectral_product,phaseProd]
  simp only [params,Pi.zero_apply,insert_eval,show ∀ i, pick (m.basis W i) X = coord m W X i from fun _ => rfl,prod_mul_distrib,← Complex.ofReal_prod,
    damp_split m W H A hs]
  rw [← prod_mul_prod_compl A (fun i => (s i*coord m W X i)^(p i)),
    ← prod_mul_prod_compl A (fun i => wave (2*π*(r i*coord m W X i^2)))]
  simp only [Complex.ofReal_mul]
  ring
end TwoPoint.Uniform.Fresnel
