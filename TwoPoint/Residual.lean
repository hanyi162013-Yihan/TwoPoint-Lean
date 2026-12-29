import TwoPoint.Exposed

/-! The first block of the residual in (10.1), including the term
quadratic in the still unexposed block. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {B : ℝ}

def residual {n : ℕ} (H : Vec n →ₗ[ℝ] Vec n) (w : Vec n) (a b : ℝ) :=
  H (H w) - a • H w - b • w

namespace Sample
variable (s : Sample B) (I : Finset (Fin s.n))

theorem cut_other (ω : s.Ω) (w : Vec s.n) :
    cut Iᶜ (s.normalized ω w) =
      scaledBlock s.N (fun i j => s.rect I ω j i) (cut I w) +
      symmetricBlock s.N (s.restrictEntries (idx Iᶜ) ω) (cut Iᶜ w) := by
  ext i
  change (√s.N)⁻¹*(∑ j, s.matrix ω (idx Iᶜ i) j*w j) =
    (√s.N)⁻¹*(∑ j, s.matrix ω (idx I j) (idx Iᶜ i)*w (idx I j)) +
    (√s.N)⁻¹*(∑ j, ω (idx Iᶜ (min i j),idx Iᶜ (max i j))*w (idx Iᶜ j))
  have he : ∀ j, s.matrix ω (idx I j) (idx Iᶜ i) = s.matrix ω (idx Iᶜ i) (idx I j) :=
    fun j => by simp [matrix,min_comm,max_comm]
  have he' : ∀ j, ω (idx Iᶜ (min i j),idx Iᶜ (max i j)) =
      s.matrix ω (idx Iᶜ i) (idx Iᶜ j) := fun j => by
    rw [(idx Iᶜ).monotone.map_min,(idx Iᶜ).monotone.map_max]; rfl
  simp_rw [he,he']
  rw [idx_sum I (fun j => s.matrix ω (idx Iᶜ i) j*w j),
    idx_sum Iᶜ (fun j => s.matrix ω (idx Iᶜ i) j*w j),
    ← mul_add,add_comm,sum_compl_add_sum]

def leading (w : Vec s.n) (a b : ℝ) (ω : s.Ω) :=
  let x := cut I w
  let y := cut Iᶜ w
  s.diagOp I ω (linearPart s.N x y a (s.rect I ω)) -
    translationPart s.N x y a b (s.expose I ω).1

theorem residual_eq (ω : s.Ω) (w : Vec s.n) (a b : ℝ) :
    cut I (residual (s.normalized ω) w a b) =
      s.leading I w a b ω + s.diagOp I ω (s.diagOp I ω (cut I w)) := by
  simp only [residual,map_sub,map_smul,s.cut_normalized I,s.cut_other I,
    leading,linearPart,translationPart,expose,map_add]
  module

theorem leading_tail (hi : 0 < I.card) (w : Vec s.n) (a b : ℝ)
    {t : ℝ} (ht : 0 < t) :
    s.μ.real {ω |
      t ≤ ‖linearPart s.N (cut I w) (cut Iᶜ w) a (s.rect I ω)‖ ∧
      ‖s.leading I w a b ω‖ ≤ blockRate B * √((I.card:ℝ)/s.N) * t} ≤
      2*err (blockRate B) I.card := by
  let x := cut I w
  let y := cut Iᶜ w
  let v := fun z : Outside I.card Iᶜ.card => linearPart s.N x y a z.2
  have hv : Continuous v := (continuous_scaled (n := s.N)
    (A := fun z : Outside I.card Iᶜ.card => z.2)
    continuous_snd (v := fun _ => y) continuous_const).sub continuous_const
  have h := conditioned_block s.law hi s.positive (s.exposedLaw I)
    hv (continuous_translation (n := s.N) x y a b) ht
  apply le_trans _ h
  apply le_trans _ (preimage_prob (s.expose_law I) _
    (measure_ne_top ((s.exposedLaw I).prod (iid s.law (squareIdx I))) _))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  refine ⟨hω.1,?_⟩
  have hw := hω.2
  unfold leading at hw
  rw [s.diagOp_eq I hi] at hw
  exact hw

theorem first_block_tail (w : Vec s.n) (a : ℝ) (hy : cut Iᶜ w ≠ 0) :
    s.μ.real {ω | ‖linearPart s.N (cut I w) (cut Iᶜ w) a (s.rect I ω)‖ ≤
      blockRate B * √((I.card:ℝ)/s.N) * ‖cut Iᶜ w‖} ≤ err (blockRate B) I.card :=
  (preimage_prob (s.rect_law I) _ (measure_ne_top (rows s.law (Fin I.card) (Fin Iᶜ.card)) _)).trans
    (lemma94_rectangular s.law s.positive hy (a • cut I w))

end Sample
end TwoPoint
