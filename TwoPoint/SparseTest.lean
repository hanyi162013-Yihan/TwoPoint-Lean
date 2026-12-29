import TwoPoint.SpanMaps

/-! Lemma 10.2, step 3. A fixed vector vanishing on at least half
the rows and a fixed choice of coefficients. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B : ℝ} {n k l : ℕ}

def probe (H : Vec n →ₗ[ℝ] Vec n) (v w : Vec n) (a b z e : ℝ) :=
  residual H v a b - z • H w - e • w

def sparseShift (N : ℝ) (x : Vec k) (y t : Vec l) (a z e : ℝ) (p : Outside k l) :=
  let F := scaledBlock N p.2
  let G := symmetricBlock N p.1
  a • F y + z • F t + e • x - F (G y)

theorem continuous_sparseShift (N : ℝ) (x : Vec k) (y t : Vec l) (a z e : ℝ) :
    Continuous (sparseShift N x y t a z e) := by
  have hf := fun u : Vec l => continuous_scaled (n := N) (A := fun p : Outside k l => p.2)
    continuous_snd (v := fun _ => u) continuous_const
  have hg := continuous_symmetric (n := N) (A := fun p : Outside k l => p.1)
    continuous_fst (v := fun _ => y) continuous_const
  exact ((((hf y).const_smul a).add ((hf t).const_smul z)).add
    (continuous_const (y := e • x))).sub (continuous_scaled continuous_snd hg)

namespace Sample
variable (s : Sample B) (I : Finset (Fin s.n))

theorem cut_probe (ω : s.Ω) (v w : Vec s.n) (a b z e : ℝ) (h : cut I v = 0) :
    cut I (probe (s.normalized ω) v w a b z e) =
      s.diagOp I ω (linearPart s.N (cut I w) (cut Iᶜ v) z (s.rect I ω)) -
        sparseShift s.N (cut I w) (cut Iᶜ v) (cut Iᶜ w) a z e (s.expose I ω).1 := by
  simp only [probe,residual,map_sub,map_smul,s.cut_normalized I,s.cut_other I,
    h,map_zero,zero_add,smul_zero,linearPart,sparseShift,expose]
  module

theorem sparse_test (v w : Vec s.n) (a b z e : ℝ) (hI : s.n ≤ 2*I.card)
    (hv : ‖v‖ = 1) (hz : cut I v = 0) :
    s.μ.real {ω | ‖probe (s.normalized ω) v w a b z e‖ ≤ (blockRate B)^2/2} ≤
      3*err (blockRate B/2) s.N := by
  have hi : 0 < I.card := by have := s.pos; omega
  let x := cut I w
  let y := cut Iᶜ v
  let c := blockRate B
  let t := c*√((I.card:ℝ)/s.N)
  have hc : 0 < c := blockRate_pos B
  have hn := s.positive
  have ht : 0 < t := by unfold t; positivity
  have hy : ‖y‖ = 1 := by
    have hh := cut_compl I v
    rw [hz,norm_zero,hv] at hh
    unfold y
    nlinarith [norm_nonneg (cut Iᶜ v)]
  let L := fun p : Outside I.card Iᶜ.card => linearPart s.N x y z p.2
  have hl : Continuous L := (continuous_scaled (n := s.N)
    (A := fun p : Outside I.card Iᶜ.card => p.2)
    continuous_snd (v := fun _ => y) continuous_const).sub continuous_const
  let A := {ω | ‖L (s.expose I ω).1‖ ≤ t}
  let D := {ω | t ≤ ‖L (s.expose I ω).1‖ ∧
    ‖cut I (probe (s.normalized ω) v w a b z e)‖ ≤ c * √((I.card:ℝ)/s.N) * t}
  have ha : s.μ.real A ≤ err c I.card := by
    have hh := lemma94_rectangular s.law hn (norm_ne_zero_iff.mp (by rw [hy]; norm_num)) (z • x)
    rw [hy,mul_one] at hh
    exact (preimage_prob (s.rect_law I) _ (measure_ne_top (rows s.law (Fin I.card) (Fin Iᶜ.card)) _)).trans hh
  have hd : s.μ.real D ≤ 2*err c I.card := by
    have h := conditioned_block s.law hi hn (s.exposedLaw I) hl
      (continuous_sparseShift s.N x y (cut Iᶜ w) a z e) ht
    apply le_trans _ h
    apply le_trans _ (preimage_prob (s.expose_law I) _
      (measure_ne_top ((s.exposedLaw I).prod (iid s.law (squareIdx I))) _))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    refine ⟨hω.1,?_⟩
    have hw := hω.2
    rw [s.cut_probe I ω v w a b z e hz,s.diagOp_eq I hi] at hw
    exact hw
  have hk : s.N ≤ 2*(I.card:ℝ) := by exact_mod_cast hI
  have hcost : c^2/2 ≤ c * √((I.card:ℝ)/s.N) * t := by
    change _ ≤ t*t
    unfold t
    rw [← sq,mul_pow,sq_sqrt (by positivity)]
    have hr : 1/2 ≤ (I.card:ℝ)/s.N := (le_div_iff₀ hn).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg c)]
  have hs : {ω | ‖probe (s.normalized ω) v w a b z e‖ ≤ c^2/2} ⊆ A ∪ D := by
    intro ω hω
    rcases le_total ‖L (s.expose I ω).1‖ t with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h,(cut_le I _).trans (le_trans hω hcost)⟩
  have herr : err c I.card ≤ err (c/2) s.N := exp_le_exp.mpr (by nlinarith)
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le A D).trans
  change _ ≤ 3*err (c/2) s.N
  linarith
end Sample
end TwoPoint
