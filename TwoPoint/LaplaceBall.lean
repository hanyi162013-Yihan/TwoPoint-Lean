import TwoPoint.JointBall

/-! Equation (3.4) by summing the integer shells of the scaled linear form. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace TwoPoint
variable {d : ℝ}

def lapCost (d : ℝ) (j : ℕ) := ((j:ℝ)+1)*exp (-d*j)

theorem lap_summable (hd : 0 < d) : Summable (lapCost d) := by
  have h := ((summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul 1 hd)).mul_right (exp d)
  apply h.congr
  intro j
  simp only [lapCost,Nat.cast_add,Nat.cast_one,pow_one,mul_assoc,← exp_add]
  congr 2
  ring

theorem laplace_from_linear {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {A E : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E)
    (h : ∀ r : ℝ, 0 ≤ r → μ.real {ω | |f ω| ≤ r} ≤ A*r+E)
    (hd : 0 < d) (t : ℝ) :
    (∫ ω, exp (-d*t^2*(f ω)^2) ∂μ) ≤
      2/(1+|t|)+(∑' j, lapCost d j)*(2*A/(1+|t|)+E) := by
  let g := fun ω => exp (-d*t^2*(f ω)^2)
  have hg : ∀ ω, g ω ≤ 1 := fun ω => exp_le_one_iff.mpr
    (by rw [neg_mul,neg_mul]; exact neg_nonpos.mpr (by positivity))
  have hi : Integrable g μ := (integrable_const (1:ℝ)).mono' (by unfold g; fun_prop)
    (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hg ω)
  change (∫ ω, g ω ∂μ) ≤ _
  rcases le_or_gt |t| 1 with ht|ht
  · apply (integral_mono hi (integrable_const (1:ℝ)) hg).trans
    rw [integral_const,probReal_univ,one_smul]
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg
      (tsum_nonneg (fun j => show 0 ≤ lapCost d j by unfold lapCost; positivity)) (by positivity)))
    rw [le_div_iff₀ (by positivity)]
    linarith
  have htp : 0 < |t| := by linarith
  let S := fun j : ℕ => {ω | ⌊|t*f ω|⌋₊ = j}
  have hm : ∀ j, MeasurableSet (S j) := fun j =>
    measurableSet_eq_fun ((hf.const_mul t).abs.nat_floor) measurable_const
  have hdj : Pairwise (Function.onFun Disjoint S) := fun _ _ hne =>
    disjoint_left.mpr (fun _ h₁ h₂ => hne (Eq.trans (Eq.symm h₁) h₂))
  have hU : (⋃ j, S j) = univ := eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨_,rfl⟩
  let F := fun j => ∫ ω in S j, g ω ∂μ
  let K := 2*A/(1+|t|)+E
  have hb : ∀ j, F j ≤ lapCost d j*K := by
    intro j
    have hu : S j ⊆ {ω | |f ω| ≤ ((j:ℝ)+1)/|t|} := by
      intro ω hω
      have hx := ((Nat.floor_eq_iff (abs_nonneg (t*f ω))).mp hω).2
      rw [abs_mul,mul_comm] at hx
      exact (le_div_iff₀ htp).mpr hx.le
    have hμ := (measureReal_mono hu (measure_ne_top _ _)).trans (h _ (by positivity))
    have hj : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) j
    apply (setIntegral_mono_on hi.integrableOn (integrable_const (exp (-d*j))) (hm j) ?_).trans
    · rw [setIntegral_const,smul_eq_mul]
      have hh : μ.real (S j) ≤ ((j:ℝ)+1)*K := by
        apply hμ.trans
        have hx : A/|t| ≤ 2*A/(1+|t|) := by
          field_simp
          nlinarith
        unfold K
        nlinarith [mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ j by positivity),
          mul_nonneg (show (0:ℝ) ≤ j by positivity) he,
          show A*((j:ℝ)+1)/|t| = ((j:ℝ)+1)*(A/|t|) by ring,
          show A*(((j:ℝ)+1)/|t|) = A*((j:ℝ)+1)/|t| by ring]
      apply (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans
      unfold lapCost
      exact le_of_eq (by ring)
    · intro ω hω
      have hx := pow_le_pow_left₀ (by positivity)
        ((Nat.floor_eq_iff (abs_nonneg (t*f ω))).mp (show ⌊|t*f ω|⌋₊ = j from hω)).1 2
      rw [sq_abs,mul_pow] at hx
      unfold g
      rw [exp_le_exp,mul_assoc]
      exact mul_le_mul_of_nonpos_left (hj.trans hx) (by linarith)
  have hs := (lap_summable hd).mul_right K
  have hF : Summable F := Summable.of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => (exp_pos _).le) hb hs
  have H := integral_iUnion hm hdj (show IntegrableOn g (⋃ j, S j) μ from hi.integrableOn)
  rw [hU,setIntegral_univ] at H
  rw [H,← tsum_mul_right]
  exact (hF.tsum_le_tsum hb hs).trans (le_add_of_nonneg_left (by positivity))

theorem linear_laplace {B c : ℝ} {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : Tolerances} {L : Submodule ℝ (Vec n)}
    (h : TorusBound μ B c) (hc : 0 < c) (hr : Regular p L)
    {v : Vec n} (hL : v ∈ L) (hv : ‖v‖ = 1) (hd : 0 < d) (t : ℝ) :
    (∫ ω, exp (-d*t^2*(rowForm v ω)^2) ∂productLaw μ (Fin n)) ≤
      2/(1+|t|)+(∑' j, lapCost d j)*(2*(32*√(π/gaussRate p c))/(1+|t|)+
        (32*√(π/gaussRate p c)*(upperScale B*err p.b n)+4*err (flatRate p c) n)) := by
  have := scale_pos B
  have := err_pos p.b n
  have := err_pos (flatRate p c) n
  apply laplace_from_linear _ (by unfold rowForm; fun_prop) (by positivity) (by positivity) _ hd
  intro r hr'
  have hx := linear_ball h hc hr hL hv 0 hr'
  simp only [sub_zero] at hx
  exact hx.trans (le_of_eq (by ring))
end TwoPoint
