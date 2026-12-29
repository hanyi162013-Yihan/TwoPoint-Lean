import TwoPoint.SmallBall

/-! Lemma 9.1, independent rows with deterministic translations. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Filter
namespace TwoPoint
variable {B : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]

def rowKernel (u : ι → ℝ) (a : ℝ) (ω : ι → ℝ) := exp (-4*(rowForm u ω-a)^2)

theorem row_laplace (ν : EntryLaw B) {u : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (a : ℝ) :
    Integrable (rowKernel u a) (iid ν ι) ∧
    (∫ ω, rowKernel u a ω ∂iid ν ι) ≤ exp (-(smallConst B)/2) := by
  let μ := iid ν ι
  let S := {ω | |rowForm u ω-a| ≤ 1/2}
  have hs : MeasurableSet S := by unfold S rowForm; exact measurableSet_le (by fun_prop) (by fun_prop)
  have h : ∀ ω, rowKernel u a ω ≤ 1 := fun ω =>
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  have hf : Integrable (rowKernel u a) μ := by
    have hm : Measurable (rowKernel u a) := by unfold rowKernel rowForm; fun_prop
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun ω => by unfold rowKernel; rw [Real.norm_of_nonneg (exp_pos _).le]; exact h ω
  have hi : Integrable (S.indicator (1 : (ι → ℝ) → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hs
  have hp : ∀ ω, rowKernel u a ω ≤ 1/2 + (1/2)*S.indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω,Pi.one_apply]
      linarith [h ω]
    rw [Set.indicator_of_notMem hω,mul_zero,add_zero]
    have hw : 1/2 < |rowForm u ω-a| := lt_of_not_ge hω
    have hsq := pow_le_pow_left₀ (by norm_num) hw.le 2
    rw [sq_abs] at hsq
    unfold rowKernel
    rw [neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [add_one_le_exp (4*(rowForm u ω-a)^2)])
  refine ⟨hf,?_⟩
  have hh := integral_mono hf (show Integrable
    (fun ω => 1/2+(1/2)*S.indicator 1 ω) μ from
    (integrable_const _).add (hi.const_mul (1/2))) hp
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_indicator_one hs] at hh
  have hS : μ.real S ≤ 1-smallConst B := row_small_ball ν hu a
  exact hh.trans (by linarith [add_one_le_exp (-(smallConst B)/2)])

abbrev rows (ν : EntryLaw B) (κ ι : Type*) [Fintype κ] [Fintype ι] :=
  Measure.pi (fun _ : κ => iid ν ι)

theorem row_curry (ν : EntryLaw B) :
    MeasurePreserving (fun ω : κ × ι → ℝ => fun i j => ω (i,j))
      (iid ν (κ × ι)) (rows ν κ ι) := by
  refine ⟨by fun_prop,?_⟩
  have h :=
    Measure.infinitePi_map_curry (fun (_ : κ) (_ : ι) => ν.μ)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

def rowEnergy (u : ι → ℝ) (y : κ → ℝ) (X : κ → ι → ℝ) :=
  ∑ i, (rowForm u (X i)-y i)^2

theorem unit_rows (ν : EntryLaw B) {u : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (y : κ → ℝ) :
    (rows ν κ ι).real {X | rowEnergy u y X ≤ smallConst B/16 * Fintype.card κ} ≤
    err (smallConst B/4) (Fintype.card κ) := by
  let P := rows ν κ ι
  let F := fun X : κ → ι → ℝ => exp (-4*rowEnergy u y X)
  let f := fun i => rowKernel u (y i)
  have he : F = (fun X => ∏ i, f i (X i)) := by
    funext X
    simp only [F,f,rowKernel,rowEnergy,mul_sum,Real.exp_sum]
  have hi : Integrable F P := by
    rw [he]
    exact Integrable.fintype_prod (fun i => (row_laplace ν hu _).1)
  let n : ℝ := Fintype.card κ
  have hu' : (∫ X, F X ∂P) ≤ exp (-(smallConst B)/2*n) := by
    unfold P rows
    rw [he,integral_fintype_prod_eq_prod f]
    apply (prod_le_prod₀ (s := univ) (fun _ _ => integral_nonneg fun _ => (exp_pos _).le)
      (fun i _ => (row_laplace ν hu (y i)).2)).trans
    rw [prod_const,card_univ,← exp_nat_mul,mul_comm]
  let L := smallConst B/16*n
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le) hi (exp (-4*L))
  have he' : err (smallConst B/4) n = exp (-(smallConst B)/2*n)/exp (-4*L) := by
    unfold err L
    rw [← exp_sub]
    congr 1
    ring
  rw [he',le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ (hm.trans hu')
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) (exp_pos _).le
  intro X hX
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hX (by norm_num))

theorem independent_rows (ν : EntryLaw B) {u : ι → ℝ} (hu : 0 < ∑ i, (u i)^2)
    (y : κ → ℝ) :
    (rows ν κ ι).real {X | rowEnergy u y X ≤ smallConst B/16 * Fintype.card κ * ∑ i, (u i)^2} ≤
    err (smallConst B/4) (Fintype.card κ) := by
  let r := √(∑ i, (u i)^2)
  have hr : 0 < r := sqrt_pos.mpr hu
  have hr' : r^2 = ∑ i, (u i)^2 := sq_sqrt hu.le
  let v := fun i => u i/r
  have hv : ∑ i, (v i)^2 = 1 := by
    simp only [v,div_pow,← sum_div,hr',div_self hu.ne']
  apply le_trans _ (unit_rows ν hv (fun i => y i/r))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro X hX
  have he : rowEnergy v (fun i => y i/r) X = rowEnergy u y X / r^2 := by
    simp only [rowEnergy,rowForm,v,div_mul_eq_mul_div,← sum_div,← sub_div,div_pow]
  change rowEnergy v (fun i => y i/r) X ≤ _
  rw [he,hr',div_le_iff₀ hu]
  exact hX

end TwoPoint
