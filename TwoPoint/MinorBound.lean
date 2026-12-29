import TwoPoint.MinorEvent

/-! A fiberwise union bound for the column test. Only the exceptional
probability in Theorem 3.1 is needed, with one deterministic direction. -/
noncomputable section
open MeasureTheory Real Set Finset
namespace TwoPoint
variable {B : ℝ}

theorem product_except {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (X × Y)} (hs : MeasurableSet S) {C : ℝ} (hc : 0 ≤ C)
    (E : Set X) (h : ∀ x ∉ E, ν.real (Prod.mk x ⁻¹' S) ≤ C) :
    (μ.prod ν).real S ≤ μ.real E+C := by
  let T := toMeasurable μ E ×ˢ (Set.univ : Set Y)
  have hm : MeasurableSet T := (measurableSet_toMeasurable μ E).prod MeasurableSet.univ
  have hl : (μ.prod ν).real T = μ.real E := by
    rw [measureReal_prod_prod,probReal_univ,mul_one,Measure.real_def,measure_toMeasurable]
    rfl
  apply (measureReal_mono (show S ⊆ T ∪ (S \ T) by tauto_set) (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  rw [hl]
  apply add_le_add le_rfl
  apply product_probability (hs.diff hm) hc
  intro x
  by_cases hx : x ∈ E
  · have he : Prod.mk x ⁻¹' (S \ T) = ∅ := by
      ext y
      exact iff_of_false (fun hy => hy.2 ⟨subset_toMeasurable μ E hx,Set.mem_univ y⟩) id
    rw [he,measureReal_empty]
    exact hc
  exact (measureReal_mono (fun _ hy => hy.1) (measure_ne_top _ _)).trans (h x hx)

namespace Sample
variable (s : Sample B)
def probe : Vec s.n := s.basis 0 ⟨0,s.pos⟩
theorem probe_unit : ‖s.probe‖ = 1 := OrthonormalBasis.norm_eq_one _ _

theorem basis_solution (ω : s.Ω) {K : ℝ} (ho : ‖s.op ω‖ ≤ K*√s.N) (i : Fin s.n) :
    Solution (s.normalized ω) s.probe (s.basis ω i) K := by
  have hn := Real.sqrt_pos.mpr s.positive
  refine ⟨(s.basis ω).norm_eq_one i,s.ev ω i/√s.N,0,?_,?_⟩
  · rw [abs_div,abs_of_pos hn,div_le_iff₀ hn]
    exact (eigenvalue_le_norm s ω i).trans ho
  · rw [zero_smul,add_zero]
    change (√s.N)⁻¹ • s.op ω (s.basis ω i) = _
    rw [s.op_basis,smul_smul,inv_mul_eq_div]

def lineCost (B : ℝ) (p : Tolerances) := 32*√(π/gaussRate p (smallConst B))

theorem fiber_probability {p : Tolerances} {L M e K : ℝ} (he : 0 ≤ e) (hM : 0 ≤ M)
    (ω : s.Ω) (ho : ‖s.op ω‖ ≤ K*√s.N) (hr : GoodSpans p (s.normalized ω) s.probe K) :
    (iid s.law (Fin s.n)).real (Prod.mk ω ⁻¹' s.minorEvent L M e) ≤
      s.N*(lineCost B p*(e*M+upperScale B*err p.b s.N) +
      4*err (flatRate p (smallConst B)) s.N) := by
  apply (measureReal_mono (s.minorEvent_fiber he ω) (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  have h : ∀ i : Fin s.n,
      (iid s.law (Fin s.n)).real {X | |rowForm (s.basis ω i) X| ≤ e*M} ≤
      lineCost B p*(e*M+upperScale B*err p.b s.N) + 4*err (flatRate p (smallConst B)) s.N := by
    intro i
    have hi := s.basis_solution ω ho i
    have hreg := hr _ _ hi hi
    have hm : s.basis ω i ∈ Submodule.span ℝ ({s.basis ω i,s.basis ω i} : Set (Vec s.n)) :=
      Submodule.subset_span (Set.mem_insert _ _)
    simpa only [sub_zero,lineCost] using linear_ball s.law.direct_torus (smallConst_bounds B).1 hreg
      hm hi.1 0 (mul_nonneg he hM)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := Finset.univ) (fun i _ => h i)

end Sample

theorem minor_bound (H : Theorem31 B (2*threshold B)) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ s : Sample B, ∀ L M e : ℝ, 0 ≤ M → 0 ≤ e →
      (s.μ.prod (iid s.law (Fin s.n))).real (s.minorEvent L M e) ≤
        C*(s.N*(e*M+err c s.N)) := by
  obtain ⟨p,U,hU,d,hd,h⟩ := H
  let A := Sample.lineCost B p
  let f := flatRate p (smallConst B)
  let c := min (min 4 d) (min p.b f)
  have hf : 0 < f := flatRate_pos _ (smallConst_bounds _).1
  have hb := p.positive.2.2.2.2
  have hc : 0 < c := by unfold c; positivity
  have hA : 0 ≤ A := by unfold A Sample.lineCost; positivity
  have ht := scale_pos B
  refine ⟨2+U+A*(1+upperScale B)+4,c,by
    linarith [mul_nonneg hA (show 0 ≤ 1+upperScale B by positivity)],hc,?_⟩
  intro s L M e hM he
  let E := {ω | 2*threshold B*√s.N < ‖s.op ω‖}
  let F := {ω | ¬ GoodSpans p (s.normalized ω) s.probe (2*threshold B)}
  let r := err c s.N
  have hr : 0 < r := err_pos _ _
  have hn := s.positive
  have h₁ : s.μ.real E ≤ 2*r := (op_tail s).trans
    (mul_le_mul_of_nonneg_left (err_mono (by unfold c; simp) hn.le) (by norm_num))
  have h₂ : s.μ.real F ≤ U*r := by
    have hh := h s _ 0 ⟨s.probe,s.probe_unit,rfl,rfl⟩
    rw [zero_add] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (err_mono (by unfold c; simp) hn.le) (by linarith))
  have h₃ : err p.b s.N ≤ r := err_mono (by unfold c; simp) hn.le
  have h₄ : err f s.N ≤ r := err_mono (by unfold c; simp) hn.le
  have hcost : 0 ≤ s.N*(A*(e*M+upperScale B*r)+4*r) := by positivity
  apply (product_except (s.minorEvent_closed L M e).measurableSet hcost (E ∪ F) ?_).trans
  · apply (add_le_add ((measureReal_union_le _ _).trans (add_le_add h₁ h₂)) le_rfl).trans
    have hnr := le_mul_of_one_le_left hr.le s.one
    have hu : 0 ≤ U := by linarith
    change 2*r+U*r+_ ≤ _*(s.N*(e*M+r))
    linarith [mul_le_mul_of_nonneg_left hnr (show 0 ≤ 2+U by positivity),
      show 0 ≤ (2+U+A*upperScale B+4)*s.N*(e*M) by positivity,
      show 0 ≤ A*s.N*r by positivity]
  · intro ω hω
    apply (s.fiber_probability he hM ω
      (le_of_not_gt (fun hx => hω (Or.inl hx))) (not_not.mp (fun hx => hω (Or.inr hx)))).trans
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ ht.le)) hA)
      (mul_le_mul_of_nonneg_left h₄ (by norm_num))) hn.le
end TwoPoint
