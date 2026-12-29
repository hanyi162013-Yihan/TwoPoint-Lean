import TwoPoint.OrderedRoots

/-! Borel eigenvalue and singular-value lists, including repeated roots. No
choice of a measurable eigenbasis is used. -/
noncomputable section
open Real MeasureTheory Set Finset Polynomial
namespace TwoPoint.Paper
variable {B : ℝ} (s : Sample B)

theorem measurable_eigenvalues₀ : Measurable (fun ω => (s.hermitian ω).eigenvalues₀) := by
  apply measurable_sorted _ (fun ω => (s.hermitian ω).eigenvalues₀_antitone)
  intro k
  have he (ω : s.Ω) : polyCode (s.hermitian ω).eigenvalues₀ k =
      (Matrix.scalar (Fin s.n) (k : ℝ) - s.matrix ω).det := by
    rw [← Matrix.eval_charpoly,(s.hermitian ω).charpoly_eq,eval_prod]
    simp only [eval_sub,eval_X,eval_C,RCLike.ofReal_real_eq_id,id_eq]
    let e : s.Index ≃ Fin s.n := Fintype.equivOfCardEq (Fintype.card_fin _)
    exact (e.symm.prod_comp (fun i => (k : ℝ) - (s.hermitian ω).eigenvalues₀ i)).symm
  simp_rw [he]
  have hm : Continuous s.matrix := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_apply (min i j,max i j)
  exact (continuous_const.sub hm).matrix_det.measurable

theorem measurable_eigen (i : Fin s.n) : Measurable (fun ω => eigen s ω i) := by
  let e : s.Index ≃ Fin s.n := Fintype.equivOfCardEq (Fintype.card_fin _)
  exact (measurable_eigenvalues₀ s).eval (a := e.symm i)

theorem measurable_singular : Measurable (singular s) := by
  apply measurable_sorted _ (fun ω i j hij =>
    (s.matrix ω).toEuclideanLin.singularValues_antitone (show i.val ≤ j.val from hij))
  intro k
  have he (ω : s.Ω) : polyCode (singular s ω) k =
      ∏ i, ((k : ℝ) - |eigen s ω i|) := by
    obtain ⟨e,h⟩ := s.singular_match ω
    unfold polyCode
    rw [← e.prod_comp (fun i => (k : ℝ) - singular s ω i)]
    apply prod_congr rfl
    intro i _
    congr 1
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr s.positive).ne'
    have hi := h i
    rw [Sample.eig,abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hi
    exact hi
  change Measurable (fun ω => polyCode (singular s ω) k)
  rw [funext he]
  exact Finset.measurable_fun_prod _ fun i _ => measurable_const.sub (measurable_eigen s i).abs

theorem measurable_atShift (a t : ℝ) : MeasurableSet (atShift s a t) := by
  unfold atShift
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_le
    (measurable_const.mul ((measurable_eigen s i).sub measurable_const).abs) measurable_const

theorem measurable_d (a : ℝ) : Measurable (fun ω => d s ω a) := by
  apply measurable_of_Iic
  intro t
  change MeasurableSet {ω | d s ω a ≤ t}
  rw [← atShift_eq_d]
  exact measurable_atShift s a t

theorem measurable_gapEvent {J : Set ℝ} (hJ : MeasurableSet J) (ε : ℝ) :
    MeasurableSet (gapEvent s J ε) := by
  unfold gapEvent
  simp_rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  have hi := (measurable_singular s).eval (a := i)
  have hj := (measurable_singular s).eval (a := j)
  exact (MeasurableSet.const _).inter ((hJ.preimage hi).inter
    ((hJ.preimage hj).inter (measurableSet_le (hi.sub hj) measurable_const)))

theorem measurable_relation (K Δ a D ε : ℝ) : MeasurableSet (relation s K Δ a D ε) := by
  unfold relation
  simp_rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  have hi := measurable_eigen s i
  have hj := measurable_eigen s j
  exact (measurableSet_le hi.abs measurable_const).inter
    ((measurableSet_le hj.abs measurable_const).inter
      ((measurableSet_le measurable_const (hi.sub hj).abs).inter
        (measurableSet_le ((hi.add (measurable_const.mul hj)).sub measurable_const).abs
          measurable_const)))

theorem measurable_repeated : MeasurableSet s.repeated := by
  rw [← s.gap_zero,← gapEvent_eq s univ univ inferInstance (fun _ => iff_of_true trivial trivial)]
  exact measurable_gapEvent s MeasurableSet.univ 0

end TwoPoint.Paper
