import TwoPoint.PoleExclusion
import TwoPoint.KernelMoments
import TwoPoint.FiberResidual

/-! Borel necessary conditions on the deleted data. The event is
specified by a closed system of equations in two response vectors.
No measurable choice of eigenvectors is needed. -/
noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {B : ℝ} (m : Sample B)

def testPair (W : m.Ω) (N R x y t a b : ℝ) : Set (Col m.n) :=
  {X | ∃ u v : Vec m.n,
    response N (m.op W).toLinearMap x u = column X ∧
    response N (m.op W).toLinearMap y v = column X ∧
    gramTest R u v ∧ |⟪column X,u⟫-a| ≤ t ∧ |⟪column X,v⟫-b| ≤ t}

def schurData (N R x y h t : ℝ) : Set m.Data :=
  {w | away m w.1 N x h ∧ away m w.1 N y h ∧
    w.2.2 ∈ testPair m w.1 N R x y t ((x-√N*w.2.1)/N) ((y-√N*w.2.1)/N)}

theorem away_measurable (N x h : ℝ) : MeasurableSet {W | away m W N x h} := by
  unfold away
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le measurable_const
    ((measurable_const.sub (measurable_const.mul (Paper.measurable_eigen m i))).abs)

theorem data_measurable (N R x y h t : ℝ) : MeasurableSet (schurData m N R x y h t) := by
  refine ((away_measurable m N x h).preimage measurable_fst).inter
    (((away_measurable m N y h).preimage measurable_fst).inter ?_)
  let A := m.Data × Vec m.n × Vec m.n
  let S := {z : A |
    response N (m.op z.1.1).toLinearMap x z.2.1 = column z.1.2.2 ∧
    response N (m.op z.1.1).toLinearMap y z.2.2 = column z.1.2.2 ∧
    gramTest R z.2.1 z.2.2 ∧
    |⟪column z.1.2.2,z.2.1⟫-(x-√N*z.1.2.1)/N| ≤ t ∧
    |⟪column z.1.2.2,z.2.2⟫-(y-√N*z.1.2.1)/N| ≤ t}
  have he : {w : m.Data | w.2.2 ∈ testPair m w.1 N R x y t
      ((x-√N*w.2.1)/N) ((y-√N*w.2.1)/N)} = Prod.fst '' S := by
    ext w
    constructor
    · rintro ⟨u,v,h⟩
      exact ⟨(w,u,v),h,rfl⟩
    · rintro ⟨⟨w,u,v⟩,h,rfl⟩
      exact ⟨u,v,h⟩
  have hw : Continuous (fun z : A => z.1.1) := by fun_prop
  have hu : Continuous (fun z : A => z.2.1) := by fun_prop
  have hv : Continuous (fun z : A => z.2.2) := by fun_prop
  have hX : Continuous (fun z : A => column z.1.2.2) := column_continuous.comp (by fun_prop)
  have ha (w : ℝ) : Continuous (fun z : A => (w-√N*z.1.2.1)/N) := by fun_prop
  have hs : IsClosed S := by
    have h₁ : Continuous (fun z : A => response N (m.op z.1.1).toLinearMap x z.2.1) :=
      (hu.const_smul x).sub ((m.continuous_op_apply hw hu).const_smul √N)
    have h₂ : Continuous (fun z : A => response N (m.op z.1.1).toLinearMap y z.2.2) :=
      (hv.const_smul y).sub ((m.continuous_op_apply hw hv).const_smul √N)
    have hg : IsClosed {z : A | gramTest R z.2.1 z.2.2} :=
      (isClosed_le continuous_const hu.norm).inter ((isClosed_le hu.norm continuous_const).inter
        ((isClosed_le continuous_const hv.norm).inter ((isClosed_le hv.norm continuous_const).inter
        (isClosed_le (hu.inner (𝕜 := ℝ) hv).abs continuous_const))))
    exact (isClosed_eq h₁ hX).inter ((isClosed_eq h₂ hX).inter (hg.inter
      ((isClosed_le ((hX.inner (𝕜 := ℝ) hu).sub (ha x)).abs continuous_const).inter
        (isClosed_le ((hX.inner (𝕜 := ℝ) hv).sub (ha y)).abs continuous_const))))
  have hi : MeasurableSet (Prod.fst '' S) := measurable_projection hs.isLocallyClosed continuous_fst
  rw [← he] at hi
  exact hi
end TwoPoint.Uniform
