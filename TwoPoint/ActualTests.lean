import TwoPoint.DiagonalDeletion
import TwoPoint.Deletion

/-! The two tests of Lemma 2.2 on the same deleted column. The parameter
l is the physical energy and δ is the paper's dimensionless radius. -/
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace TwoPoint.Sample
variable {B b δ l : ℝ} (s : Sample B)

def quadraticEvent (ω : s.Ω) (l b δ : ℝ) (a : ℝ) : Set (Col s.n) :=
  {x | |phase (s.resolvent ω (√s.N*l)) (column x) - (√s.N)⁻¹*(a-l)| ≤
    δ/b*((√s.N)⁻¹+‖s.resolvent ω (√s.N*l) (column x)‖)}

theorem quadraticEvent_measurable (ω : s.Ω) (l b δ a : ℝ) :
    MeasurableSet (s.quadraticEvent ω l b δ a) := by
  have hm := ((phase_continuous (s.resolvent ω (√s.N*l))).comp column_continuous).measurable
  have hr := ((s.resolvent ω (√s.N*l)).continuous_of_finiteDimensional.comp column_continuous).measurable
  exact measurableSet_le ((hm.sub measurable_const).abs)
    (measurable_const.mul (measurable_const.add hr.norm))

theorem resolvent_physical (ω : s.Ω) (ha : s.offSpectrum ω (√s.N*l)) (x : Vec s.n) :
    s.op ω (s.resolvent ω (√s.N*l) x) =
      l • s.resolvent ω (√s.N*l) x + (√s.N)⁻¹ • x := by
  rw [s.resolvent_eq ω _ ha,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr s.positive).ne']

variable (k : Fin s.n) (hk : 0 < (keep k).card) (ω : s.Ω) (i : Fin s.n)

theorem test_quadratic (hb : 0 < b)
    (hi : |s.eig ω i-√s.N*l| ≤ δ) (hk' : b/√s.N ≤ |s.basis ω i k|)
    (ha : (s.blockSample hk).offSpectrum (s.deletion k ω).1 (√(s.blockSample hk).N*l)) :
    (s.deletion k ω).2 ∈ (s.blockSample hk).quadraticEvent (s.deletion k ω).1 l b δ (ω (k,k)) := by
  let m := s.blockSample hk
  let u := s.basis ω i
  let X := column (s.deletion k ω).2
  let W := (s.deletion k ω).1
  have hu : ‖u‖ = 1 := (s.basis ω).norm_eq_one _
  have hc : |u k| ≤ 1 := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le u k).trans hu.le
  have hn := Real.sqrt_pos.mpr s.positive
  have hη : |s.ev ω i-l| ≤ δ/√s.N := by
    rw [le_div_iff₀ hn,mul_comm,← abs_of_pos hn,← abs_mul,mul_sub]
    exact hi
  have h₁ : m.op W (cut (keep k) u) + u k • (show Vec m.n from X) =
      s.ev ω i • (show Vec m.n from cut (keep k) u) := s.deleted_basis k hk ω i
  have h := quadratic_test (T := (m.matrix W).toEuclideanLin)
    (m.op_symmetric W) h₁ (s.deleted_bottom k ω i)
    (m.resolvent_physical W ha X) (by positivity)
    ((cut_le (keep k) u).trans hu.le) hc hb hn hk' hη
  rw [real_inner_comm (show Vec m.n from X)] at h
  exact h

theorem test_linear (hb : 0 < b) (hk' : b/√s.N ≤ |s.basis ω i k|)
    {v : Vec (keep k).card} {a : ℝ} (hv : ‖v‖ = 1)
    (he : (s.blockSample hk).op (s.deletion k ω).1 v = a • v) :
    |⟪v,column (s.deletion k ω).2⟫| ≤ √s.N/b*|s.ev ω i-a| := by
  let m := s.blockSample hk
  let W := (s.deletion k ω).1
  let u := s.basis ω i
  have hu : ‖u‖ = 1 := (s.basis ω).norm_eq_one _
  exact linear_test (T := (m.matrix W).toEuclideanLin) (m.op_symmetric W)
    (s.deleted_basis k hk ω i) he ((cut_le (keep k) u).trans hu.le) hv hb
    (sqrt_pos.mpr s.positive) hk'
end TwoPoint.Sample
