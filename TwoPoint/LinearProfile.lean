import TwoPoint.RobustJoint
/-! Normalization of the joint characteristic function and a bound
for all real translations of the linear frequency in a bounded ball. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {p : ℕ} {z : ℂ} {m : Sample B} {W : m.Ω}
  {F : Col m.n → ℂ} {A S : Finset (Fin m.n)} {i : Fin m.n}
variable {T : Operator m.n} {g d r C L : ℝ}

def carrier {n : ℕ} (T : Operator n) (X : Col n) :=
  wave (2*π*phase T (column X))

theorem carrier_unit {n : ℕ} (T : Operator n) : Unitary (carrier T) := by
  have h := (phase_continuous T).comp column_continuous
  exact ⟨(Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul h)).mul continuous_const)),fun _ => wave_norm _⟩

def freq {n : ℕ} (v : Vec n) := (2*π)⁻¹ • v
theorem freq_norm {n : ℕ} (v : Vec n) : ‖freq v‖ = ‖v‖/(2*π) := by
  rw [freq,norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

theorem freq_small {n : ℕ} (v : Vec n) : ‖freq v‖ ≤ ‖v‖ := by
  rw [freq_norm]
  exact div_le_self (norm_nonneg _) (by linarith [pi_gt_three])

theorem carrier_identity {n : ℕ} (ν : EntryLaw B) (T : Operator n) (v u : Vec n) :
    ‖corr (ν.cols n) (carrier T) (v+u)‖ = jointChar ν T (freq v+freq u) := by
  unfold corr jointChar
  congr 1
  apply integral_congr_ae
  filter_upwards with X
  rw [carrier,← wave_add,pick,jointPhase,← real_inner_comm (column X) (freq v+freq u)]
  congr 1
  unfold freq
  rw [← smul_add,real_inner_smul_left,mul_add,mul_inv_cancel_left₀ (by positivity)]

def Joint (m : Sample B) (W : m.Ω) (A : Finset (Fin m.n)) (T : Operator m.n)
    (b c a : ℝ) :=
  ∀ v, Supported m W A v → ‖v‖ ≤ exp (b*m.N) → ∀ u R, ‖u‖ ≤ R →
    jointChar m.law T (v+u) ≤ √(penalty B R)*
      (exp (-(c/2)*‖v‖^2)*√(sumDamping m.law T c)+3*err a m.N)

theorem Joint.corr_bound (H : Joint m W A T b c a) {v : Vec m.n}
    (hv : Supported m W A v) (hn : ‖v‖ ≤ exp (b*m.N))
    (hd : sumDamping m.law T c ≤ exp (-g*L)) {u : Vec m.n} (hu : ‖u‖ ≤ p) :
    ‖corr (m.law.cols m.n) (carrier T) (v+u)‖ ≤ √(penalty B p)*
      (exp (-(c/2/(2*π)^2)*‖v‖^2)*exp (-(g/2)*L)+3*err a m.N) := by
  have hf : Supported m W A (freq v) := by
    intro i hi
    rw [freq,real_inner_smul_right,hv i hi,mul_zero]
  rw [carrier_identity]
  apply (H _ hf ((freq_small v).trans hn) _ _ ((freq_small u).trans hu)).trans
  rw [freq_norm,show -(c/2)*(‖v‖/(2*π))^2 = -(c/2/(2*π)^2)*‖v‖^2 by ring]
  have he : √(sumDamping m.law T c) ≤ exp (-(g/2)*L) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(exp_pos _).le,hd.trans ?_⟩
    rw [sq,← exp_add,exp_le_exp]
    exact le_of_eq (by ring)
  gcongr
end TwoPoint.Uniform.Fresnel
