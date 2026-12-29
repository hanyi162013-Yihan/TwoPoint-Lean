import TwoPoint.SingleDeletion

/-! Two close eigenvalues provide a trial vector on every eligible row.
The combination of eigenvectors used here annihilates that coordinate.
Its residual suffices, so we need no measurable interlacing index. -/
noncomputable section
open Real Finset MeasureTheory
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B : ℝ} {n : ℕ}

theorem deleted_combination (j : Fin n) {u v : Vec n} (hv : ‖v‖ = 1)
    (ho : ⟪v,u⟫ = 0) (hj : u j ≠ 0) :
    1 ≤ ‖cut (keep j) v - v j • ((u j)⁻¹ • cut (keep j) u)‖ := by
  let w := v - v j • ((u j)⁻¹ • u)
  have hw : w j = 0 := by
    change v j - v j*((u j)⁻¹*u j) = 0
    rw [inv_mul_cancel₀ hj,mul_one,sub_self]
  have h := keep_energy j w
  rw [hw,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  unfold w at h
  rw [map_sub,map_smul,map_smul,norm_sub_sq_real v,real_inner_smul_right,
    real_inner_smul_right,ho,hv] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [h]
  linarith [sq_nonneg ‖v j • ((u j)⁻¹ • u)‖]

namespace Sample
variable (s : Sample B)

theorem minor_witness {a b e L M t r : ℝ} {ω : s.Ω} {X : Fin s.n → ℝ}
    {x y : Vec s.n} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hr : |r| ≤ 1)
    (ht : t ≠ 0) (ht' : |t|⁻¹ ≤ M) (ha : |a| ≤ L) (he : |a-b| ≤ e)
    (hz : 1 ≤ ‖y-r • (t⁻¹ • x)‖)
    (h₁ : s.op ω x + t • WithLp.toLp 2 X = a • x)
    (h₂ : s.op ω y + r • WithLp.toLp 2 X = b • y) :
    (ω,X) ∈ s.minorEvent L M e := by
  let w := t⁻¹ • x
  have hw : ‖w‖ ≤ M := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_inv]
    exact (mul_le_of_le_one_right (by positivity) hx).trans ht'
  have h₃ : s.op ω w + WithLp.toLp 2 X = a • w := by
    have h := congrArg (fun u => t⁻¹ • u) h₁
    simp only [smul_add,inv_smul_smul₀ ht,smul_comm t⁻¹ a] at h
    unfold w
    rw [map_smul]
    exact h
  have h₄ : s.op ω (y-r • w)-a • (y-r • w) = (b-a) • y := by
    rw [map_sub,map_smul,eq_sub_of_add_eq h₂,eq_sub_of_add_eq h₃]
    module
  refine ⟨a,w,y-r • w,ha,hw,?_,hz,?_,h₃⟩
  · apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add hy ((mul_le_of_le_one_left (norm_nonneg _) hr).trans hw)
  · rw [h₄,norm_smul,Real.norm_eq_abs,abs_sub_comm b]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans he

def rowEvent (k : Fin s.n) (hk : 0 < (keep k).card) (L M e : ℝ) :=
  s.deletion k ⁻¹' (s.blockSample hk).minorEvent L M e

theorem rowEvent_measurable (k : Fin s.n) (hk : 0 < (keep k).card) (L M e : ℝ) :
    MeasurableSet (s.rowEvent k hk L M e) :=
  ((s.blockSample hk).minorEvent_closed _ _ _).measurableSet.preimage (s.deletion_law k hk).measurable

theorem row_witness (k : Fin s.n) (hk : 0 < (keep k).card) (ω : s.Ω)
    {i j : Fin s.n} (hij : i ≠ j) {L e b : ℝ} (hb : 0 < b)
    (ha : |s.ev ω i| ≤ L) (he : |s.ev ω i-s.ev ω j| ≤ e)
    (ht : b/√s.N ≤ |s.basis ω i k|) :
    ω ∈ s.rowEvent k hk L (√s.N/b) e := by
  let u := s.basis ω i
  let v := s.basis ω j
  have hu : ‖u‖ = 1 := (s.basis ω).norm_eq_one _
  have hv : ‖v‖ = 1 := (s.basis ω).norm_eq_one _
  have hr : |v k| ≤ 1 := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le v k).trans hv.le
  have hn := Real.sqrt_pos.mpr s.positive
  have h0 : 0 < |u k| := (div_pos hb hn).trans_le ht
  have hne := abs_pos.mp h0
  have ht' : |u k|⁻¹ ≤ √s.N/b := by
    rw [← inv_div]
    simpa only [one_div] using one_div_le_one_div_of_le (div_pos hb hn) ht
  exact (s.blockSample hk).minor_witness ((cut_le (keep k) u).trans hu.le)
    ((cut_le (keep k) v).trans hv.le) hr hne ht' ha he
    (deleted_combination k hv ((s.basis ω).orthonormal.inner_eq_zero hij.symm) hne)
    (s.deleted_basis k hk ω i) (s.deleted_basis k hk ω j)
end Sample
end TwoPoint
