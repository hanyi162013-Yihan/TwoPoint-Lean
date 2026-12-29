import TwoPoint.WeightedColumn

/-! The frequency range of Lemma 3.3. A response operator is specified
by its equations, symmetry and a norm bound S. In particular the
argument allows the usual resolvent normalization. -/
noncomputable section
open MeasureTheory Set Real Filter Submodule
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B K q A D u t x y : ℝ} {n : ℕ} {p : Tolerances}

structure ResponseOp (H : Operator n) (K A : ℝ) (R : Operator n) : Prop where
  positive : 0 < A
  symmetric : ∀ x y, ⟪x,R y⟫ = ⟪R x,y⟫
  bound : ∀ z, ‖R z‖ ≤ A*‖z‖
  equation : ∀ z, z ≠ 0 → Responses H K z (R z)

def phaseBand (u : ℝ) := Icc (-(1/u)) (1/u)

theorem phaseBand_sub {a b : ℝ} (hu : 0 < u) (ha : a ∈ bandBox u) (hb : b ∈ bandBox u) :
    a-b ∈ phaseBand u := by
  apply abs_le.mp
  apply ((abs_sub _ _).trans (add_le_add (band_abs ha) (band_abs hb))).trans
  field_simp
  norm_num

def frequencyRoom (B : ℝ) (p : Tolerances) (m : ℝ) :=
  32*upperScale B*threshold B*√m*exp (p.b/2*m) ≤ exp (p.b*m)

theorem room_eventually (B : ℝ) (p : Tolerances) : ∀ᶠ m in atTop, frequencyRoom B p m := by
  have hb := p.positive.2.2.2.2
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) (p.b/2)
    (by positivity)).const_mul (32*upperScale B*threshold B)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with m hm
  unfold frequencyRoom
  rw [show p.b*m = p.b/2*m+p.b/2*m by ring,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  change 32*upperScale B*threshold B*(m^(1/2:ℝ)*exp (-(p.b/2)*m)) < 1 at hm
  rw [← Real.sqrt_eq_rpow,neg_mul,exp_neg,← div_eq_mul_inv,← mul_div_assoc,
    div_lt_iff₀ (exp_pos _),one_mul] at hm
  exact hm.le

theorem frequency_scale {m : ℝ} (hu : 0 < u) (hcut : A*err (p.b/2) m ≤ u)
    (hx : x ∈ phaseBand u) : |x| * A ≤ exp (p.b/2*m) := by
  unfold err at hcut
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hcut
  apply (mul_le_mul_of_nonneg_left hcut (abs_nonneg _)).trans
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (exp_pos _).le
  exact (le_div_iff₀ hu).mp (abs_le.mpr hx)

theorem response_piece {H R : Operator n} (h : ResponseOp H K A R)
    (hu : 0 < u) (hcut : A*err (p.b/2) n ≤ u)
    (hx : x ∈ phaseBand u) (z : Vec n) :
    ‖x • R z‖ ≤ exp (p.b/2*n)*‖z‖ := by
  rw [norm_smul,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (h.bound z) (abs_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (frequency_scale hu hcut hx) (norm_nonneg _)

theorem response_pair (s : Sample B) (ω : s.Ω) (hroom : frequencyRoom B p s.N)
    {R T : Operator s.n}
    (hR : ResponseOp (s.normalized ω) K A R) (hT : ResponseOp (s.normalized ω) K D T)
    (hu : 0 < u) (ht : 0 < t) (hu' : A*err (p.b/2) s.N ≤ u) (ht' : D*err (p.b/2) s.N ≤ t)
    (hx : x ∈ phaseBand u) (hy : y ∈ phaseBand t) :
    s.admissiblePhase ω p K q (x • R + y • T) ∧
      ∀ v w, ⟪v,(x • R + y • T) w⟫ = ⟪(x • R + y • T) v,w⟫ := by
  constructor
  · intro z hz
    have hne := norm_pos_iff.mp hz.2.1
    have hreg := hz.2.2.2 _ _ (hR.equation _ hne) (hT.equation _ hne)
    refine ⟨_,hreg,mem_span_pair.mpr ⟨x,y,rfl⟩,?_⟩
    have hh := (norm_add_le _ _).trans (add_le_add
      (response_piece hR hu hu' hx (forcing z)) (response_piece hT ht ht' hy (forcing z)))
    have hh' := mul_le_mul_of_nonneg_left hz.2.2.1 (exp_pos (p.b/2*s.N)).le
    have hb := scale_pos B
    apply le_trans _ hroom
    apply (mul_le_mul_of_nonneg_left (hh.trans (add_le_add hh' hh'))
      (show 0 ≤ 4*upperScale B by positivity)).trans
    exact le_of_eq (by unfold Sample.N; ring)
  · intro v w
    simp only [LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,hR.symmetric,hT.symmetric]

theorem response_single (s : Sample B) (ω : s.Ω) (hroom : frequencyRoom B p s.N)
    {R : Operator s.n} (hR : ResponseOp (s.normalized ω) K A R)
    (hu : 0 < u) (hu' : A*err (p.b/2) s.N ≤ u) (hx : x ∈ phaseBand u) :
    s.admissiblePhase ω p K q (x • R) ∧ ∀ v w, ⟪v,(x • R) w⟫ = ⟪(x • R) v,w⟫ := by
  have h0 : 0 ∈ phaseBand u := abs_le.mp (by rw [abs_zero]; positivity)
  simpa only [zero_smul,add_zero] using
    response_pair (q := q) s ω hroom hR hR hu hu hu' hu' hx h0
end TwoPoint
