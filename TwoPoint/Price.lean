import TwoPoint.Delocalization

/-! A common version of (5.13) suitable for the transfer step in §7.
The two distances are clipped above by one, and the second is identically
one in a single test. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint
variable {B L K t u a b A C c : ℝ} {j : ℕ}

namespace Sample
variable (m : Sample B)
def clipped (x : ℝ) (ω : m.Ω) := min 1 (m.poleDistance ω x)
theorem clipped_measurable (x : ℝ) : Measurable (m.clipped x) :=
  measurable_const.min (m.distance_measurable x)
theorem clipped_power {ω : m.Ω} {x : ℝ} (h : 0 < m.clipped x ω) :
    m.offSpectrum ω x ∧ (m.clipped x ω)^(-7/8:ℝ) = m.poleScale ω x^(7/8:ℝ) := by
  have ho := (m.distance_pos ω x).mp (lt_min_iff.mp h).2
  have hp := zero_lt_one.trans_le (m.scale_one ω x)
  refine ⟨ho,?_⟩
  unfold clipped
  rw [← m.scale_inv ω x ho,inv_rpow hp.le,neg_div,rpow_neg hp.le,inv_inv]

def Priced (S : Set m.Data) (D E : m.Ω → ℝ) (d P C c : ℝ) :=
  ∃ (X : Set m.Ω) (Z : m.Ω → ℝ), m.μ.real X ≤ C*err c m.N ∧ Moment m.μ Z C ∧
    ∀ ω ∉ X, 0 < D ω → 0 < E ω → ∀ a,
      (m.law.cols m.n).real (m.columnSection S ω a) ≤
        d*P^6*(D ω*E ω)^(-7/8:ℝ)*Z ω + C*err c m.N
end Sample

structure Prices (B L : ℝ) (j : ℕ) where
  b : ℝ
  C : ℝ
  c : ℝ
  hC : 1 ≤ C
  hc : 0 < c
  rows : ∀ s : Sample B, s.μ.real {ω | ¬ Delocalized (s.normalized ω) b} ≤ C*err c s.N
  columns : ∀ᶠ n : ℝ in atTop, ∀ m : Sample B, m.N = n → ∀ N : ℝ, 0 < N →
    (∀ l t, |√m.N*l| ≤ L*m.N → err c m.N ≤ t → t ≤ 1 →
      m.Priced (m.columnCheck N b l t) (m.clipped (√m.N*l)) (fun _ => 1) t (m.N^j) C c) ∧
    (∀ l r t u, |√m.N*l| ≤ L*m.N → |√m.N*r| ≤ L*m.N → √m.N*l ≠ √m.N*r →
      err c m.N ≤ t → t ≤ 1 → err c m.N ≤ u → u ≤ 1 →
      m.Priced (m.commonCheck N b l r t u) (m.clipped (√m.N*l)) (m.clipped (√m.N*r))
        (t*u) (m.N^j*(sep (√m.N*l) (√m.N*r))⁻¹) C c)

theorem moment_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hC : 0 ≤ C) : Moment μ (fun _ => C) C := by
  refine ⟨fun _ => hC,memLp_const _,?_⟩
  rw [integral_const,probReal_univ,one_smul,← rpow_mul hC]
  norm_num

theorem Moment.scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (h : Moment μ Z C) (ha : 0 ≤ a) (hA : a*C ≤ A) :
    Moment μ (fun ω => a*Z ω) A := by
  refine ⟨fun ω => mul_nonneg ha (h.nonneg ω),h.mem.const_mul _,?_⟩
  simp_rw [fun ω => mul_rpow ha (h.nonneg ω) (z := 128)]
  rw [integral_const_mul,mul_rpow (by positivity)
    (integral_nonneg fun ω => rpow_nonneg (h.nonneg ω) _),← rpow_mul ha]
  rw [show (128:ℝ)*(1/128) = 1 by norm_num,rpow_one]
  exact (mul_le_mul_of_nonneg_left h.norm ha).trans hA

theorem ColumnSetup.prices (R : ColumnSetup B K) (hLK : L ≤ K) : Nonempty (Prices B L 1) := by
  refine ⟨⟨R.P.b,R.C,R.c,R.hC,R.hc,R.rows,?_⟩⟩
  filter_upwards [room_eventually B R.P.p] with n hn
  rintro m rfl N hN
  have hm := m.positive
  have hk := mul_le_mul_of_nonneg_right hLK hm.le
  let X := {ω | ¬ m.goodBounded R.P K ω}
  have hX := R.minor m hn
  have hC := R.pos
  constructor
  · intro l t hl ht _
    refine ⟨X,_,hX,moment_const m.μ hC.le,?_⟩
    intro ω hω hd _ z
    obtain ⟨ho,hp⟩ := m.clipped_power hd
    apply (R.quad₁ m ω (not_not.mp hω) hN (hl.trans hk) ho ht z).trans
    rw [mul_one,hp,pow_one]
    have h₁ : m.N^(5/2:ℝ) ≤ m.N^6 := by
      convert Real.rpow_le_rpow_of_exponent_le m.one (by norm_num : (5/2:ℝ) ≤ (6:ℕ)) using 1
      rw [rpow_natCast]
    have ht' := (err_pos _ _).trans_le ht
    have hS := zero_lt_one.trans_le (m.scale_one ω (√m.N*l))
    apply add_le_add _ le_rfl
    rw [mul_comm R.C,mul_comm (m.N^(5/2:ℝ))]
    gcongr
  · intro l r t u hl hr hne ht _ hu _
    refine ⟨X,_,hX,moment_const m.μ hC.le,?_⟩
    intro ω hω hd he z
    obtain ⟨ho,hp⟩ := m.clipped_power hd
    obtain ⟨ho',hp'⟩ := m.clipped_power he
    apply (R.quad₂ m ω (not_not.mp hω) hN (hl.trans hk) (hr.trans hk) hne ho ho' ht hu z).trans
    have hS := zero_lt_one.trans_le (m.scale_one ω (√m.N*l))
    have hT := zero_lt_one.trans_le (m.scale_one ω (√m.N*r))
    rw [mul_rpow hd.le he.le,hp,hp',← mul_rpow hS.le hT.le,pow_one,mul_pow]
    have ht' := (err_pos _ _).trans_le ht
    have hu' := (err_pos _ _).trans_le hu
    have h₁ := pow_le_pow_right₀ m.one (by decide : 5 ≤ 6)
    have h₂ := pow_le_pow_right₀ (sep_cost hne) (by decide : 2 ≤ 6)
    apply add_le_add _ le_rfl
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) (by positivity))
        (mul_pos ht' hu').le) (by positivity)) hC.le)
    exact le_of_eq (by ring)
end TwoPoint
