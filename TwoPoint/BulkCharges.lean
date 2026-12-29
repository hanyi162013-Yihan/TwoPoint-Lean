import TwoPoint.StartingScale

/-! Pay the two deterministic factors in (5.14) with a common
random majorant. These constants are independent of the two centers. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint
variable {B K M : ℝ}

structure BulkCharges (R : ColumnSetup B K) (W : WindowCounts B M) where
  C : ℝ
  c : ℝ
  U : ℝ
  hU : 0 < U
  hC : R.C+6*W.C ≤ C
  hU' : U ≤ C
  hM : U*scaleMoment (6*W.C) W.c ≤ C
  h₁ : R.P.cost B (bulkRate R.P B W.c W.r) 1 * (1+5*W.upper) ≤ U
  h₂ : R.P.cost B (bulkRate R.P B W.c W.r) 2 * (1+5*W.upper) ≤ U
  hc : 0 < c
  hr : c ≤ R.c
  hs : c ≤ W.scaleRate
  hd : c ≤ R.P.rate B (bulkRate R.P B W.c W.r)

theorem bulk_charges (R : ColumnSetup B K) (W : WindowCounts B M) :
    Nonempty (BulkCharges R W) := by
  let d := bulkRate R.P B W.c W.r
  have hd : 0 < d := bulkRate_pos _ _ W.hc W.hr
  let U := max (R.P.cost B d 1 * (1+5*W.upper)) (R.P.cost B d 2 * (1+5*W.upper))
  have hu : 0 < U := lt_of_lt_of_le
    (mul_pos (zero_lt_one.trans_le (R.P.cost_one B d 1))
      (by have := W.upper_pos; positivity)) (le_max_left _ _)
  let C := max (R.C+6*W.C) (max U (U*scaleMoment (6*W.C) W.c))
  let c := min R.c (min W.scaleRate (R.P.rate B d))
  exact ⟨⟨C,c,U,hu,le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),le_max_left _ _,le_max_right _ _,
    lt_min R.hc (lt_min W.scaleRate_pos (R.P.rate_pos B hd)),min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩⟩

namespace BulkCharges
variable {R : ColumnSetup B K} {W : WindowCounts B M} (D : BulkCharges R W)
variable {L Z g n k : ℝ}

theorem max_cost : R.C ≤ D.C :=
  (le_add_of_nonneg_right (by linarith [W.hC] : 0 ≤ 6*W.C)).trans D.hC
theorem one : 1 ≤ D.C := R.hC.trans D.max_cost
theorem positive : 0 < D.C := zero_lt_one.trans_le D.one

theorem base_error (hn : 0 ≤ n) : R.C*err R.c n ≤ D.C*err D.c n :=
  mul_le_mul D.max_cost (err_mono D.hr hn) (err_pos _ _).le D.positive.le

theorem box_error (hn : 0 ≤ n) (hk : 0 ≤ k) (hu : k*(1+5*W.upper) ≤ D.U) :
    k*err (R.P.rate B (bulkRate R.P B W.c W.r)) n ≤ D.C*err D.c n := by
  have h₁ : k ≤ D.C := (le_mul_of_one_le_right hk (by linarith [W.upper_pos] :
    1 ≤ 1+5*W.upper)).trans (hu.trans D.hU')
  exact mul_le_mul h₁ (err_mono D.hd hn) (err_pos _ _).le D.positive.le

theorem one_charge (hk : 0 ≤ k) (hu : k*(1+5*W.upper) ≤ D.U)
    (hl : 1 ≤ L) (hz : L^6 ≤ Z) :
    k*(√(1+5*W.upper)*√L)*L^2 ≤ D.U*Z := by
  have h₁ : 1 ≤ 1+5*W.upper := by linarith [W.upper_pos]
  have h₂ := zero_lt_one.trans_le hl
  have h₃ := zero_lt_one.trans_le h₁
  have hh : L*L^2 ≤ Z := by
    rw [show L*L^2 = L^3 by ring]
    exact (pow_le_pow_right₀ hl (by decide : 3 ≤ 6)).trans hz
  apply le_trans (b := k*((1+5*W.upper)*L)*L^2)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul (sqrt_le_iff.mpr ⟨h₃.le,by nlinarith⟩) (sqrt_le_iff.mpr ⟨h₂.le,by nlinarith⟩) (sqrt_nonneg _) h₃.le) hk) (sq_nonneg _)
  rw [← mul_assoc k,mul_assoc (k*_)]
  exact mul_le_mul hu hh (by positivity) D.hU.le

theorem two_charge (hk : 0 ≤ k) (hu : k*(1+5*W.upper) ≤ D.U)
    (hl : 1 ≤ L) (hz : L^6 ≤ Z) (hg : 1 ≤ g) :
    k*(√(1+5*W.upper)*√L)^2*(L^2*g)^2 ≤ g^6*(D.U*Z) := by
  have h₁ : 0 < 1+5*W.upper := by linarith [W.upper_pos]
  have h₂ := zero_lt_one.trans_le hl
  have h₃ := zero_lt_one.trans_le hg
  rw [mul_pow,sq_sqrt h₁.le,sq_sqrt h₂.le]
  apply le_trans _ (mul_le_mul (pow_le_pow_right₀ hg (by decide : 2 ≤ 6))
    (mul_le_mul hu ((pow_le_pow_right₀ hl (by decide : 5 ≤ 6)).trans hz)
      (by positivity) D.hU.le) (by positivity) (by positivity))
  exact le_of_eq (by ring)

theorem charges (s : Sample B) (hroom : frequencyRoom B R.P.p s.N)
    (hn : 2/W.r ≤ s.N) {x y : ℝ} (hx : |x| ≤ M*s.N) (hy : |y| ≤ M*s.N) :
    ∃ (X : Set s.Ω) (Z : s.Ω → ℝ), s.μ.real X ≤ D.C*err D.c s.N ∧
      Moment s.μ (fun ω => D.U*Z ω) D.C ∧
      ∀ ω ∉ X, s.goodBounded R.P K ω ∧ ∃ L : ℝ, L^6 ≤ Z ω ∧
        s.BulkScale ω x W.r W.c W.upper L ∧ s.BulkScale ω y W.r W.c W.upper L := by
  obtain ⟨Y,Z,hY,hZ,_,h⟩ := W.starting_scale s hn hx hy
  let E := {ω | ¬ s.goodBounded R.P K ω}
  refine ⟨E ∪ Y,Z,?_,hZ.scale D.hU.le D.hM,fun ω hω =>
    ⟨not_not.mp fun he => hω (Or.inl he),h ω (fun hy => hω (Or.inr hy))⟩⟩
  apply (measureReal_union_le E Y).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right D.hC (err_pos D.c s.N).le)
  rw [add_mul]
  exact add_le_add ((R.minor s hroom).trans (mul_le_mul_of_nonneg_left
    (err_mono D.hr s.positive.le) R.pos.le)) (hY.trans (mul_le_mul_of_nonneg_left
    (err_mono D.hs s.positive.le) (by linarith [W.hC])))
end BulkCharges
end TwoPoint
