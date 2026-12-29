import TwoPoint.BulkPrices

/-! Competition of the linear and quadratic tests in the bulk. The
128th moment supplies the mean cost without further independence. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint.BulkCharges
variable {B K M l t : ℝ} {R : ColumnSetup B K} {W : WindowCounts B M}
variable (D : BulkCharges R W) (s m : Sample B)

theorem bulk_test (hn : m.n+1 = s.n) (hlaw : m.law = s.law)
    (hm : m.N+1 = s.N) (hroom : frequencyRoom B R.P.p m.N)
    (ht : err D.c m.N ≤ t) (ht' : t ≤ 1)
    (hprice : m.Priced (m.columnCheck s.N R.P.b l t) (m.clipped (√m.N*l))
      (fun _ => 1) t (m.N^0) D.C D.c) :
    Tested m (s.μ.real (s.hit (√s.N*l) t) - 8*D.C*(t+err (D.c/2) s.N)) t (8*D.C) := by
  obtain ⟨X,Z,hX,hZ,hp⟩ := hprice
  have hs := s.positive
  have hc := D.positive
  have he := err_pos D.c m.N
  have ht₀ := he.trans_le ht
  have hr := comparable_roots m.one hm
  let Y := {ω | ¬ m.goodBounded R.P K ω}
  let H := D.C*t+D.C*err D.c m.N
  let U := fun ω => Z ω+D.C
  let T := fun ω => m.poleScale ω (√m.N*l)
  have hH : 0 ≤ H := by unfold H; positivity
  have hZT : Integrable Z m.μ := hZ.mem.integrable (by norm_num)
  have hu : Integrable U m.μ := hZT.add (integrable_const D.C)
  have hu₀ (ω) : 0 ≤ U ω := add_nonneg (hZ.nonneg _) hc.le
  have hw (ω) : 0 < T ω := zero_lt_one.trans_le (m.scale_one _ _)
  have hA : 4/3*(∫ ω, U ω ∂m.μ) ≤ 8*D.C := by
    have h : (∫ ω, Z ω ∂m.μ) ≤ D.C := by
      simpa only [Measure.restrict_univ,probReal_univ,one_rpow,mul_one]
        using holder_cell hZ Set.univ
    unfold U
    rw [integral_add hZT (integrable_const _),integral_const,probReal_univ,one_smul]
    linarith
  have h := tested_fiber m (m.columnCheck_measurable s.N R.P.b l t)
    (X ∪ Y) (integrable_const H) (fun _ => hH) hu hu₀ hw ht₀.le hA
    (s.single_deletion m hn hlaw R.P.b l t) (by
      intro ω hω a
      have hg : m.goodBounded R.P K ω := not_not.mp fun h => hω (Or.inr h)
      have hw' := hw ω
      have hu' := hu₀ ω
      have hlin := D.base_error m.positive.le
      rcases le_or_gt (m.poleDistance ω (√m.N*l)) t with hd|hd
      · have hnear := (R.near m ω hg hs hr ht' hd a).trans
          (add_le_add (mul_le_mul_of_nonneg_right D.max_cost ht₀.le) hlin)
        exact ⟨hnear.trans (le_add_of_nonneg_left (by positivity)),
          hnear.trans (le_add_of_nonneg_left (by positivity))⟩
      have h₁ : 0 < m.clipped (√m.N*l) ω := lt_min one_pos (ht₀.trans hd)
      have h₂ := hp ω (fun h => hω (Or.inl h)) h₁ one_pos a
      rw [mul_one,(m.clipped_power h₁).2,pow_zero,one_pow,mul_one,mul_comm _ (Z ω)] at h₂
      have hh : D.C*err D.c m.N ≤ H := le_add_of_nonneg_left (by positivity)
      exact ⟨h₂.trans (add_le_add (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hc.le) (show 0 ≤ t*T ω^(7/8:ℝ) by positivity)) hh),
        (R.far₁ m ω hg hs hr ht₀.le hd a).trans
          (add_le_add (mul_le_mul_of_nonneg_right
            (D.max_cost.trans (le_add_of_nonneg_left (hZ.nonneg ω))) (inv_nonneg.mpr hw'.le))
            (hlin.trans hh))⟩)
  rw [integral_const,probReal_univ,one_smul] at h
  apply tested_mono h _ le_rfl le_rfl
  apply sub_le_sub_left
  have hY : m.μ.real Y ≤ D.C*err D.c m.N :=
    (R.minor m hroom).trans (D.base_error m.positive.le)
  have h₀ := (R.rows s).trans (D.base_error s.positive.le)
  have hm' := mul_le_mul_of_nonneg_left (lower_dimension_err D.hc hm m.one) hc.le
  have hs' := mul_le_mul_of_nonneg_left
    (err_mono (show D.c/2 ≤ D.c by linarith [D.hc]) s.positive.le) hc.le
  unfold H
  linarith [measureReal_union_le (μ := m.μ) X Y,mul_pos hc ht₀,mul_pos hc (err_pos (D.c/2) s.N)]
end TwoPoint.BulkCharges
