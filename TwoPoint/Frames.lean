import TwoPoint.Rectangular
import TwoPoint.Cells

/-! §§12–13. Independent-copy identity, restoration of lost powers at
small singular values, and the packing estimate from a second moment. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint
variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem independent_square (Q : Ω → ℝ) (t : ℝ) :
    (∫ x, exp (-Q x/t^2) ∂μ)^2 =
      ∫ z, exp (-(Q z.1 + Q z.2)/t^2) ∂μ.prod μ := by
  rw [sq,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← exp_add]
  congr 1
  ring

/-- A deficit of k directions loses exactly t^(rk), even for k=2d. -/
theorem deficit_identity {r d l k : ℕ} (hk : k ≤ 2*d) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    t^(r*(2*d-k))*exp (-c*l*k)*t^(2*r*l) =
      t^(2*r*(d+l))*(exp (-c*l)/t^r)^k := by
  rw [div_pow, ← mul_div_assoc, eq_div_iff (by positivity), ← Real.exp_nat_mul,
    mul_comm (k:ℝ), ← pow_mul]
  calc
    _ = t^(r*(2*d-k) + 2*r*l + r*k) * exp (-c*l*k) := by rw [pow_add,pow_add]; ring
    _ = _ := by
      have he : r*(2*d-k) + 2*r*l + r*k = 2*r*(d+l) := by
        have h := congrArg (fun j : ℕ => r*j) (Nat.sub_add_cancel hk)
        simp only [mul_add] at h
        nlinarith
      rw [he]

theorem geometric_restoration (r d l : ℕ) {t c : ℝ} (ht : 0 < t)
    (hcut : exp (-c*l)/t^r ≤ 1/2) :
    (∑ k ∈ range (2*d+1), t^(r*(2*d-k))*exp (-c*l*k)*t^(2*r*l)) ≤
      2*t^(2*r*(d+l)) := by
  let q := exp (-c*l)/t^r
  have hq : 0 ≤ q := by unfold q; positivity
  have hs : (∑ k ∈ range (2*d+1), q^k) ≤ 2 := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := 2*d+1)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    refine (sum_le_sum (s := range (2*d+1))
      (fun k _ => pow_le_pow_left₀ hq hcut k)).trans ?_
    norm_num at h
    exact h
  rw [mul_comm (2:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ t^(2*r*(d+l))))
  rw [mul_sum]
  exact sum_le_sum fun k hk => (deficit_identity (Nat.le_of_lt_succ (mem_range.mp hk)) ht c).le

/-- A finite-rank sum in the form obtained after conditioning on X,
with the common exponential-in-dimension constants collected into A. -/
theorem second_moment_sum (r d l : ℕ) {t c A M E : ℝ} (ht : 0 < t)
    (hcut : exp (-c*l)/t^r ≤ 1/2) (hA : 0 ≤ A)
    (he : E ≤ A*t^(2*r*(d+l)))
    (h : M ≤ E + ∑ k ∈ range (2*d+1),
      A*(t^(r*(2*d-k))*exp (-c*l*k)*t^(2*r*l))) :
    M ≤ 3*A*t^(2*r*(d+l)) := by
  rw [← mul_sum] at h
  linarith [mul_le_mul_of_nonneg_left (geometric_restoration r d l ht hcut) hA]

/-- Count a separated family using the mass of the disjoint retained
parts of its cubes. The exceptional set is removed once globally. -/
theorem frame_packing (N : Finset ι) (cube : ι → Set Ω) (bad : Set Ω) (G : Ω → ℝ)
    {m T M δ : ℝ} (hm : 0 < m) (ht : 0 < T)
    (hdis : (N : Set ι).PairwiseDisjoint cube) (hmeas : ∀ i ∈ N, MeasurableSet (cube i))
    (hmass : ∀ i ∈ N, m ≤ μ.real (cube i)) (hbad : μ.real bad ≤ δ)
    (hg : Integrable (fun ω => G ω^2) μ)
    (hlev : ∀ i ∈ N, ∀ ω ∈ cube i, ω ∉ bad → T ≤ G ω)
    (hM : (∫ ω, G ω^2 ∂μ) ≤ M) :
    (N.card:ℝ) ≤ (δ + M/T^2)/m := by
  have hu : (N.card:ℝ)*m ≤ μ.real (⋃ i ∈ N, cube i) := by
    rw [measureReal_biUnion_finset hdis hmeas (fun _ _ => measure_ne_top _ _)]
    simpa using (sum_le_sum hmass)
  have hs : (⋃ i ∈ N, cube i) ⊆ bad ∪ {ω | T^2 ≤ G ω^2} := by
    intro ω hw
    obtain ⟨i,hi,hω⟩ := Set.mem_iUnion₂.mp hw
    by_cases h : ω ∈ bad
    · exact Or.inl h
    exact Or.inr (pow_le_pow_left₀ ht.le (hlev i hi ω hω h) 2)
  have hp := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω => sq_nonneg (G ω))) hg (T^2)
  rw [le_div_iff₀ hm]
  apply hu.trans
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add hbad
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hp.trans hM

theorem separated_to_cover {X : Type*} [PseudoMetricSpace X] (S : Set X) (N : Finset X)
    {r : ℝ} (maximal : ∀ x ∈ S, (∀ y ∈ N, r < dist x y) → False) :
    ∀ x ∈ S, ∃ y ∈ N, dist x y ≤ r := by
  intro x hx
  by_contra! h
  exact maximal x hx h

theorem cube_disjoint {X : Type*} [PseudoMetricSpace X] {x y : X} {t : ℝ}
    (h : 4*t < dist x y) : Disjoint (Metric.closedBall x (2*t)) (Metric.closedBall y (2*t)) := by
  rw [Set.disjoint_left]
  intro z hx hy
  rw [Metric.mem_closedBall,dist_comm] at hx
  rw [Metric.mem_closedBall] at hy
  linarith [dist_triangle x z y]

theorem level_cost {t C D L : ℝ} (ht : 0 < t) (hL : 0 < L) (n : ℕ) :
    (C/(L^2*t))^n*(D*L*t)^n = (C*D/L)^n := by
  rw [← mul_pow]
  congr 1
  field_simp

theorem coordinate_cost {q C L : ℝ} (hq : 0 < q) (_hC : 0 < C) (n k : ℕ)
    (hk : k ≤ n) : (C/q)^(n-k+2)*(L*q)^n = C^(n-k+2)*L^n*q^k/q^2 := by
  rw [div_pow,mul_pow,pow_add q,pow_add C]
  have he : q^n = q^(n-k)*q^k := by rw [← pow_add,Nat.sub_add_cancel hk]
  rw [he]
  field_simp

end TwoPoint
