import TwoPoint.Arithmetic
import TwoPoint.LocalLaw

/-! Lattice entropy by exponential weights. This gives a common
cardinality bound for rounding in §11 and lattice directions in §13. -/
noncomputable section
open Real Finset
namespace TwoPoint
variable {a R : ℝ} {ι : Type*} [Fintype ι]

theorem lattice_weight_half (S : Finset ℤ) (ha : 0 < a)
    (h : Set.InjOn Int.natAbs (S : Set ℤ)) :
    ∑ z ∈ S, exp (-a*|(z:ℝ)|) ≤ 1+1/a := by
  let f := fun n : ℕ => exp (-a)^n
  have he (z : ℤ) : exp (-a*|(z:ℝ)|) = f z.natAbs := by
    have hz : |(z:ℝ)| = (z.natAbs:ℝ) := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    rw [hz,mul_comm,exp_nat_mul]
  simp_rw [he]
  rw [← sum_image h]
  let N := S.image Int.natAbs
  have hs : N ⊆ range (N.sup id+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  have ha' := exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold f; positivity)).trans
  apply (show ∑ i ∈ range (N.sup id+1), f i ≤ 1/(1-exp (-a)) by
    simpa [f] using geom_sum_Ico_le_of_lt_one (m := 0) (n := N.sup id+1) (exp_pos _).le ha').trans
  rw [div_le_iff₀ (sub_pos.mpr ha'),exp_neg]
  field_simp
  linarith [add_one_le_exp a]

theorem lattice_weight (S : Finset ℤ) (ha : 0 < a) :
    ∑ z ∈ S, exp (-a*|(z:ℝ)|) ≤ 2*(1+1/a) := by
  have h₁ : Set.InjOn Int.natAbs (↑(S.filter fun z => 0 ≤ z) : Set ℤ) := by
    intro i hi j hj he
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  have h₂ : Set.InjOn Int.natAbs (↑(S.filter fun z => ¬ 0 ≤ z) : Set ℤ) := by
    intro i hi j hj he
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  rw [← sum_filter_add_sum_filter_not S (fun z => 0 ≤ z),two_mul]
  exact add_le_add (lattice_weight_half _ ha h₁) (lattice_weight_half _ ha h₂)

theorem lattice_l1 (z : ι → ℤ) (hR : 0 < R)
    (h : ∑ i, (z i:ℝ)^2 ≤ Fintype.card ι*R^2) :
    ∑ i, |(z i:ℝ)| ≤ Fintype.card ι*R := by
  have h₁ := sum_le_sum (s := univ) fun i _ =>
    show 2*R*|(z i:ℝ)| ≤ (z i:ℝ)^2+R^2 by
      nlinarith [sq_abs (z i:ℝ),sq_nonneg (|(z i:ℝ)|-R)]
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h₁
  apply le_of_mul_le_mul_left _ hR
  linarith

theorem lattice_count (S : Finset (ι → ℤ)) (hR : 0 < R)
    (h : ∀ z ∈ S, ∑ i, (z i:ℝ)^2 ≤ Fintype.card ι*R^2) :
    (S.card:ℝ) ≤ (exp 1*(2*(1+R)))^Fintype.card ι := by
  classical
  let d := Fintype.card ι
  let A := fun i => S.image (fun z => z i)
  let f := fun (_ : ι) (z : ℤ) => exp (-(1/R)*|(z:ℝ)|)
  have hs : S ⊆ Fintype.piFinset A :=
    fun z hz => Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hz
  have hb (z : ι → ℤ) (hz : z ∈ S) : exp (-(d:ℝ)) ≤ ∏ i, f i (z i) := by
    unfold f
    rw [← exp_sum,← mul_sum,exp_le_exp,neg_mul,neg_le_neg_iff,one_div,
      inv_mul_le_iff₀ hR,mul_comm]
    exact lattice_l1 z hR (h z hz)
  have hu : (∑ z ∈ S, ∏ i, f i (z i)) ≤ (2*(1+R))^d := by
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ =>
      (exp_pos _).le)).trans
    rw [← prod_univ_sum A f]
    have hi (i : ι) : ∑ z ∈ A i, f i z ≤ 2*(1+R) := by
      simpa [f] using lattice_weight (A i) (by positivity : 0 < 1/R)
    simpa [d,f] using prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg fun _ _ => (exp_pos _).le)
      (fun i _ => hi i)
  have hh := (sum_le_sum hb).trans hu
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hh
  rw [mul_pow,← exp_nat_mul,mul_one,mul_comm]
  exact hh
end TwoPoint
