import TwoPoint.RowAverage

/-! A failure following a successful descent is bounded by the expected
row costs, with no dimension factor. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint.Sample
variable {B K r δ a v x : ℝ} {J : ℕ} (s : Sample B)

theorem residual_sum (ω : s.Ω) (x v : ℝ) (y : ℂ) :
    s.N * ‖s.stieltjes ω x v + y‖ ≤ ∑ j, ‖s.diagGreen ω x v j + y‖ := by
  have he : ∑ j, (s.diagGreen ω x v j + y) =
      (s.N:ℂ) * (s.stieltjes ω x v + y) := by
    rw [sum_add_distrib,s.diag_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add]
    simp [N]
  apply le_trans _ (norm_sum_le _ _)
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.positive]

theorem pass_if_small (P : Interior K r δ a) (hK : K < 2) (hx : |x| ≤ K*s.N)
    (hv : 0 < v) (hJ : s.N ≤ stepHeight v J) (hu : stepHeight v J ≤ 2*s.N)
    (ω : s.Ω) (hp : s.past ω x r v J)
    (H : ∀ j : Fin s.n, 0 < (keep j).card)
    (hm : ∑ j, s.rowMass x j (H j) a v J ω ≤ s.N*(r*δ/6)) :
    s.passes ω x r v := by
  let z := spectralPoint s.N x v
  let y := (z+s.stieltjes ω x v)⁻¹
  have hz : |z.re| ≤ K := by
    change |x/s.N| ≤ K
    rw [abs_div,abs_of_pos s.positive,div_le_iff₀ s.positive]
    exact hx
  have h₁ : 0 ≤ z.im := (div_pos hv s.positive).le
  have h₂ : z.im ≤ 2 := (div_le_iff₀ s.positive).mpr ((step_ge hv J).trans hu)
  apply P.bounds hz hK h₁ h₂ (s.stieltjes_nonneg ω x hv) (s.past_bounds ω x P hv hJ hp).2
  apply le_of_mul_le_mul_left _ s.positive
  apply (s.residual_sum ω x v y).trans
  apply (sum_le_sum (s := univ) fun j _ => s.row_residual x P ω j (H j) hv hJ hp).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  have hr := P.radius
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3/r))).trans
  change s.N * (δ/2) + _ ≤ _
  exact le_of_eq (by field_simp; ring)

theorem first_failure_tail (P : Interior K r δ a) (hK : K < 2) (hx : |x| ≤ K*s.N)
    (hn : 2 ≤ s.n) (hv : 1 ≤ v) (hv' : 4/a ≤ v) (hc : 4/rowRate B 4 a ≤ v)
    (hJ : s.N ≤ stepHeight v J) (hu : stepHeight v J ≤ 2*s.N) :
    s.μ.real {ω | ¬ s.passes ω x r v ∧ s.past ω x r v J} ≤
      (12/(r*δ/6))*err (rowRate B 4 a) v := by
  have H : ∀ j : Fin s.n, 0 < (keep j).card := by
    intro j
    rw [keep_card]
    omega
  let F := fun j => s.rowMass x j (H j) a v J
  have hr := P.radius
  have hd := P.error
  rw [div_mul_eq_mul_div]
  apply row_markov s.pos s.μ F (by positivity)
    (fun _ => exceptionalMass_integrable _ _ _)
    (fun _ _ => exceptionalMass_nonneg _ _ _ _)
    (fun j => s.row_mass_bound x j (H j) P.threshold hv hv' hc hu)
  rintro ω ⟨hf,hp⟩
  exact le_of_not_gt fun h => hf
    (s.pass_if_small P hK hx (by linarith) hJ hu ω hp H h.le)
end TwoPoint.Sample
