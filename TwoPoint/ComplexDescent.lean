import TwoPoint.SemicircleRoot

/-! Strengthen the height descent to retain the approximation to the
complex root at every successful height. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {B K r δ a v x ε : ℝ} {J : ℕ}

namespace Sample
variable (s : Sample B)

def closeRoot (ω : s.Ω) (x r v ε : ℝ) := s.passes ω x r v ∧
  ‖s.stieltjes ω x v - semicircle (spectralPoint s.N x v)‖ ≤ ε

theorem close_if_small (P : Interior K r δ a) (hδ : (5+1/r)*δ ≤ ε*r)
    (hK : K < 2) (hx : |x| ≤ K*s.N)
    (hv : 0 < v) (hJ : s.N ≤ stepHeight v J) (hu : stepHeight v J ≤ 2*s.N)
    (ω : s.Ω) (hp : s.past ω x r v J)
    (H : ∀ j : Fin s.n, 0 < (keep j).card)
    (hm : ∑ j, s.rowMass x j (H j) a v J ω ≤ s.N*(r*δ/6)) :
    s.closeRoot ω x r v ε := by
  refine ⟨s.pass_if_small P hK hx hv hJ hu ω hp H hm,?_⟩
  let z := spectralPoint s.N x v
  let y := (z+s.stieltjes ω x v)⁻¹
  have hz : |z.re| ≤ K := by
    change |x/s.N| ≤ K
    rw [abs_div,abs_of_pos s.positive,div_le_iff₀ s.positive]
    exact hx
  have h₁ : 0 < z.im := div_pos hv s.positive
  have h₂ : z.im ≤ 2 := (div_le_iff₀ s.positive).mpr ((step_ge hv J).trans hu)
  refine P.accurate hK hz h₁ h₂ (s.stieltjes_nonneg ω x hv)
    (s.past_bounds ω x P hv hJ hp).2 ?_ hδ
  apply le_of_mul_le_mul_left _ s.positive
  apply (s.residual_sum ω x v y).trans
  apply (sum_le_sum (s := univ) fun j _ => s.row_residual x P ω j (H j) hv hJ hp).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  have hr := P.radius
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3/r))).trans
  change s.N * (δ/2) + _ ≤ _
  exact le_of_eq (by field_simp; ring)

theorem first_complex_tail (P : Interior K r δ a) (hδ : (5+1/r)*δ ≤ ε*r)
    (hK : K < 2) (hx : |x| ≤ K*s.N)
    (hn : 2 ≤ s.n) (hv : 1 ≤ v) (hv' : 4/a ≤ v) (hc : 4/rowRate B 4 a ≤ v)
    (hJ : s.N ≤ stepHeight v J) (hu : stepHeight v J ≤ 2*s.N) :
    s.μ.real {ω | ¬ s.closeRoot ω x r v ε ∧ s.past ω x r v J} ≤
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
    (s.close_if_small P hδ hK hx (by linarith) hJ hu ω hp H h.le)

end Sample

theorem Sample.complex_descent (s : Sample B) (P : Interior K r δ a)
    (hδ : (5+1/r)*δ ≤ ε*r) (hK : K < 2)
    (hx : |x| ≤ K*s.N) (hv : startHeight B a ≤ v) (h : v ≤ s.N) :
    s.μ.real {ω | ¬ s.closeRoot ω x r v ε} ≤
      (12/(r*δ/6))/(1-exp (-(rowRate B 4 a))) * err (rowRate B 4 a) v := by
  obtain ⟨hv₂,hv'⟩ := max_le_iff.mp hv
  obtain ⟨ha,hc⟩ := max_le_iff.mp hv'
  have hn : 2 ≤ s.n := by exact_mod_cast hv₂.trans h
  have hv₀ : 0 < v := by linarith
  obtain ⟨J,hJ,hu⟩ := height_top hv₀ h
  let E := fun k => {ω | ¬ s.closeRoot ω x r (stepHeight v k) ε}
  have hr := P.radius
  have hd := P.error
  have h₀ : E 0 = {ω | ¬ s.closeRoot ω x r v ε} := by simp [E,stepHeight]
  rw [← h₀,div_mul_eq_mul_div]
  apply first_failure s.μ E J (by positivity)
    (rowRate_pos B (by norm_num) P.threshold) (by linarith : 1 ≤ v)
  intro k hk
  have he : stepHeight (stepHeight v k) (J-k) = stepHeight v J := by
    rw [step_step,Nat.add_sub_of_le hk]
  have hvk := step_ge hv₀ k
  apply le_trans _ (s.first_complex_tail P hδ hK hx hn (by linarith : 1 ≤ stepHeight v k)
    (ha.trans hvk) (hc.trans hvk) (J := J-k) (he.symm ▸ hJ) (he.symm ▸ hu))
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨hf,hp⟩
  refine ⟨hf,?_⟩
  intro l hl hl'
  rw [step_step]
  exact (not_not.mp (hp (k+l) (by omega) (by omega))).1

end TwoPoint
