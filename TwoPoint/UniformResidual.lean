import TwoPoint.SecondDistance

/-! Uniformity in the two coefficients in (10.1). -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint

def coeffRange (K d : ℝ) := (K^2+1)/d * (K+1) + (K^2+1)

theorem coeff_range {n : ℕ} {w : Vec n} {H : Vec n →ₗ[ℝ] Vec n}
    {K d a b : ℝ} (hw : ‖w‖ = 1) (hK : 0 < K) (hd : 0 < d)
    (hH : ∀ x, ‖H x‖ ≤ K*‖x‖) (h : ∀ t : ℝ, d ≤ ‖H w-t • w‖)
    (hr : ‖residual H w a b‖ ≤ 1) :
    |a| ≤ coeffRange K d ∧ |b| ≤ coeffRange K d := by
  have h₁ := hH w
  rw [hw,mul_one] at h₁
  have h₂ : ‖H (H w)‖ ≤ K^2 := (hH _).trans (by rw [sq]; gcongr)
  have hu : ‖a • H w + b • w‖ ≤ K^2+1 := by
    rw [show a • H w + b • w = H (H w) - residual H w a b by unfold residual; module]
    exact (norm_sub_le _ _).trans (add_le_add h₂ hr)
  let U := (K^2+1)/d
  have ha : |a| ≤ U := by
    by_cases h0 : a = 0
    · rw [h0,abs_zero]; unfold U; positivity
    apply (le_div_iff₀ hd).mpr
    apply (mul_le_mul_of_nonneg_left (h (-b/a)) (abs_nonneg a)).trans
    rw [← Real.norm_eq_abs,← norm_smul,smul_sub,smul_smul,
      show a*(-b/a) = -b by field_simp,neg_smul,sub_neg_eq_add]
    exact hu
  have hb : |b| ≤ K^2+1+U*K := by
    have h' := norm_sub_le (a • H w + b • w) (a • H w)
    rw [add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hw,mul_one] at h'
    exact h'.trans (add_le_add hu (mul_le_mul ha h₁ (norm_nonneg _) ((abs_nonneg _).trans ha)))
  change |a| ≤ U*(K+1)+(K^2+1) ∧ |b| ≤ U*(K+1)+(K^2+1)
  have hu' := (abs_nonneg _).trans ha
  constructor <;> nlinarith [sq_nonneg K]

theorem residual_net {n : ℕ} {w : Vec n} {H : Vec n →ₗ[ℝ] Vec n}
    {K d ρ : ℝ} (hw : ‖w‖ = 1) (hK : 0 < K) (hd : 0 < d)
    (hH : ∀ x, ‖H x‖ ≤ K*‖x‖) (h : ∀ t : ℝ, d ≤ ‖H w-t • w‖)
    (N : Finset ℝ) (hN : ∀ x, |x| ≤ coeffRange K d →
      ∃ y ∈ N, |x-y| < ρ/(2*(K+1))) {a b : ℝ}
    (hr : ‖residual H w a b‖ ≤ min 1 (ρ/2)) :
    ∃ x ∈ N, ∃ y ∈ N, ‖residual H w x y‖ ≤ ρ := by
  have h₀ := (le_min_iff.mp hr)
  obtain ⟨ha,hb⟩ := coeff_range hw hK hd hH h h₀.1
  obtain ⟨x,hx,hax⟩ := hN a ha
  obtain ⟨y,hy,hby⟩ := hN b hb
  have h₁ := hH w
  rw [hw,mul_one] at h₁
  refine ⟨x,hx,y,hy,?_⟩
  have he : residual H w x y = residual H w a b + ((a-x) • H w + (b-y) • w) := by
    unfold residual
    module
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add h₀.2 (norm_add_le _ _)).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hw,mul_one]
  have ht := mul_le_mul hax.le h₁ (norm_nonneg _) ((abs_nonneg _).trans hax.le)
  have hq : ρ/(2*(K+1))*(K+1) = ρ/2 := by field_simp
  linarith

variable {B : ℝ}
def Stable (s : Sample B) (w : Vec s.n) (K d ρ : ℝ) (ω : s.Ω) :=
  (∀ x, ‖s.normalized ω x‖ ≤ K*‖x‖) ∧
  (∀ t : ℝ, d ≤ ‖s.normalized ω w-t • w‖) ∧
  ∀ a b : ℝ, ρ ≤ ‖residual (s.normalized ω) w a b‖

theorem stable_tail (B : ℝ) :
    ∃ K d ρ : ℝ, 0 < K ∧ 0 < d ∧ 0 < ρ ∧
      Bound B fun s p z => ∃ w : Vec s.n, ‖w‖ = 1 ∧
        p = s.μ.real {ω | ¬ Stable s w K d ρ ω} ∧ z = 0 := by
  let K := 2*threshold B
  let d := blockRate B/2
  have hK : 0 < K := by unfold K threshold; positivity
  have hd : 0 < d := by unfold d; exact half_pos (blockRate_pos _)
  obtain ⟨C,hC,c,hc,h⟩ := first_distance B
  obtain ⟨ρ,hρ,D,hD,e,he,h'⟩ := fixed_residual B
  obtain ⟨N,hN⟩ := scalar_net (coeffRange K d) (show 0 < ρ/(2*(K+1)) by positivity)
  have hD' : 0 < D := by linarith
  let b := min 4 (min c e)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨K,d,min 1 (ρ/2),hK,hd,by positivity,
    2+C+N.card*(N.card*D),by linarith [show 0 ≤ (N.card:ℝ)*(N.card*D) by positivity],b,hb,?_⟩
  rintro s _ _ ⟨w,hw,rfl,rfl⟩
  let O := {ω | K*√s.N < ‖s.op ω‖}
  let L := {ω | ∃ t : ℝ, ‖s.normalized ω w-t • w‖ ≤ d}
  let E := fun x y => {ω | ‖residual (s.normalized ω) w x y‖ ≤ ρ}
  have hs : {ω | ¬ Stable s w K d (min 1 (ρ/2)) ω} ⊆
      O ∪ (L ∪ ⋃ x ∈ N, ⋃ y ∈ N, E x y) := by
    intro ω hω
    by_contra hbad
    have ho : ‖s.op ω‖ ≤ K*√s.N := le_of_not_gt fun ht => hbad (Or.inl ht)
    have hu := normalized_upper s ω ho
    have hl : ∀ t : ℝ, d ≤ ‖s.normalized ω w-t • w‖ :=
      fun t => le_of_not_gt fun ht => hbad (Or.inr (Or.inl ⟨t,ht.le⟩))
    apply hω
    refine ⟨hu,hl,fun x y => le_of_not_gt fun hr => ?_⟩
    obtain ⟨u,hu',v,hv,hv'⟩ := residual_net hw hK hd hu hl N hN hr.le
    exact hbad (Or.inr (Or.inr (Set.mem_iUnion₂.mpr
      ⟨u,hu',Set.mem_iUnion₂.mpr ⟨v,hv,hv'⟩⟩)))
  have ho : s.μ.real O ≤ 2*err b s.N := (op_tail s).trans
    (mul_le_mul_of_nonneg_left (err_mono (min_le_left _ _) s.positive.le) (by norm_num))
  have hl : s.μ.real L ≤ C*err b s.N := by
    have ht := h s (s.μ.real L) 0 ⟨w,hw,rfl,rfl⟩
    rw [zero_add] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (err_mono
      ((min_le_right _ _).trans (min_le_left _ _)) s.positive.le) (by linarith))
  have hxy : ∀ x y, s.μ.real (E x y) ≤ D*err b s.N := by
    intro x y
    have ht := h' s (s.μ.real (E x y)) 0 ⟨w,x,y,hw,rfl,rfl⟩
    rw [zero_add] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (err_mono
      ((min_le_right _ _).trans (min_le_right _ _)) s.positive.le) hD'.le)
  have hx : ∀ x, s.μ.real (⋃ y ∈ N, E x y) ≤ N.card*(D*err b s.N) := by
    intro x
    apply (measureReal_biUnion_finset_le _ _).trans
    simpa using sum_le_sum (s := N) (fun y _ => hxy x y)
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add ho ((measureReal_union_le _ _).trans (add_le_add hl
    ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum (fun x _ => hx x)))))).trans
  simp only [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)
end TwoPoint
