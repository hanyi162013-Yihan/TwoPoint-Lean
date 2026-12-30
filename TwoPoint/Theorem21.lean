import TwoPoint.WeightedRestriction
/-! The second assertion of Theorem 2.1, with arbitrary prescribed
positive order. We take the full set and constant weights for this part. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint.Uniform
variable {n k q : ℕ} {B K p l L b c : ℝ} {H : Operator n} {w v : Vec n}

def Coordinates (H : Operator n) (k : ℕ) (c : ℝ) :=
  ∀ v : Vec n, ‖v‖ = 1 → ∀ a : ℝ, H v = a • v →
    ((univ.filter (fun i => |v i| < c/√(n:ℝ))).card:ℝ) ≤ (n:ℝ)/(4*k)

def EigenBound (B : ℝ) (k : ℕ) :=
  ∃ c C a : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < a ∧ ∀ s : Sample B,
    s.μ.real {x | ¬ Coordinates (s.normalized x) k c} ≤ C*err a s.N

theorem few_coordinates (hn : 0 < n) (hk : 0 < k) (hc : 0 < c)
    (hm : ∀ J : Finset (Fin n), 1/(2*k:ℝ)/2*n ≤ J.card → c ≤ ‖cut J v‖) :
    ((univ.filter (fun i => |v i| < (c/2)/√(n:ℝ))).card:ℝ) ≤ (n:ℝ)/(4*k) := by
  let J := univ.filter (fun i => |v i| < (c/2)/√(n:ℝ))
  by_contra! h
  have hn' : 0 < (n:ℝ) := by positivity
  have hj : 1/(2*k:ℝ)/2*n ≤ J.card := by
    rw [show 1/(2*k:ℝ)/2*n = (n:ℝ)/(4*k) by field_simp; norm_num]
    exact h.le
  have h₁ := pow_le_pow_left₀ hc.le (hm J hj) 2
  rw [cut_sq] at h₁
  have h₂ : ∑ i ∈ J, (v i)^2 ≤ ∑ _i ∈ J, ((c/2)/√(n:ℝ))^2 := by
    refine sum_le_sum fun i hi => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (mem_filter.mp hi).2.le _
  rw [sum_const,nsmul_eq_mul] at h₂
  have hj' : (J.card:ℝ) ≤ n := by exact_mod_cast ((card_le_univ J).trans_eq (Fintype.card_fin n))
  have ht := h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right hj' (sq_nonneg _)))
  rw [div_pow,sq_sqrt hn'.le,mul_div_cancel₀ _ hn'.ne'] at ht
  nlinarith

theorem eigen_bound (B : ℝ) (hk : 0 < k) : EigenBound B k := by
  let p := 1/(2*k:ℝ)
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := by
    unfold p
    exact (div_le_one (by positivity)).mpr (by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk])
  have ht : 0 ≤ 2*threshold B := by unfold threshold; positivity
  obtain ⟨b,c,C,a,_,hc,hC,ha,h⟩ := Many.typical_spans B 1 ht hp zero_lt_one zero_lt_one
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨c/2,max C (err a T)⁻¹,a,half_pos hc,hC.trans (le_max_left _ _),ha,?_⟩
  intro s
  rcases le_total T s.N with hn|hn
  · have hI : p*s.N ≤ ((univ : Finset (Fin s.n)).card:ℝ) := by
      rw [card_univ,Fintype.card_fin]
      exact mul_le_of_le_one_left s.positive.le hp'
    obtain ⟨E,hE,he⟩ := hT s.N hn s rfl s.probe s.probe_unit univ (fun _ => 1) hI
      (fun _ _ => ⟨le_rfl,le_rfl⟩)
    apply le_trans _ (hE.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (err_pos _ _).le))
    apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    by_contra hh
    apply hx
    intro v hv t ht'
    obtain ⟨ho,hs⟩ := he x hh
    have hu := normalized_upper s x ho v
    rw [ht',norm_smul,Real.norm_eq_abs,hv,mul_one,mul_one] at hu
    have hg : Summand (s.normalized x) s.probe (2*threshold B) v :=
      ⟨t,0,hu,by rw [ht',zero_smul,add_zero]⟩
    exact few_coordinates s.pos hk hc (hs v hg.single hv).1
  exact measureReal_le_one.trans (small_dimension ha hC hn)

theorem theorem21 (B : ℝ) (hk : 0 < k) (hK : 0 ≤ K) (hp : 0 < p) (hl : 0 < l)
    (hL : 0 < L) : WeightedRestriction B K p l L k ∧ EigenBound B k :=
  ⟨weighted_restriction B k hK hp hl hL,eigen_bound B hk⟩

end TwoPoint.Uniform
