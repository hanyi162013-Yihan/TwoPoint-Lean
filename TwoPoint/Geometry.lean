import TwoPoint.SpanPolynomial
/-! §6.3. The argument via rectangular finite differences supplies
uniform separation, a bound after rotating the frame, and spread. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint.Uniform
variable {n k : ℕ} {H : Operator n} {w v : Vec n} {L : Submodule ℝ (Vec n)}
  {B C K D d δ η : ℝ}

def coeffBudget (C K D : ℝ) (k : ℕ) := max ((1+K)^k) (D*(C+K)^k)

theorem SolutionSpace.probe (h : SolutionSpace H w K k L)
    (hC : 0 < C) (hK : 0 ≤ K) (hD : 0 < D) (hH : ∀ x, ‖H x‖ ≤ C*‖x‖)
    (hc : Controlled H w k D) (hv : v ∈ L) (hu : ‖v‖ = 1) :
    ∃ f g, CoeffBound k (coeffBudget C K D k) f ∧
      CoeffBound k (coeffBudget C K D k) g ∧ testPoly H k v w f g = 0 := by
  obtain ⟨l,hl,ha,hs⟩ := h.product
  obtain ⟨f,hf,he⟩ := chain_coeff H hK l ha
  rw [hl] at hf he
  obtain ⟨g,hg⟩ := (Kry H w k).neg_mem (hs v hv)
  refine ⟨f,g,fun i hi => (hf i hi).trans (le_max_left _ _),?_,?_⟩
  · intro i hi
    apply (hc g i hi).trans
    apply le_trans _ (le_max_right _ _)
    rw [hg,norm_neg]
    have hp := chain_bound H hC hK hH l ha v
    rw [hl,hu,mul_one] at hp
    exact mul_le_mul_of_nonneg_left hp hD.le
  rw [testPoly,← he,hg,add_neg_cancel]

def Geometry (K d M δ η : ℝ) (k : ℕ) : OpProperty := fun H w =>
  ∀ L, SolutionSpace H w K k L →
    (∀ v ∈ L, d ≤ ‖w-v‖) ∧ MapControl H w L M ∧
      ∀ v ∈ L, ‖v‖ = 1 → dispersed v δ η

theorem geometry_typical (B : ℝ) (k : ℕ) (hC : 0 < C) (hK : 0 ≤ K) :
    ∃ d M δ η : ℝ, 0 < d ∧ 0 < M ∧ 0 < δ ∧ 0 < η ∧ Typical B C (Geometry K d M δ η k) := by
  obtain ⟨D,hD,h⟩ := uniform_control B hC k
  obtain ⟨a,ha,hg⟩ := gap_of_control hC hD h
  have hp : 0 < coeffBudget C K D k := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨δ,η,hδ,hη,hs⟩ := monic_spread B k hC hp
  let d := a/(C+K)^k
  have hd : 0 < d := by unfold d; positivity
  have hh : Typical B C (fun H w => Controlled H w k D ∧ PowerGap H w k a) :=
    h.combine hg (fun _ _ _ _ hc ht => ⟨hc,ht⟩)
  refine ⟨d,C+2*(C/d),δ,η,hd,by positivity,hδ,hη,hh.combine hs ?_⟩
  intro n H w hw hH hu hS L hL
  have he : ∀ x ∈ L, d ≤ ‖w-x‖ := fun _ hx => hL.distance hC hK hH hu.2 hx
  refine ⟨he,linear_coefficients hw hd hC hH he (fun _ hv => hL.invariant hv),?_⟩
  intro v hv hv'
  obtain ⟨f,g,hf,hg,ht⟩ := hL.probe hC hK hD hH hu.1 hv hv'
  exact hS v f g hv' hf hg ht

theorem proposition63 (B : ℝ) (k : ℕ) (hK : 0 ≤ K) :
    ∃ d M δ η A a : ℝ, 0 < d ∧ 0 < M ∧ 0 < δ ∧ 0 < η ∧ 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ N : ℝ in atTop, ∀ m : Sample B, m.N = N → ∀ w : Vec m.n, ‖w‖ = 1 →
      ∃ E : Set m.Ω, m.μ.real E ≤ A*err a N ∧
      ∀ x ∉ E, ‖m.op x‖ ≤ 2*threshold B*√m.N ∧ Geometry K d M δ η k (m.normalized x) w := by
  have hC : 0 < 2*threshold B := by unfold threshold; positivity
  obtain ⟨d,M,δ,η,hd,hM,hδ,hη,A,a,hA,ha,h⟩ := geometry_typical B k hC hK
  refine ⟨d,M,δ,η,A+2,min a 4,hd,hM,hδ,hη,by linarith,by positivity,?_⟩
  filter_upwards [h] with N hN
  rintro m rfl w hw
  obtain ⟨E,hE,hh⟩ := hN m rfl w hw
  refine ⟨E ∪ {x | 2*threshold B*√m.N < ‖m.op x‖},?_,?_⟩
  · rw [add_mul]
    exact (measureReal_union_le _ _).trans (add_le_add
      (hE.trans (mul_le_mul_of_nonneg_left (err_mono (min_le_left _ _) m.positive.le) hA))
      ((op_tail m).trans (mul_le_mul_of_nonneg_left
        (err_mono (min_le_right _ _) m.positive.le) (by norm_num))))
  intro x hx
  have ho : ‖m.op x‖ ≤ 2*threshold B*√m.N := le_of_not_gt fun h => hx (Or.inr h)
  exact ⟨ho,hh x (fun h => hx (Or.inl h)) (normalized_upper m x ho)⟩
end TwoPoint.Uniform
