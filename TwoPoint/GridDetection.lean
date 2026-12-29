import TwoPoint.GridTests

/-! The deterministic family detects frames from the small singular
subspace. Its cardinality can be paid by a fraction of the row gain. -/
noncomputable section
open Real Finset
namespace TwoPoint
variable {n k l : ℕ} {η C c : ℝ}

def HasSmallFrame (P : Fin l → Col n) (k : ℕ) (s : ℝ) :=
  ∃ V : Fin n → Vec k, IsFrame V ∧ testLoss V P ≤ s*l*k

namespace Rounding

theorem detect_frame (hn : 0 < n) (hl : 0 < l) (hk : 0 < k) (hk' : k ≤ n)
    (hη : 0 < η) (hη' : η ≤ 1/42) (hC : 0 < C) (hcost : 192*C*η^2 ≤ c/8)
    {P : Fin l → Col n} (hp : hsEnergy P ≤ C*l*n) (hf : HasSmallFrame P k (c/16)) :
    ∃ U ∈ gridTests n k η, testLoss U P ≤ c*l*k/4 := by
  obtain ⟨V,hV,hsmall⟩ := hf
  let h := η/√(n:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hs : h^2 * (n:ℝ) = η^2 := by
    unfold h
    rw [div_pow,sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  let z := coordinates h V
  obtain ⟨b,hb,ht⟩ := rounding_exists z hn hk' P (by positivity : 0 < 96*k*(C*l*n))
    (mul_le_mul_of_nonneg_left hp (by positivity))
  let F := noise z b
  have he : h^2*energy F ≤ k/4 := by
    apply (mul_le_mul_of_nonneg_left (noise_energy z b) (sq_nonneg h)).trans
    rw [← mul_assoc,hs]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : η^2 ≤ 1/4) (Nat.cast_nonneg k)).trans_eq
      (by ring)
  have ho : h*‖analysisMap F‖ ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left hb hh.le).trans
    have ht' : h*√(n:ℝ) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨h₁,h₂⟩ := frame_test hV he hh.le ho
  refine ⟨V+h • F,?_,(test_perturb V F h P).trans ?_⟩
  · have hg : grid h (fun q => edge (z q) (b q)) = V+h • F := grid_eq V hh b
    rw [← hg] at h₁ h₂ ⊢
    exact grid_mem _ hn hη h₁ h₂
  · apply (add_le_add (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*h^2))).trans
    rw [show 2*h^2*(96*(k:ℝ)*(C*l*n)) = 192*C*η^2*l*k by rw [← hs]; ring]
    linarith [mul_le_mul_of_nonneg_right hcost (by positivity : 0 ≤ (l:ℝ)*k)]

theorem gridCost_pos (hη : 0 < η) : 0 < gridCost η := by unfold gridCost; positivity

theorem pay_grid (k : ℕ) (hη : 0 < η) (htall : (n:ℝ) ≤ c/(4*gridCost η)*l) :
    ((gridTests n k η).card:ℝ) ≤ exp (c*l*k/4) := by
  have hd := gridCost_pos hη
  apply (gridTests_card n k hη).trans
  apply (pow_le_pow_left₀ hd.le (show gridCost η ≤ exp (gridCost η) by
    linarith [add_one_le_exp (gridCost η)]) (n*k)).trans
  rw [← exp_nat_mul,Nat.cast_mul,exp_le_exp]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at htall
  linarith [mul_le_mul_of_nonneg_right htall (Nat.cast_nonneg k)]
end Rounding
end TwoPoint
