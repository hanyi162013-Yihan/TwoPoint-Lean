import TwoPoint.RawFrame

/-! Proposition 12.4. The exceptional-set exponent is chosen after the
moment constant, uniformly for one or two columns. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint
variable {B C s α δ K m A : ℝ}

def momentFactor (B s m : ℝ) := 3*momentCost s (torusCost B m)

theorem momentFactor_pos (B s m : ℝ) : 0 < momentFactor B s m := by
  unfold momentFactor momentCost
  positivity

theorem RectangleControl.proposition124 (H : RectangleControl B C s α)
    (hK : 0 < K) (hm : 0 < m) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℝ in atTop, ∀ {d l r : ℕ}, N = (d:ℝ)+l →
      δ*N ≤ d → N ≤ 2*l → ((d+d:ℕ):ℝ) ≤ α*l → 0 < r → r ≤ 2 →
      ∃ E : Set (Fin d → Vec r), MeasurableSet E ∧ (gaussianColumns d r).real E ≤ err A N ∧
      ∀ (ν : EntryLaw B) (t : ℝ), err b N ≤ t →
      (∫ Z in goodRegion l N K m E, rawWeight ν N t Z ^ 2 ∂frameLaw d l r) ≤
        (momentFactor B s m*t)^(2*r*(d+l)) := by
  obtain ⟨b₀,hb₀,hgood⟩ := lemma123 B hK hm hδ hA
  have hc := jointRate_pos B
  let b := min b₀ (min (δ/4) (jointRate B/16))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ δ/4 ∧ b ≤ jointRate B/16 := le_min_iff.mp (min_le_right _ _)
  refine ⟨b,hb,?_⟩
  filter_upwards [hgood,eventually_gt_atTop 0,eventually_ge_atTop (8/jointRate B)]
    with N hgood' hN hn
  intro d l r he hd hl htall hr₀ hr
  obtain ⟨E,hE,hμ,hreg⟩ := hgood' hr₀ hr hd
  refine ⟨E,hE,hμ,?_⟩
  intro ν t ht
  have htp := (err_pos _ _).trans_le ht
  have hp := momentFactor_pos B s m
  have ht' := (err_mono (show b ≤ b₀ from min_le_left _ _) hN.le).trans ht
  have hcut := frame_cutoffs hδ hb hb'.1 hb'.2 hr he hN hd hl hn ht
  apply integrated_moment ν hN hE (by positivity)
  intro G hx hG
  apply (H.fixed_moment ν _ (hreg G hx hG t ht').1 (by unfold torusCost; positivity)
    htall hN htp hl hcut.1 hcut.2).trans
  have hdl : 0 < d+l := by exact_mod_cast (show (0:ℝ) < d+l by linarith)
  have h₃ : (3:ℝ) ≤ 3^(2*r*(d+l)) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (show 1 ≤ 2*r*(d+l) by exact Nat.succ_le_of_lt (by positivity))
  unfold momentFactor
  rw [mul_assoc 3 (momentCost _ _),mul_pow 3]
  exact mul_le_mul_of_nonneg_right h₃ (by unfold momentCost; positivity)

end TwoPoint
