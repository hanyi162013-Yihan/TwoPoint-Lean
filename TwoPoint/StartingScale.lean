import TwoPoint.CountWindows

/-! Simultaneous version of §5.1. The two locations are allowed to
coincide. The maximum scale is of order the dimension and failure
there has exponentially small probability. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.WindowCounts
variable {B K x y : ℝ} (W : WindowCounts B K) (s : Sample B)

def upper := W.C+W.r⁻¹
def scaleRate := W.c*W.r/2

theorem upper_pos : 0 < W.upper := add_pos (zero_lt_one.trans_le W.hC) (inv_pos.mpr W.hr)
theorem scaleRate_pos : 0 < W.scaleRate := div_pos (mul_pos W.hc W.hr) (by norm_num)

theorem dyadic {ω : s.Ω} {L : ℕ} (hl : 1 ≤ L) (hL : L ≤ W.r*s.N)
    (h : ∀ k : ℕ, L ≤ k → k ≤ W.r*s.N → CountWindow (s.eig ω) x k W.c W.C) :
    s.BulkScale ω x W.r W.c W.upper L := by
  have hp := W.hr
  have hC := zero_lt_one.trans_le W.hC
  have hj (j : ℕ) (hu : (L:ℝ)*2^j ≤ W.r*s.N) :
      CountWindow (s.eig ω) x ((L:ℝ)*2^j) W.c W.C := by
    have hn : L ≤ L*2^j := Nat.le_mul_of_pos_right _ (by positivity)
    have hh := h (L*2^j) hn (by exact_mod_cast hu)
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hh
  refine ⟨by exact_mod_cast hl,hL,?_,fun j ht => (hj j ht).2⟩
  intro j
  rcases le_total ((L:ℝ)*2^j) (W.r*s.N) with h'|h'
  · apply (hj j h').1.trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have ht : (pointCount (s.eig ω) x ((L:ℝ)*2^j):ℝ) ≤ s.N := by
    unfold pointCount
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  apply ht.trans
  have hk := mul_le_mul_of_nonneg_left h' (inv_pos.mpr hp).le
  rw [inv_mul_cancel_left₀ hp.ne'] at hk
  exact hk.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity))

theorem starting_scale (hn : 2/W.r ≤ s.N) (hx : |x| ≤ K*s.N) (hy : |y| ≤ K*s.N) :
    ∃ (X : Set s.Ω) (Z : s.Ω → ℝ), s.μ.real X ≤ 6*W.C*err W.scaleRate s.N ∧
      Moment s.μ Z (scaleMoment (6*W.C) W.c) ∧ (∀ ω, 1 ≤ Z ω) ∧
      ∀ ω ∉ X, ∃ L : ℝ, L^6 ≤ Z ω ∧ s.BulkScale ω x W.r W.c W.upper L ∧
        s.BulkScale ω y W.r W.c W.upper L := by
  let M := ⌊W.r*s.N⌋₊
  let E := fun z (k : ℕ) => {ω | ¬ CountWindow (s.eig ω) z k W.c W.C}
  let F := fun k => E x k ∪ E y k
  have hr := W.hr
  have hc := W.hc
  have hC := zero_lt_one.trans_le W.hC
  have h₁ : 2 ≤ W.r*s.N := by linarith [(div_le_iff₀ hr).mp hn]
  have h₂ : (M:ℝ) ≤ W.r*s.N := Nat.floor_le (by linarith)
  have h₃ : W.r*s.N < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hM : 1 ≤ M := by exact_mod_cast (show 1 ≤ (M:ℝ) by linarith)
  have hF (k : ℕ) (hk : k ≤ M) : s.μ.real (F k) ≤ 6*W.C*err W.c k := by
    by_cases hzero : k = 0
    · rw [hzero,Nat.cast_zero,err,mul_zero,exp_zero,mul_one]
      exact measureReal_le_one.trans (by linarith [W.hC])
    have hp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hkm : (k:ℝ) ≤ W.r*s.N := (Nat.cast_le.mpr hk).trans h₂
    apply (measureReal_union_le _ _).trans
    exact (add_le_add (W.bound s _ _ hx hp hkm) (W.bound s _ _ hy hp hkm)).trans_eq (by ring)
  obtain ⟨Z,hZ,hZ',hz⟩ := scale_majorant (by positivity : 0 < 6*W.C) hc F
    (fun k hk => hF k hk.le)
  refine ⟨F M,Z,?_,hZ,hZ',?_⟩
  · apply (hF M le_rfl).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    unfold scaleRate
    linarith [mul_le_mul_of_nonneg_left (by linarith : W.r*s.N/2 ≤ M) hc.le]
  intro ω hω
  obtain ⟨L,hL,hl,hlz,hh⟩ := last_failure hM hω (hZ' ω) (hz ω)
  have hu : (L:ℝ) ≤ W.r*s.N := (Nat.cast_le.mpr hl).trans h₂
  refine ⟨L,hlz,W.dyadic s hL hu ?_,W.dyadic s hL hu ?_⟩
  · intro k hk hk'
    exact not_not.mp (fun h => hh k hk (Nat.le_floor hk') (Or.inl h))
  · intro k hk hk'
    exact not_not.mp (fun h => hh k hk (Nat.le_floor hk') (Or.inr h))
end TwoPoint.WindowCounts
