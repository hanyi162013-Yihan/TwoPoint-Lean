import TwoPoint.StepTransfer

/-! Bounded-window parts of Propositions 1.1 and 6.1, Proposition 6.2,
Theorem 1.4, the full-spectrum estimate in Corollary 1.5, and simplicity.
All are conditional only on the regularity assertion of Theorem 3.1. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint
variable {B L M : ℝ}

def ArithmeticInput (B : ℝ) := ∀ K : ℝ, 2*threshold B ≤ K → Theorem31 B K

namespace ArithmeticInput
variable (H : ArithmeticInput B)
include H

theorem setup (L : ℝ) : ∃ K : ℝ, L < K ∧ Nonempty (ColumnSetup B K) := by
  let K := max (L+1) (2*threshold B)
  have h : 2*threshold B ≤ K := le_max_right _ _
  exact ⟨K,lt_of_lt_of_le (by linarith : L < L+1) (le_max_left _ _),
    column_setup h (lemma21 B) (H _ h)⟩

theorem tests (hL : 0 < L) : SeedTests B L 1 ∧ EqualTests B L (L+1) := by
  obtain ⟨K,hK,⟨R⟩⟩ := H.setup (L+1)
  exact ⟨R.seed hL (by linarith),R.equal hL (by linarith) hK.le⟩

theorem start (hL : 0 < L) : StartOne B L := seed_bounded (H.tests hL).1

theorem equal (hL : 0 < L) : StartTwo B L :=
  equal_of_tests (H.tests hL).2 (H.start (by linarith))

theorem prices (M : ℝ) : Nonempty (Prices B M 1) := by
  obtain ⟨K,hK,⟨R⟩⟩ := H.setup M
  exact R.prices hK.le

theorem averages (hL : 0 < L) (hl : L < M) :
    Averaged (single B M 1) (single B L 1) ∧ Averaged (double B M 1) (double B L 1) := by
  obtain ⟨R⟩ := H.prices M
  exact R.averaged hL hl (H.start (hL.trans hl))

theorem one (hL : 0 < L) : One B L 38 := by
  have win : Window 1 L := ⟨hL,Or.inr rfl⟩
  apply single_linear (r := 1) (k := 38)
  exact bootstrap (F := fun x => single B x 1) (k := 2) win (fun _ => single_valid)
    (fun _ _ hx _ hxy => transfer_of_averaged single_valid (H.averages hx.1 hxy).1)
    (by norm_num : (0:ℝ) < 8/15) one_six (fun _ hx => bounded_start (H.start hx.1))

theorem theorem14 : Theorem14 B := by
  intro K hK
  have win : Window 1 K := ⟨hK,Or.inr rfl⟩
  apply double_linear (r := 1) (k := 74)
  exact bootstrap (F := fun x => double B x 1) (k := 38) win (fun _ => double_valid)
    (fun _ _ hx _ hxy => transfer_of_averaged double_valid (H.averages hx.1 hxy).2)
    (by norm_num : (0:ℝ) < 1/2) pair_six (fun _ hx => double_start (H.one hx.1))

theorem full : FullGap B ∧ Simplicity B :=
  full_from_arithmetic (H _ (by linarith))

theorem paper : (∀ L, 0 < L → Paper.oneEstimate B L 38) ∧
    (∀ L, 0 < L → Paper.pairEstimate B L 74 74) ∧ Paper.fullGaps B ∧ Simplicity B :=
  ⟨fun _ h => Paper.oneEstimate_of (H.one h),fun L h => Paper.pairEstimate_of (H.theorem14 L h),
    Paper.fullGaps_of H.full.1,H.full.2⟩
end ArithmeticInput
end TwoPoint
