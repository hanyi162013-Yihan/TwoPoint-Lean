import TwoPoint.BulkSeed

/-! The mathematical reduction of all six statements to two inputs:
Theorem 3.1 on regular spans and Lemma 4.1 on local counts. -/
noncomputable section
namespace TwoPoint
variable {B L M : ℝ} {j : ℕ}

namespace ArithmeticInput
variable (H : ArithmeticInput B) (F : LocalCounts B)
include H F

theorem bulk_inputs (hM : 0 < M) (hm : M < 2) :
    Nonempty (Prices B M 0) ∧ ∀ L, 0 < L → L < M → SeedTests B L 0 := by
  obtain ⟨K,hK,⟨R⟩⟩ := H.setup M
  obtain ⟨W⟩ := F.windows hM hm
  obtain ⟨D⟩ := bulk_charges R W
  exact ⟨⟨D.prices hK.le⟩,fun _ => D.seed hK.le⟩

theorem all_seeds (win : Window j L) : SeedTests B L j := by
  obtain ⟨hL,⟨rfl,hu⟩|rfl⟩ := win
  · exact (H.bulk_inputs F (M := (L+2)/2) (by linarith) (by linarith)).2 L hL (by linarith)
  · exact (H.tests hL).1

theorem all_steps (w : Window j L) (w' : Window j M) (hlt : L < M) :
    Averaged (single B M j) (single B L j) ∧ Averaged (double B M j) (double B L j) := by
  obtain ⟨hM,⟨rfl,hu⟩|rfl⟩ := w'
  · obtain ⟨P⟩ := (H.bulk_inputs F hM hu).1
    exact P.averaged w.1 hlt (H.start hM)
  · exact H.averages w.1 hlt

theorem columns : ColumnInputs B where
  arithmetic := H _ le_rfl
  seed _ _ := H.all_seeds F
  equal _ h := (H.tests h).2
  single _ _ _ w w' h := (H.all_steps F w w' h).1
  double _ _ _ w w' h := (H.all_steps F w w' h).2
end ArithmeticInput

theorem from_structure (H : ArithmeticInput B) (F : LocalCounts B) : Results B :=
  from_columns (H.columns F)

theorem Paper.from_structure (H : ArithmeticInput B) (F : LocalCounts B) :
    Paper.Statements B := Paper.of_results (TwoPoint.from_structure H F)
end TwoPoint
