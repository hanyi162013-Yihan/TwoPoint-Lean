import TwoPoint.Main
import TwoPoint.NormBound
import TwoPoint.Like
import TwoPoint.ArithmeticLike
import TwoPoint.Seeds
import TwoPoint.Averaging

/-! Entry point for the conditional formalization. The fields describe
the estimates needed before the balancing and iteration arguments. -/
namespace TwoPoint

structure ColumnInputs (B : ℝ) : Prop where
  arithmetic : Theorem31 B (2*threshold B)
  seed : ∀ r K, Window r K → SeedTests B K r
  equal : ∀ K, 0 < K → EqualTests B K (K+1)
  single : ∀ r K K', Window r K → Window r K' → K < K' →
    Averaged (TwoPoint.single B K' r) (TwoPoint.single B K r)
  double : ∀ r K K', Window r K → Window r K' → K < K' →
    Averaged (TwoPoint.double B K' r) (TwoPoint.double B K r)

variable {B : ℝ}

theorem ColumnInputs.toInputs (I : ColumnInputs B) : Inputs B where
  norm := ⟨2*threshold B, by unfold threshold; positivity,norm_bound B⟩
  like := like_of_arithmetic I.arithmetic
  bulkSeed K hK hK' := seed_bulk (I.seed 0 K ⟨hK,Or.inl ⟨rfl,hK'⟩⟩)
  boundedSeed K hK := seed_bounded (I.seed 1 K ⟨hK,Or.inr rfl⟩)
  equalRadii K hK := equal_of_tests (I.equal K hK)
    (seed_bounded (I.seed 1 (K+1) ⟨by linarith,Or.inr rfl⟩))
  singleStep r K K' h h' lt := transfer_of_averaged single_valid (I.single r K K' h h' lt)
  doubleStep r K K' h h' lt := transfer_of_averaged double_valid (I.double r K K' h h' lt)

theorem from_columns (I : ColumnInputs B) : Results B := from_inputs I.toInputs

/-- Short route to the full-spectrum conclusion, independent of the
bulk estimates, of the product theorem and of the transfer assumptions. -/
theorem full_from_tests {K : ℝ} (hK : 0 ≤ K) (N : NormBound B K)
    (L : LikeBound B) (O : SeedTests B K 1) (O' : SeedTests B (K+1) 1)
    (T : EqualTests B K (K+1)) : FullGap B ∧ Simplicity B := by
  have F := full_gap hK N L (seed_bounded O) (equal_of_tests T (seed_bounded O'))
  exact ⟨F,simplicity F⟩

/-- Only Theorem 3.1 and three bounded-window tests remain
in this implication. The matrix norm is controlled from the entry law. -/
theorem full_from_columns (L : Theorem31 B (2*threshold B))
    (O : SeedTests B (2*threshold B) 1) (O' : SeedTests B (2*threshold B+1) 1)
    (T : EqualTests B (2*threshold B) (2*threshold B+1)) :
    FullGap B ∧ Simplicity B :=
  full_from_tests (by unfold threshold; positivity) (norm_bound B) (like_of_arithmetic L) O O' T
end TwoPoint
