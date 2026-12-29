import TwoPoint.RowSelection
import TwoPoint.CubeGeometry

/-! Block coordinates for real frames and a deterministic form of
Lemma 12.1. These coordinates are also used in the comparison lemma. -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n r : ℕ} {δ η p : ℝ}

def frameColumn (V : Fin n → Vec r) (j : Fin r) := column (fun i => V i j)

def splitFrame (D : Finset (Fin n)) (V : Fin n → Vec r) : RawFrame D.card Dᶜ.card r :=
  (trimRows D (√(n:ℝ) • V),fun j => √(n:ℝ) • cut Dᶜ (frameColumn V j))

theorem splitFrame_sub (D : Finset (Fin n)) (V W : Fin n → Vec r) :
    splitFrame D V - splitFrame D W = splitFrame D (V-W) := by
  apply Prod.ext
  · funext i
    change √(n:ℝ) • V (idx D i) - √(n:ℝ) • W (idx D i) = √(n:ℝ) • (V (idx D i)-W (idx D i))
    rw [smul_sub]
  · funext j
    have he : frameColumn (V-W) j = frameColumn V j-frameColumn W j := rfl
    change √(n:ℝ) • cut Dᶜ (frameColumn V j) - √(n:ℝ) • cut Dᶜ (frameColumn W j) =
      √(n:ℝ) • cut Dᶜ (frameColumn (V-W) j)
    rw [he,map_sub,smul_sub]

theorem splitFrame_size (D : Finset (Fin n)) (V : Fin n → Vec r) :
    frameSize (splitFrame D V) = n*energy V := by
  have he : energy (splitFrame D V).1 = (n:ℝ)*∑ i ∈ D, ‖V i‖^2 := by
    simp only [splitFrame,energy,trimRows,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,sq_sqrt (Nat.cast_nonneg _),← mul_sum]
    rw [idx_sum D (fun i => ‖V i‖^2)]
  have hf : energy (splitFrame D V).2 = (n:ℝ)*∑ i ∈ Dᶜ, ‖V i‖^2 := by
    simp only [splitFrame,energy,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      sq_sqrt (Nat.cast_nonneg _),cut_sq,← mul_sum]
    rw [sum_comm]
    simp_rw [← coord_energy]
    rfl
  rw [frameSize,he,hf,← mul_add,sum_add_sum_compl]
  rfl

theorem splitFrame_dist (D : Finset (Fin n)) (V W : Fin n → Vec r) :
    frameSize (splitFrame D V - splitFrame D W) = n * energy (V-W) := by
  rw [splitFrame_sub,splitFrame_size]

theorem card_split (D : Finset (Fin n)) : (D.card:ℝ)+Dᶜ.card = n := by
  exact_mod_cast show D.card+Dᶜ.card = n by simp

def blockGain (p δ η : ℝ) := rowGain (rowCutoff δ) η * (p/2)

theorem blockGain_pos (hp : 0 < p) (hδ : 0 < δ) (hη : 0 < η) :
    0 < blockGain p δ η :=
  mul_pos (rowGain_pos (rowCutoff_pos hδ) hη) (half_pos hp)

theorem lemma121 (hδ : 0 < δ) (hη : 0 < η) {d : ℕ} (hd : (d:ℝ) ≤ δ*n/2)
    (hsize : 2*rowNetCost (rowCutoff δ) η ≤ d) (hp : p/2*n ≤ d)
    (hn : 0 < n) (hr₀ : 0 < r) (hr : r ≤ 2)
    {V : Fin n → Vec r} (hV : IsFrame V) (h : FrameSpread δ η V) :
    ∃ D : Finset (Fin n), D.card = d ∧
      FrameRegular n (rowCutoff δ) (blockGain p δ η) (splitFrame D V).1 := by
  have hh (u : Vec r) (hu : ‖u‖ = 1) := hd.trans (direction_rows hδ hη hn hr hV h u hu)
  obtain ⟨D,hD,h₁,h₂⟩ := choose_rows (rowCutoff_pos hδ) hη hr₀ hr hsize
    (√(n:ℝ) • V) (fun u hu => by
      have := hh u hu
      exact_mod_cast this)
  refine ⟨D,hD,h₁,fun v => le_trans ?_ (h₂ v)⟩
  unfold blockGain
  rw [mul_assoc _ (p/2) (n:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (rowGain_pos (rowCutoff_pos hδ) hη).le) (sq_nonneg _)
end TwoPoint
