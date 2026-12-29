import TwoPoint.GoodMinors

/-! Product rearrangements in Lemma 3.3. Resampling one block of
coordinates leaves the original product law unchanged. -/
noncomputable section
open MeasureTheory Finset Real
namespace TwoPoint
variable {B q : ℝ} {n : ℕ}
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Col (n : ℕ) := Fin n → ℝ
abbrev Split (n : ℕ) := Bits n × Col n × Col n

def assemble (z : Split n) : Masks n := fun i => (z.1 i,z.2.1 i,z.2.2 i)
def opposite (j : Bits n) : Bits n := fun i => !(j i)
def enabled (j : Bits n) := univ.filter fun i => j i = true
def slice (j : Bits n) (x : Col n) : Vec n :=
  WithLp.toLp 2 (fun i => if j i then x i else 0)
def mix (j : Bits n) (z : Col n × Col n) : Col n :=
  fun i => if j i then z.2 i else z.1 i

theorem slice_continuous (j : Bits n) : Continuous (slice j) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
  apply continuous_pi
  intro i
  dsimp
  split <;> fun_prop

theorem mix_eq (j : Bits n) (z : Col n × Col n) :
    column (mix j z) = slice (opposite j) z.1 + slice j z.2 := by
  ext i
  cases h : j i <;> simp [column,mix,slice,opposite,h]

theorem forcing_assemble (z : Split n) :
    forcing (assemble z) = slice z.1 z.2.1 - slice z.1 z.2.2 := by
  ext i
  cases h : z.1 i <;> simp [forcing,masked,assemble,slice,h]

theorem opposite_enabled (j : Bits n) : enabled (opposite j) = (enabled j)ᶜ := by
  ext i
  simp [enabled,opposite]

theorem push_integral {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) {g : Y → E} (hg : StronglyMeasurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable,hf.map_eq]

namespace EntryLaw
variable (ν : EntryLaw B)
abbrev bitLaw (q : ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => maskLaw q)
abbrev cols (n : ℕ) := iid ν (Fin n)
abbrev twins (n : ℕ) := (ν.cols n).prod (ν.cols n)
abbrev splitLaw (q : ℝ) (n : ℕ) := (bitLaw q n).prod (ν.twins n)

theorem assemble_law [IsProbabilityMeasure (maskLaw q)] (n : ℕ) :
    MeasurePreserving assemble (ν.splitLaw q n) (ν.auxiliary q n) := by
  have h₁ := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => ν.μ) (fun _ => ν.μ)).symm
  have h₂ := (measurePreserving_arrowProdEquivProdArrow Bool (ℝ × ℝ) (Fin n)
    (fun _ => maskLaw q) (fun _ => ν.copies)).symm
  exact h₂.comp ((MeasurePreserving.id (bitLaw q n)).prod h₁)

theorem mix_law (j : Bits n) : MeasurePreserving (mix j) (ν.twins n) (ν.cols n) := by
  let f := fun i (x : ℝ × ℝ) => if j i then x.2 else x.1
  have hf : ∀ i, MeasurePreserving (f i) ν.copies ν.μ := by
    intro i
    cases h : j i
    · simpa [f,h] using (measurePreserving_fst (μ := ν.μ) (ν := ν.μ))
    · simpa [f,h] using (measurePreserving_snd (μ := ν.μ) (ν := ν.μ))
  have h := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => ν.μ) (fun _ => ν.μ)).symm
  exact (measurePreserving_pi _ _ hf).comp h
end EntryLaw
end TwoPoint
