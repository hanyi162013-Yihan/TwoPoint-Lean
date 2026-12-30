import TwoPoint.UniformStatements
import TwoPoint.Transfer
/-! The uniform factorial bounds transfer to every independent
upper triangle with the prescribed entry law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Metric Real Set
namespace TwoPoint.Uniform
open Paper
variable {B : ℝ} {s : Sample B} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : s.Upper → Ω → ℝ}

theorem mirror_levels (s : Sample B) (ω : s.Ω) (i : Fin s.n) :
    levels s i (s.mirror (s.upper ω)) = levels s i ω := by
  change √s.N*eigen s (s.mirror (s.upper ω)) i = √s.N*eigen s ω i
  rw [mirror_eigen]

theorem transfer_factorial (hX : iIndepFun X P) (hl : ∀ i, HasLaw (X i) s.law.μ P) :
    (∀ U : Set ℝ, MeasurableSet U → mass P (fun i => levels s i ∘ draw X) U = α₁ s U) ∧
    (∀ U : Set (ℝ × ℝ), MeasurableSet U →
      mass P (fun i => orderedPair s i ∘ draw X) U = α₂ s U) := by
  constructor
  · intro U hU
    refine Finset.sum_congr rfl fun i _ => ?_
    exact transfer hX hl (hU.preimage (measurable_levels s i))
      (fun ω => by simp only [mem_preimage,mirror_levels])
  intro U hU
  refine Finset.sum_congr rfl fun i _ => ?_
  refine transfer hX hl (hU.preimage (measurable_orderedPair s i)) ?_
  intro ω
  change (levels s _ (s.mirror (s.upper ω)),levels s _ (s.mirror (s.upper ω))) ∈ U ↔
    (levels s _ ω,levels s _ ω) ∈ U
  rw [mirror_levels,mirror_levels]

theorem transfer_distinctHit (hX : iIndepFun X P) (hl : ∀ i, HasLaw (X i) s.law.μ P)
    (x y t u : ℝ) :
    P.real (draw X ⁻¹' distinctHit s x y t u) = s.μ.real (distinctHit s x y t u) := by
  rw [← occurs_two]
  apply transfer hX hl
  · simp only [occurs,Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i =>
      (measurableSet_closedBall.prod measurableSet_closedBall).preimage (measurable_orderedPair s i)
  intro ω
  have he (i : PairLabel s) :
      orderedPair s i (s.mirror (s.upper ω)) = orderedPair s i ω :=
    Prod.ext (mirror_levels _ _ _) (mirror_levels _ _ _)
  simp only [occurs,Set.mem_ofPred_eq,he]

theorem transfer_affine (hX : iIndepFun X P) (hl : ∀ i, HasLaw (X i) s.law.μ P)
    (b D ε : ℝ) :
    P.real (draw X ⁻¹' affineEvent s b D ε) = s.μ.real (affineEvent s b D ε) := by
  apply transfer hX hl
  · simp only [affineEvent,Set.ofPred_exists]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
    have hm : Measurable (fun ω => |levels s i ω + b*levels s j ω-D|) :=
      (( (measurable_levels _ _).add (measurable_const.mul (measurable_levels _ _))).sub
        measurable_const).abs
    by_cases h : i = j
    · simp [h]
    simp only [h,ne_eq,not_false_eq_true,true_and]
    exact measurableSet_le hm measurable_const
  intro ω
  change (∃ i j, i ≠ j ∧ |levels s i (s.mirror (s.upper ω))+
    b*levels s j (s.mirror (s.upper ω))-D| ≤ ε/s.N) ↔
    (∃ i j, i ≠ j ∧ |levels s i ω+b*levels s j ω-D| ≤ ε/s.N)
  simp only [mirror_levels]
end TwoPoint.Uniform
