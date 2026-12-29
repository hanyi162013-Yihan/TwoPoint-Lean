import TwoPoint.DeficitAverage

/-! Horizontal concatenation of independent rectangles and splitting a
standard Gaussian into its two coordinate blocks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
namespace TwoPoint
variable {n m l : ℕ} {B : ℝ}

def splitCol (n m : ℕ) (x : Col (n+m)) : Col n × Col m :=
  (fun i => x (Fin.castAdd m i), fun i => x (Fin.natAdd n i))

def splitVec (n m : ℕ) (x : Vec (n+m)) : Vec n × Vec m :=
  (column (splitCol n m x).1,column (splitCol n m x).2)

def splitRows (n m : ℕ) (P : Fin l → Col (n+m)) :=
  (fun i => (splitCol n m (P i)).1,fun i => (splitCol n m (P i)).2)

theorem splitCol_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (n m : ℕ) :
    MeasurePreserving (splitCol n m) (productLaw μ (Fin (n+m)))
      ((productLaw μ (Fin n)).prod (productLaw μ (Fin m))) := by
  let e : Fin (n+m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  have h := measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) e
    (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id μ)
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => μ)).comp h

theorem splitRows_law (ν : EntryLaw B) (n m l : ℕ) :
    MeasurePreserving (splitRows n m) (LazyMatrix ν l (n+m))
      ((LazyMatrix ν l n).prod (LazyMatrix ν l m)) := by
  let := ν.lazy_probability (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have h := measurePreserving_pi (fun _ : Fin l => ν.lazyRows (n+m))
    (fun _ => (ν.lazyRows n).prod (ν.lazyRows m))
    (f := fun _ => splitCol n m) (fun _ => splitCol_law _ n m)
  exact (measurePreserving_arrowProdEquivProdArrow (Col n) (Col m) (Fin l)
    (fun _ => ν.lazyRows n) (fun _ => ν.lazyRows m)).comp h

theorem column_gaussian (n : ℕ) : MeasurePreserving column
    (productLaw (gaussianReal 0 1) (Fin n)) (stdGaussian (Vec n)) :=
  ⟨column_continuous.measurable,map_pi_eq_stdGaussian⟩

theorem splitVec_continuous (n m : ℕ) : Continuous (splitVec n m) := by
  unfold splitVec splitCol column
  fun_prop

theorem splitVec_law (n m : ℕ) :
    MeasurePreserving (splitVec n m) (stdGaussian (Vec (n+m)))
      ((stdGaussian (Vec n)).prod (stdGaussian (Vec m))) := by
  have h := ((column_gaussian n).prod (column_gaussian m)).comp
    (splitCol_law (gaussianReal 0 1) n m)
  refine ⟨(splitVec_continuous _ _).measurable,?_⟩
  rw [← (column_gaussian (n+m)).map_eq,Measure.map_map (splitVec_continuous _ _).measurable
    column_continuous.measurable]
  exact h.map_eq

theorem preserving_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (h : MeasurePreserving f μ ν)
    {g : Y → ℝ} (hg : Integrable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_eq] at hg ⊢
  exact (integral_map h.measurable.aemeasurable hg.aestronglyMeasurable).symm
end TwoPoint
