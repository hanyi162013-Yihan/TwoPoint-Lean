import TwoPoint.ThreeBlocks

/-! Two successive applications of Lemma 9.1. A fixed translation
can depend arbitrarily and measurably on the already exposed blocks. -/
noncomputable section
open MeasureTheory Real
namespace TwoPoint
variable {B : ℝ} {k l : ℕ} {n : ℝ}

abbrev Raw (k : ℕ) := Fin k × Fin k → ℝ
abbrev Outside (k l : ℕ) := Raw l × (Fin k → Fin l → ℝ)
def symmetricBlock (n : ℝ) (ω : Raw k) :=
  scaledBlock n (fun i j => ω (min i j,max i j))

theorem continuous_scaled {X : Type*} [TopologicalSpace X]
    {A : X → Fin k → Fin l → ℝ} {v : X → Vec l}
    (hA : Continuous A) (hv : Continuous v) :
    Continuous (fun t => scaledBlock n (A t) (v t)) := by
  have h : Continuous (fun t => WithLp.toLp 2
      (fun i => ∑ j, A t i j*(v t) j) : X → Vec k) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
    exact continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp hA)).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin l => ℝ) j).comp hv)
  exact continuous_const.smul h

theorem continuous_symmetric {X : Type*} [TopologicalSpace X]
    {A : X → Raw k} {v : X → Vec k} (hA : Continuous A) (hv : Continuous v) :
    Continuous (fun t => symmetricBlock n (A t) (v t)) :=
  continuous_scaled (A := fun t i j => A t (min i j,max i j))
    (continuous_pi fun i => continuous_pi fun j => (continuous_apply (min i j,max i j)).comp hA) hv

def linearPart (n : ℝ) (x : Vec k) (y : Vec l) (a : ℝ) (F : Fin k → Fin l → ℝ) :=
  scaledBlock n F y - a • x

def translationPart (n : ℝ) (x : Vec k) (y : Vec l) (a b : ℝ) (z : Outside k l) :=
  let F := scaledBlock n z.2
  let T := scaledBlock n (fun i j => z.2 j i)
  let G := symmetricBlock n z.1
  a • F y + b • x - F (T x + G y)

theorem continuous_translation (x : Vec k) (y : Vec l) (a b : ℝ) :
    Continuous (translationPart n x y a b) := by
  have hf := continuous_scaled (n := n) (A := fun z : Outside k l => z.2)
    continuous_snd (v := fun _ => y) continuous_const
  have ht := continuous_scaled (n := n) (A := fun z : Outside k l => fun i j => z.2 j i)
    (by fun_prop) (v := fun _ => x) continuous_const
  have hg := continuous_symmetric (n := n) (A := fun z : Outside k l => z.1)
    continuous_fst (v := fun _ => y) continuous_const
  exact ((hf.const_smul a).add (continuous_const (y := b • x))).sub
    (continuous_scaled continuous_snd (ht.add hg))

theorem conditioned_block (ν : EntryLaw B) (hk : 0 < k) (hn : 0 < n)
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {v y : X → Vec k}
    (hv : Continuous v) (hy : Continuous y) {t : ℝ} (ht : 0 < t) :
    (P.prod (iid ν (Fin k × Fin k))).real
      {z | t ≤ ‖v z.1‖ ∧ ‖symmetricBlock n z.2 (v z.1)-y z.1‖ ≤
        blockRate B * √((k:ℝ)/n) * t} ≤ 2*err (blockRate B) k := by
  have hs : Continuous (fun z : X × Raw k => symmetricBlock n z.2 (v z.1)-y z.1) :=
    (continuous_symmetric continuous_snd (hv.comp continuous_fst)).sub (hy.comp continuous_fst)
  apply product_probability _ (by have := err_pos (blockRate B) k; positivity)
  · intro z
    by_cases h : t ≤ ‖v z‖
    · let m : Sample B := ⟨k,hk,ν⟩
      have hv' : v z ≠ 0 := norm_pos_iff.mp (ht.trans_le h)
      apply le_trans _ (lemma94_symmetric m hn hv' (y z))
      refine measureReal_mono ?_ (measure_ne_top (iid ν (Fin k × Fin k)) _)
      intro ω hω
      exact hω.2.trans (mul_le_mul_of_nonneg_left h
        (mul_nonneg (blockRate_pos B).le (sqrt_nonneg _)))
    · have he : Prod.mk z ⁻¹' {p : X × Raw k | t ≤ ‖v p.1‖ ∧
          ‖symmetricBlock n p.2 (v p.1)-y p.1‖ ≤ blockRate B * √((k:ℝ)/n) * t} = ∅ := by
        ext
        simp [h]
      rw [he,measureReal_empty]
      have := err_pos (blockRate B) k
      positivity
  · exact (measurableSet_le measurable_const
      (hv.comp continuous_fst).norm.measurable).inter
      (measurableSet_le hs.norm.measurable measurable_const)
end TwoPoint
