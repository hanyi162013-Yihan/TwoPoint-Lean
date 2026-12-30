import TwoPoint.AnnulusRows
import TwoPoint.RestrictionEvent
/-! §3.2. The exceptional event is selected once for all frequencies. -/
noncomputable section
open MeasureTheory Real Finset Filter Set
namespace TwoPoint.Uniform
variable {B K b c a C : ℝ} {n q : ℕ}
open scoped Classical

theorem active_measurable (B : ℝ) (I : Finset (Fin n)) :
    MeasurableSet {z : Col n × Col n | active B z = I} := by
  have he : {z : Col n × Col n | active B z = I} =
      ⋂ i, {z | i ∈ active B z ↔ i ∈ I} := by
    ext z
    rw [mem_iInter]
    exact Finset.ext_iff
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have h : MeasurableSet {z : Col n × Col n | i ∈ active B z} := by
    simp only [active,mem_filter,Finset.mem_univ,true_and]
    exact (dilation_measurable B).preimage (show Measurable
      (fun z : Col n × Col n => (z.1 i,z.2 i)) by fun_prop)
  by_cases hi : i ∈ I
  · simpa [hi] using h
  simp only [hi,iff_false]
  exact h.compl

variable (m : Sample B)
abbrev Pairs (n : ℕ) := Col n × Col n

def failed (K : ℝ) (q : ℕ) (b c : ℝ) (W : m.Ω) (z : Pairs m.n) :=
  smallConst B/8*m.N ≤ (active B z).card ∧
    ¬ Restrictions (m.normalized W) (diffSum z) K q (active B z) (weight z) b c

theorem measurable_selector {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (f : X → ι) (p : ι → Prop) (g : ι → X → Prop)
    (hf : ∀ i, MeasurableSet {x | f x = i}) (hg : ∀ i, MeasurableSet {x | g i x}) :
    MeasurableSet {x | p (f x) ∧ g (f x) x} := by
  have he : {x | p (f x) ∧ g (f x) x} =
      ⋃ i, {x | f x = i} ∩ {_x : X | p i} ∩ {x | g i x} := by
    ext x
    rw [mem_iUnion]
    constructor
    · exact fun h => ⟨f x,⟨rfl,h.1⟩,h.2⟩
    rintro ⟨i,⟨hi,hp⟩,hg'⟩
    change f x = i at hi
    subst i
    exact ⟨hp,hg'⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  refine ((hf i).inter ?_).inter (hg i)
  by_cases h : p i <;> simp [h]

theorem weight_measurable (n : ℕ) : Measurable (weight (n := n)) := by
  apply Measurable.of_eval
  intro i
  exact measurable_const.mul (((measurable_pi_apply i).comp measurable_fst).sub
    ((measurable_pi_apply i).comp measurable_snd)).abs

theorem active_pullback {X : Type} [MeasurableSpace X] (n : ℕ) (B : ℝ)
    (D : Finset (Fin n) → Set (X × Data n)) (hD : ∀ I, MeasurableSet (D I)) :
    MeasurableSet {p : X × Pairs n | smallConst B/8*(n:ℝ) ≤ (active B p.2).card ∧
      (p.1,diffSum p.2,weight p.2) ∈ D (active B p.2)} := by
  let f := fun p : X × Pairs n => (p.1,diffSum p.2,weight p.2)
  have hf : Measurable f :=
    measurable_fst.prodMk ((sum_continuous.measurable.comp measurable_snd).prodMk
      ((weight_measurable _).comp measurable_snd))
  exact measurable_selector (fun p : X × Pairs n => active B p.2)
    (fun I => smallConst B/8*n ≤ I.card)
    (fun I p => f p ∈ D I)
    (fun I => (active_measurable B I).preimage measurable_snd)
    (fun I => (hD I).preimage hf)

theorem failed_borel (K : ℝ) (q : ℕ) (b c : ℝ) :
    MeasurableSet {p : m.Ω × Pairs m.n | failed m K q b c p.1 p.2} :=
  active_pullback m.n B (fun I => {x : m.Ω × Data m.n |
    ¬ Restrictions (m.normalized x.1) x.2.1 K q I x.2.2 b c})
    (fun I => restriction_borel m K q I b c)

theorem exchange_active
    (H : WeightedRestriction B K (smallConst B/8) 1 (4*upperScale B) q) :
    ∃ b c C a : ℝ, 0 < b ∧ 0 < c ∧ 1 ≤ C ∧ 0 < a ∧
    ∀ s : Sample B, s.μ.real {W | err a s.N ≤
      (s.law.twins s.n).real {z | failed s K q b c W z}} ≤ C*err a s.N := by
  obtain ⟨b,c,C,a,hb,hc,hC,ha,h⟩ := H
  refine ⟨b,c,C,a/2,hb,hc,hC,by positivity,?_⟩
  intro s
  have hp := zero_lt_one.trans_le hC
  have hf : ∀ z : Pairs s.n,
      s.μ.real {W | failed s K q b c W z} ≤ C*err a s.N := by
    intro z
    by_cases hz : smallConst B/8*s.N ≤ (active B z).card
    · apply le_trans _ (h s _ (diffSum z) _ hz (active_weight z))
      exact measureReal_mono (fun _ hi => hi.2) (measure_ne_top _ _)
    simp only [failed,hz,false_and,ofPred_false,measureReal_empty]
    exact mul_nonneg hp.le (err_pos _ _).le
  have hE := exchange_bound s.μ (s.law.twins s.n) (failed_borel s K q b c)
    (mul_nonneg hp.le (err_pos _ _).le) hf (err (a/2) s.N)
  have he : err a s.N = err (a/2) s.N*err (a/2) s.N := by
    unfold err
    rw [← exp_add]
    congr 1
    ring
  rw [he,← mul_assoc,mul_comm (C*_)] at hE
  exact le_of_mul_le_mul_left hE (err_pos _ _)
end TwoPoint.Uniform
