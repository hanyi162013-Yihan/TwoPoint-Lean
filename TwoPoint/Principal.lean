import TwoPoint.Macroscopic

/-! Restriction of a finite product to arbitrary distinct coordinates.
In particular every deterministic principal block has the Wigner law
in its own dimension. This proves Lemma 9.2 including its normalization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
namespace TwoPoint
variable {B : ℝ}

theorem iid_coordinates {ι κ : Type*} [Fintype ι] [Fintype κ] (ν : EntryLaw B)
    (e : κ ↪ ι) :
    MeasurePreserving (fun ω : ι → ℝ => fun i => ω (e i)) (iid ν ι) (iid ν κ) := by
  have h : iIndepFun (fun i (ω : ι → ℝ) => ω i) (iid ν ι) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hl : ∀ i : κ, HasLaw (fun ω : ι → ℝ => ω (e i)) ν.μ (iid ν ι) :=
    fun i => (measurePreserving_eval (fun _ => ν.μ) (e i)).hasLaw
  exact ((h.precomp e.injective).hasLaw_pi hl).measurePreserving (by fun_prop)

theorem preimage_prob {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) (S : Set Y) (hn : ν S ≠ ⊤) :
    μ.real (f ⁻¹' S) ≤ ν.real S :=
  ENNReal.toReal_mono hn (hf.measure_preimage_le S)

namespace Sample
variable (s : Sample B) {k : ℕ}

def blockSample (hk : 0 < k) : Sample B := ⟨k,hk,s.law⟩

def restrictEntries (e : Fin k ↪o Fin s.n) (ω : s.Ω) (ij : Fin k × Fin k) :=
  ω (e ij.1,e ij.2)

theorem block_law (hk : 0 < k) (e : Fin k ↪o Fin s.n) :
    MeasurePreserving (s.restrictEntries e) s.μ (s.blockSample hk).μ :=
  iid_coordinates s.law (e.toEmbedding.prodMap e.toEmbedding)

theorem block_eq (hk : 0 < k) (e : Fin k ↪o Fin s.n) (ω : s.Ω) :
    (s.matrix ω).submatrix e e = (s.blockSample hk).matrix (s.restrictEntries e ω) := by
  ext i j
  change ω (min (e i) (e j),max (e i) (e j)) = ω (e (min i j),e (max i j))
  rw [e.monotone.map_min,e.monotone.map_max]

def blockOp (e : Fin k ↪o Fin s.n) (ω : s.Ω) :=
  (√s.N)⁻¹ • ((s.matrix ω).submatrix e e).toEuclideanLin.toContinuousLinearMap

theorem principal_norm (hk : 0 < k) (e : Fin k ↪o Fin s.n) :
    s.μ.real {ω | 2*threshold B * √((k:ℝ)/s.N) < ‖s.blockOp e ω‖} ≤ 2*err 4 k := by
  let m := s.blockSample hk
  apply le_trans _ (op_tail m)
  apply le_trans _ (preimage_prob (s.block_law hk e) _ (measure_ne_top m.μ _))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  change 2*threshold B * √((k:ℝ)/s.N) < ‖s.blockOp e ω‖ at hω
  rw [blockOp,s.block_eq hk,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.sqrt_div (by positivity),← mul_div_assoc,inv_mul_eq_div] at hω
  exact (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr s.positive)).mp hω

theorem lemma92 (D : Finset (Fin s.n)) (hD : D.Nonempty) :
    s.μ.real {ω | 2*threshold B * √((D.card:ℝ)/s.N) <
      ‖s.blockOp (D.orderEmbOfFin rfl) ω‖} ≤ 2*err 4 D.card :=
  s.principal_norm (card_pos.mpr hD) _

theorem principal_macro (hk : 0 < k) (e : Fin k ↪o Fin s.n) :
    s.μ.real {ω | ¬ (s.blockSample hk).Macro (2*threshold B) (s.restrictEntries e ω)} ≤
      5*err (macroRate B) k :=
  (preimage_prob (s.block_law hk e) _ (measure_ne_top (s.blockSample hk).μ _)).trans (macro_tail (s.blockSample hk))

end Sample
end TwoPoint
