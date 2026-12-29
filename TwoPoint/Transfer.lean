import TwoPoint.SpectralBorel
import TwoPoint.MainTheorems

/-! Moving the estimates from the canonical product to any iid family on the
upper triangle. Only the entries on and above the diagonal are sampled. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace TwoPoint
variable {B : ℝ}
namespace Sample

abbrev Upper (s : Sample B) := {p : Fin s.n × Fin s.n // p.1 ≤ p.2}

def mirror (s : Sample B) (u : s.Upper → ℝ) : s.Ω :=
  fun p => u ⟨(min p.1 p.2,max p.1 p.2),min_le_max⟩

def upper (s : Sample B) (ω : s.Ω) : s.Upper → ℝ := fun i => ω i.val

theorem upper_law (s : Sample B) :
    MeasurePreserving s.upper s.μ (iid s.law s.Upper) :=
  iid_coordinates s.law (⟨Subtype.val,Subtype.val_injective⟩ : s.Upper ↪ Fin s.n × Fin s.n)

theorem mirror_measurable (s : Sample B) : Measurable s.mirror :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem mirror_matrix (s : Sample B) (ω : s.Ω) : s.matrix (s.mirror (s.upper ω)) = s.matrix ω := by
  ext i j
  simp [matrix,mirror,upper]

end Sample
namespace Paper
variable {s : Sample B} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : s.Upper → Ω → ℝ}

/-- Read the matrix determined by the random upper triangle X. -/
def draw (X : s.Upper → Ω → ℝ) (ω : Ω) : s.Ω := s.mirror (fun i => X i ω)

theorem transfer (hX : iIndepFun X P) (hl : ∀ i, HasLaw (X i) s.law.μ P)
    {E : Set s.Ω} (hm : MeasurableSet E)
    (he : ∀ ω, s.mirror (s.upper ω) ∈ E ↔ ω ∈ E) :
    P.real (draw X ⁻¹' E) = s.μ.real E := by
  have h := hX.hasLaw_pi (μ := fun _ => s.law.μ) hl
  have hE := hm.preimage s.mirror_measurable
  have h₁ : P.real (draw X ⁻¹' E) = (iid s.law s.Upper).real (s.mirror ⁻¹' E) :=
    h.measureReal_eq (p := fun u => s.mirror u ∈ E) hE
  have h₂ : s.upper ⁻¹' (s.mirror ⁻¹' E) = E := Set.ext he
  rw [h₁,← s.upper_law.measureReal_preimage hE.nullMeasurableSet,h₂]

theorem mirror_eigen (s : Sample B) (ω : s.Ω) :
    eigen s (s.mirror (s.upper ω)) = eigen s ω := by
  have h (A D : Matrix (Fin s.n) (Fin s.n) ℝ) (e : A = D)
      (hA : A.IsHermitian) (hD : D.IsHermitian) : hA.eigenvalues = hD.eigenvalues := by
    subst D
    rfl
  exact h _ _ (s.mirror_matrix ω) _ _

theorem mirror_d (s : Sample B) (ω : s.Ω) (a : ℝ) :
    d s (s.mirror (s.upper ω)) a = d s ω a := by
  rw [d,d,least,least,s.mirror_matrix]

theorem transfer_one (hX : iIndepFun X P) (hl : ∀ i, HasLaw (X i) s.law.μ P) (a t : ℝ) :
    P.real {ω | d s (draw X ω) a ≤ t} = s.μ.real {ω | d s ω a ≤ t} :=
  transfer hX hl (measurableSet_le (measurable_d s a) measurable_const)
    (fun ω => by simp only [mem_ofPred_eq,mirror_d])

theorem transfer_pair (hX : iIndepFun X P) (hl : ∀ i, HasLaw (X i) s.law.μ P) (a b t u : ℝ) :
    P.real {ω | d s (draw X ω) a ≤ t ∧ d s (draw X ω) b ≤ u} =
    s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} := by
  refine transfer hX hl (E := {ω | d s ω a ≤ t ∧ d s ω b ≤ u}) ?_ ?_
  · exact (measurableSet_le (measurable_d s a) measurable_const).inter
      (measurableSet_le (measurable_d s b) measurable_const)
  · intro ω
    simp only [mem_ofPred_eq,mirror_d]

theorem transfer_gap (hX : iIndepFun X P) (hl : ∀ i, HasLaw (X i) s.law.μ P)
    {J : Set ℝ} (hJ : MeasurableSet J) (ε : ℝ) :
    P.real (draw X ⁻¹' gapEvent s J ε) = s.μ.real (gapEvent s J ε) := by
  apply transfer hX hl (measurable_gapEvent s hJ ε)
  intro ω
  simp only [gapEvent,mem_ofPred_eq,singular,s.mirror_matrix]

theorem transfer_simple (hX : iIndepFun X P) (hl : ∀ i, HasLaw (X i) s.law.μ P) :
    P.real (draw X ⁻¹' s.repeated) = s.μ.real s.repeated := by
  apply transfer hX hl (measurable_repeated s)
  intro ω
  simp only [repeated_eq,singular,s.mirror_matrix,mem_ofPred_eq]

theorem transfer_relation (hX : iIndepFun X P) (hl : ∀ i, HasLaw (X i) s.law.μ P)
    (K Δ a D ε : ℝ) :
    P.real (draw X ⁻¹' relation s K Δ a D ε) = s.μ.real (relation s K Δ a D ε) := by
  apply transfer hX hl (measurable_relation s K Δ a D ε)
  intro ω
  simp only [relation,mem_ofPred_eq,mirror_eigen]

end Paper
end TwoPoint
