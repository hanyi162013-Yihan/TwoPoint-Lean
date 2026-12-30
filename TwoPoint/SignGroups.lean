import TwoPoint.Bernoulli
/-! For iid symmetric signs, prescribing agreement in disjoint
groups costs one factor of two for each redundant coordinate. -/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Signs
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}

def flip (t : Bool) : ℝ := if t then 1 else -1

theorem flip_inj : Function.Injective flip := by
  intro a b
  cases a <;> cases b <;> norm_num [flip]

theorem sign_atom (t : Bool) : signLaw.μ {flip t} = ENNReal.ofReal (1/2) := by
  change signMeasure _ = _
  cases t <;> norm_num [flip,signMeasure,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply]

theorem sign_support : ∀ᵐ x ∂signLaw.μ, ∃ t, x = flip t := by
  change ∀ᵐ x ∂signMeasure, _
  rw [signMeasure,ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact ⟨true,rfl⟩) _
  exact Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact ⟨false,rfl⟩) _

def pattern (g : ι → κ) (u : κ → Bool) :=
  Set.univ.pi (fun i => {flip (u (g i))})

omit [Fintype κ] in
theorem pattern_measurable (g : ι → κ) (u : κ → Bool) : MeasurableSet (pattern g u) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_singleton _)

omit [Fintype κ] in
theorem pattern_prob (g : ι → κ) (u : κ → Bool) :
    (iid signLaw ι).real (pattern g u) = (1/2:ℝ)^(Fintype.card ι) := by
  rw [Measure.real_def,pattern,iid,Measure.pi_pi]
  simp only [sign_atom,prod_const,card_univ,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)]

def equalGroups (g : ι → κ) := {z : ι → ℝ | ∀ i j, g i = g j → z i = z j}

omit [Fintype κ] in
theorem groups_measurable (g : ι → κ) : MeasurableSet (equalGroups g) := by
  simp only [equalGroups,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)

theorem group_probability {g : ι → κ} (hg : Function.Surjective g) :
    (iid signLaw ι).real (equalGroups g) = (2:ℝ)^Fintype.card κ*(1/2:ℝ)^Fintype.card ι := by
  classical
  choose e he using hg
  have hd : Pairwise (Function.onFun Disjoint (pattern g)) := by
    intro u v h
    apply Set.disjoint_left.mpr
    intro z hz hw
    apply h
    funext k
    apply flip_inj
    have hu : z (e k) = flip (u (g (e k))) := hz _ (Set.mem_univ _)
    have hv : z (e k) = flip (v (g (e k))) := hw _ (Set.mem_univ _)
    simpa [he] using hu.symm.trans hv
  have heq : equalGroups g =ᵐ[iid signLaw ι] ⋃ u, pattern g u := by
    have hi (i : ι) : ∀ᵐ z ∂iid signLaw ι, ∃ t, z i = flip t :=
      (measurePreserving_eval (fun _ : ι => signLaw.μ) i).quasiMeasurePreserving.ae sign_support
    filter_upwards [ae_all_iff.mpr hi] with z hz
    apply propext
    rw [Set.mem_iUnion]
    constructor
    · intro hz'
      choose u hu using hz
      exact ⟨fun k => u (e k),fun i _ => (hz' i (e (g i)) (he _).symm).trans (hu _)⟩
    rintro ⟨u,hu⟩ i j hij
    have hv (l : ι) : z l = flip (u (g l)) := hu _ (Set.mem_univ _)
    rw [hv i,hv j,hij]
  rw [measureReal_congr heq,measureReal_iUnion_fintype hd (pattern_measurable g)]
  simp [pattern_prob]
end TwoPoint.Uniform.Signs
