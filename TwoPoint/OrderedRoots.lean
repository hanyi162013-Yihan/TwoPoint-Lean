import TwoPoint.LeastShift

/-! Recover a sorted list, with multiplicities, measurably from the values
of its monic polynomial at the natural numbers. -/
noncomputable section
open MeasureTheory Set Polynomial Finset
namespace TwoPoint
variable {n : ℕ}

def polyCode (v : Fin n → ℝ) (k : ℕ) := ∏ i, ((k : ℝ) - v i)

theorem polyCode_injective {v w : Fin n → ℝ} (hv : Antitone v) (hw : Antitone w)
    (h : polyCode v = polyCode w) : v = w := by
  let p := fun f : Fin n → ℝ => ∏ i, (X - C (f i))
  have hp : p v = p w := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨k,rfl⟩
    simp only [Set.mem_ofPred_eq,p,eval_prod,eval_sub,eval_X,eval_C]
    exact congrFun h k
  have hr (f : Fin n → ℝ) : (p f).roots = ↑(List.ofFn f) := by
    unfold p
    rw [Polynomial.roots_prod _ _ (by exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
      Polynomial.X_sub_C_ne_zero _))]
    simp
  have hm := congrArg Polynomial.roots hp
  rw [hr,hr,Multiset.coe_eq_coe] at hm
  apply List.ofFn_injective
  exact List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
    (List.pairwise_ofFn.mpr fun _ _ h => hv h.le)
    (List.pairwise_ofFn.mpr fun _ _ h => hw h.le) hm

theorem measurable_sorted {Ω : Type*} [MeasurableSpace Ω] (v : Ω → Fin n → ℝ)
    (hv : ∀ ω, Antitone (v ω)) (hm : ∀ k : ℕ, Measurable (fun ω => polyCode (v ω) k)) :
    Measurable v := by
  let S : Set (Fin n → ℝ) := {f | Antitone f}
  have hs : IsClosed S := isClosed_antitone
  let : PolishSpace S := hs.polishSpace
  let c : S → ℕ → ℝ := fun u => polyCode u.val
  have hc : Continuous c := by
    apply continuous_pi
    intro k
    unfold c polyCode
    exact continuous_finsetProd _ fun i _ => continuous_const.sub
      ((continuous_apply i).comp continuous_subtype_val)
  have he : MeasurableEmbedding c := hc.measurableEmbedding (by
    intro f g h
    exact Subtype.ext (polyCode_injective f.property g.property h))
  let V : Ω → S := fun ω => ⟨v ω,hv ω⟩
  have hV : Measurable V := he.measurable_comp_iff.mp (Measurable.of_eval hm)
  exact measurable_subtype_coe.comp hV

end TwoPoint
