import TwoPoint.TripleSlots
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Signs
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}

def equalRows {B : ℝ} (s : Sample B) : Set s.Ω :=
  {ω | ∀ i k : Fin s.n, i.val < 3 → k.val < 3 → ∀ j, s.matrix ω i j = s.matrix ω k j}

def sample (d : ℕ) := Paper.signs (d+3) (by omega)
def read (ω : (sample d).Ω) : Slot d → ℝ := fun p => ω (slot p)

theorem rows_iff (ω : (sample d).Ω) :
    ω ∈ equalRows (sample d) ↔ read ω ∈ equalGroups group := by
  let s := sample d
  let o : Index d := ⟨0,by omega⟩
  have ho : o.val < 3 := by norm_num [o]
  constructor
  · intro h
    have he (p : Slot d) : read ω p = s.matrix ω o (slot p).2 := by
      obtain ⟨hi,hk,_⟩ := slot_spec p
      apply Eq.trans _ (h (slot p).1 o hi ho _)
      change ω (slot p) = ω (min (slot p).1 (slot p).2,max (slot p).1 (slot p).2)
      exact congrArg (ω : Index d × Index d → ℝ) (Prod.ext (min_eq_left hk).symm (max_eq_right hk).symm)
    have hb (j : Index d) (hj : j.val < 3) : s.matrix ω o j = s.matrix ω o o := by
      apply Eq.trans _ (h j o hj ho o)
      change ω (min o j,max o j) = ω (min j o,max j o)
      exact congrArg (ω : Index d × Index d → ℝ) (Prod.ext (min_comm o j) (max_comm o j))
    intro p q hpq
    rw [he,he]
    have hj : (slot p).2.val-2 = (slot q).2.val-2 :=
      (slot_spec p).2.2.trans (hpq ▸ (slot_spec q).2.2.symm)
    by_cases ht : (slot p).2.val < 3
    · rw [hb _ ht,hb (slot q).2 (by omega)]
    rw [show (slot p).2 = (slot q).2 by apply Fin.ext; omega]
  intro h i k hi hk j
  obtain ⟨p,hp,hu⟩ := slot_all i j hi
  obtain ⟨q,hq,hv⟩ := slot_all k j hk
  have ht := h p q (Fin.ext (hu.trans hv.symm))
  rw [read,read,hp,hq] at ht
  exact ht

theorem triple_probability (d : ℕ) :
    (sample d).μ.real (equalRows (sample d)) = 2/2^(2*(d+3)) := by
  have hf : MeasurePreserving (read (d := d)) (sample d).μ (iid signLaw (Slot d)) :=
    iid_coordinates signLaw ⟨slot,slot_inj⟩
  rw [show equalRows (sample d) = read ⁻¹' equalGroups group from Set.ext rows_iff,
    hf.measureReal_preimage (groups_measurable _).nullMeasurableSet,group_probability group_onto]
  simp only [Slot,Fintype.card_prod,Fintype.card_fin,one_div,inv_pow,← div_eq_mul_inv]
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_succ']
  congr 1
  omega
end TwoPoint.Uniform.Signs
