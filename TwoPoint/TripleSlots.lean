import TwoPoint.SignGroups
/-! In size d+3 the six initial upper-triangle slots form one
group. Each of the remaining d columns contributes one triple. -/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Signs
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}

abbrev Slot (d : ℕ) := Fin 3 × Fin (d+2)
abbrev Index (d : ℕ) := Fin (d+3)

def group (p : Slot d) : Fin (d+1) := ⟨p.2.val-1,by omega⟩

theorem group_onto : Function.Surjective (group (d := d)) :=
  fun i => ⟨(0,⟨i.val+1,by omega⟩),by ext; simp [group]⟩

def slot (p : Slot d) : Index d × Index d :=
  if p.2.val = 0 then (⟨0,by omega⟩,⟨p.1.val,by omega⟩)
  else if p.2.val = 1 then
    (⟨if p.1.val = 2 then 2 else 1,by split <;> omega⟩,
     ⟨if p.1.val = 0 then 1 else 2,by split <;> omega⟩)
  else (⟨p.1.val,by omega⟩,⟨p.2.val+1,by omega⟩)

def left (i j : ℕ) := if j = 0 then 0 else if j = 1 then (if i = 2 then 2 else 1) else i
def right (i j : ℕ) := if j = 0 then i else if j = 1 then (if i = 0 then 1 else 2) else j+1
theorem slot_left (p : Slot d) : (slot p).1.val = left p.1.val p.2.val := by
  unfold slot left
  split_ifs <;> rfl
theorem slot_right (p : Slot d) : (slot p).2.val = right p.1.val p.2.val := by
  unfold slot right
  split_ifs <;> rfl

set_option maxHeartbeats 500000 in
theorem slot_inj : Function.Injective (slot (d := d)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have h₁ := congrArg (fun z => z.1.val) h
  have h₂ := congrArg (fun z => z.2.val) h
  clear h
  simp only [slot_left,slot_right,left,right] at h₁ h₂
  simp only [Prod.mk.injEq,Fin.ext_iff]
  have hi := i.isLt
  have hk := k.isLt
  split_ifs at h₁ h₂ <;> omega

theorem slot_spec (p : Slot d) :
    (slot p).1.val < 3 ∧ (slot p).1 ≤ (slot p).2 ∧
      (slot p).2.val-2 = (group p).val := by
  obtain ⟨i,j⟩ := p
  have hi := i.isLt
  simp only [Fin.le_def,slot_left,slot_right,left,right,group]
  split_ifs <;> omega

theorem slot_all (i j : Index d) (hi : i.val < 3) :
    ∃ p : Slot d, slot p = (min i j,max i j) ∧ (group p).val = j.val-2 := by
  by_cases hj : 3 ≤ j.val
  · refine ⟨(⟨i.val,hi⟩,⟨j.val-1,by omega⟩),?_,?_⟩
    · simp only [slot,show j.val-1 ≠ 0 by omega,show j.val-1 ≠ 1 by omega,
        ite_false,min_eq_left (show i ≤ j from Fin.le_def.mpr (by omega)),max_eq_right (show i ≤ j from Fin.le_def.mpr (by omega))]
      exact Prod.ext rfl (Fin.ext (by simp; omega))
    simp only [group]
    omega
  let a := (min i j).val
  let b := (max i j).val
  have ha : a ≤ b := Fin.le_def.mp ((min_le_left i j).trans (le_max_left _ _))
  have hb : b < 3 := by simp [b]; omega
  by_cases h : a = 0
  · refine ⟨(⟨b,hb⟩,⟨0,by omega⟩),?_,?_⟩
    · exact Prod.ext (Fin.ext h.symm) rfl
    simp only [group]; omega
  refine ⟨(⟨a+b-2,by omega⟩,⟨1,by omega⟩),?_,?_⟩
  · apply Prod.ext
    · apply Fin.ext
      change (if a+b-2 = 2 then 2 else 1) = a
      split <;> omega
    apply Fin.ext
    change (if a+b-2 = 0 then 1 else 2) = b
    split <;> omega
  simp only [group]; omega
end TwoPoint.Uniform.Signs
