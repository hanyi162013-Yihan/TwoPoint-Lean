import TwoPoint.MixedDifference
import TwoPoint.Cut
/-! A projected finite difference along a chain of disjoint blocks.
The last block sees only the newest perturbation. -/
noncomputable section
open Real Finset
namespace TwoPoint.Uniform
variable {n k : ℕ} {v : Vec n} {p : ℕ → Vec n}
  {D : List (Operator n)} {A T : Operator n} {I : Finset (Fin n)}

def monic (v : Vec n) (p : ℕ → Vec n) : ℕ → MapVec n :=
  Nat.rec (fun _ => v) (fun j f H => step f H+p j)

theorem monic_zero (A : Operator n) : monic v p 0 A = v := rfl
theorem monic_succ (k : ℕ) : monic v p (k+1) = fun H => step (monic v p k) H+p k := rfl

theorem monic_degree (v : Vec n) (p : ℕ → Vec n) (k : ℕ) : degree k (monic v p k) := by
  induction k with
  | zero =>
    intro D hD
    rw [List.length_eq_zero_iff.mp hD]
    exact fun _ _ => rfl
  | succ k ih =>
    intro D hD A T
    cases D with
    | nil => simp at hD
    | cons S L =>
      rw [monic_succ,mix_add,mix_add,mix_const,mix_const,step_degree ih (S::L) hD]

def untouched (D : List (Operator n)) (I : Finset (Fin n)) :=
  ∀ T ∈ D, ∀ z, cut I (T z) = 0

theorem untouched_step (h : untouched D I) (f : MapVec n) (A : Operator n) :
    cut I (mixDiff D (step f) A) = cut I (A (mixDiff D f A)) := by
  induction D generalizing A with
  | nil => rfl
  | cons T D ih =>
    have hl : untouched D I := fun S hs => h S (List.mem_cons_of_mem _ hs)
    rw [mix_cons,map_sub,ih hl,ih hl,LinearMap.add_apply,map_add,
      h T List.mem_cons_self,add_zero,mix_cons,map_sub,map_sub]

theorem last_difference (h : untouched D I) (hd : D.length = k) :
    cut I (mixDiff (T::D) (monic v p (k+1)) A) =
      cut I (T (mixDiff D (monic v p k) A)) := by
  rw [monic_succ,mix_add,mix_const,add_zero,mix_cons,map_sub,untouched_step h,
    untouched_step h,monic_degree v p k D hd,LinearMap.add_apply,map_add,
    add_comm,add_sub_cancel_right]

def corners (P : Operator n → Prop) (D : List (Operator n)) : Operator n → Prop :=
  List.rec (motive := fun _ => Operator n → Prop) P
    (fun T _ Q H => Q (H+T) ∧ Q H) D

theorem corners_cons {P : Operator n → Prop} (h₁ : corners P D (A+T))
    (h₂ : corners P D A) : corners P (T::D) A := ⟨h₁,h₂⟩

theorem corners_bound {f : MapVec n} {r : ℝ}
    (h : corners (fun M => ‖f M‖ ≤ r) D A) : ‖mixDiff D f A‖ ≤ 2^D.length*r := by
  induction D generalizing A with
  | nil => simpa [mix_nil] using (show ‖f A‖ ≤ r from h)
  | cons T D ih =>
    rw [mix_cons,List.length_cons,pow_succ]
    exact (norm_sub_le _ _).trans ((add_le_add (ih h.1) (ih h.2)).trans_eq (by ring))
end TwoPoint.Uniform
