import TwoPoint.ShortSpan
/-! Finite differences of matrix polynomials. A k-fold difference of
a monic vector polynomial of degree k is independent of the base point.
All recursors are explicit to keep the declaration set kernel-replayable. -/
noncomputable section
open Real
namespace TwoPoint.Uniform
variable {n : ℕ}
abbrev MapVec (n : ℕ) := Operator n → Vec n
variable (f g : MapVec n) (D : List (Operator n)) (A T : Operator n)

def mixDiff (D : List (Operator n)) (f : MapVec n) : MapVec n :=
  List.rec (motive := fun _ => MapVec n) f (fun T _ h A => h (A+T)-h A) D

theorem mix_nil : mixDiff [] f A = f A := rfl
theorem mix_cons : mixDiff (T::D) f A = mixDiff D f (A+T)-mixDiff D f A := rfl

def step (f : MapVec n) : MapVec n := fun A => A (f A)
def flat (D : List (Operator n)) (f : MapVec n) :=
  ∀ A T, mixDiff D f (A+T) = mixDiff D f A

theorem mix_add : mixDiff D (fun H => f H+g H) A = mixDiff D f A+mixDiff D g A := by
  induction D generalizing A with
  | nil => rfl
  | cons T D ih => rw [mix_cons,mix_cons,mix_cons,ih,ih]; abel

theorem mix_const (v : Vec n) : mixDiff (T::D) (fun _ => v) A = 0 := by
  induction D generalizing A T with
  | nil => rw [mix_cons,mix_nil,mix_nil,sub_self]
  | cons S D ih => rw [mix_cons,ih,ih,sub_self]

theorem mix_linear (T : Operator n) :
    mixDiff D (fun H => T (f H)) A = T (mixDiff D f A) := by
  induction D generalizing A with
  | nil => rfl
  | cons S D ih => rw [mix_cons,mix_cons,ih,ih,map_sub]

theorem mix_shift :
    mixDiff D (fun H => f (H+T)) A = mixDiff D f (A+T) := by
  induction D generalizing A with
  | nil => rfl
  | cons S D ih => rw [mix_cons,mix_cons,ih,ih,add_right_comm A S T]

theorem mix_swap : mixDiff (A::T::D) f = mixDiff (T::A::D) f := by
  ext H : 1
  simp only [mix_cons,add_right_comm H A T]
  abel

theorem mix_sub :
    mixDiff D (fun H => f H - g H) A = mixDiff D f A - mixDiff D g A := by
  induction D generalizing A with
  | nil => rfl
  | cons T D ih => rw [mix_cons,mix_cons,mix_cons,ih,ih]; abel

def degree (k : ℕ) (f : MapVec n) :=
  ∀ D : List (Operator n), D.length = k → flat D f

theorem step_degree {k : ℕ} {f : MapVec n} (hf : degree k f) :
    degree (k+1) (step f) := by
  induction k generalizing f with
  | zero =>
    intro D hD
    obtain ⟨S,rfl⟩ := List.length_eq_one_iff.mp hD
    intro A T
    have he (U : Operator n) : f U = f 0 := by simpa [mix_nil] using hf [] rfl 0 U
    simp only [mix_cons,mix_nil,step,he,LinearMap.add_apply,add_sub_cancel_left]
  | succ k ih =>
    intro D hD
    cases D with
    | nil => simp at hD
    | cons S L =>
      simp only [List.length_cons,Nat.succ.injEq] at hD
      let g := fun H => f (H+S)-f H
      have hg : degree k g := by
        intro I hI A T
        have hh := hf (S::I) (by simp [hI]) A T
        unfold g
        rw [mix_sub,mix_sub,mix_shift,mix_shift]
        exact hh
      have he : (fun H => step f (H+S)-step f H) =
          fun H => step g H+S (f (H+S)) := by
        funext H
        simp only [step,g,LinearMap.add_apply,map_sub]
        abel
      have hr (A : Operator n) : mixDiff (S::L) (step f) A =
          mixDiff L (step g) A + S (mixDiff L f (A+S)) := by
        rw [mix_cons,← mix_shift,← mix_sub,he,mix_add,mix_linear,mix_shift]
      intro A T
      rw [hr,hr,ih hg L hD,add_right_comm A T S,hf L hD]
end TwoPoint.Uniform
