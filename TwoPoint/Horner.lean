import TwoPoint.MonicTail
/-! Scalar coefficients are read in Horner order. The lower-degree
polynomial uses exactly the first k entries, even with zero padding. -/
noncomputable section
open Real Finset
namespace TwoPoint.Uniform
variable {n k : ℕ} (H : Operator n) (v : Vec n) (f g : ℕ → ℝ)

def power (H : Operator n) (v : Vec n) : ℕ → Vec n := Nat.rec v (fun _ x => H x)
def low (H : Operator n) (v : Vec n) (f : ℕ → ℝ) : ℕ → Vec n :=
  Nat.rec 0 fun j x => H x+f j • v

theorem power_zero : power H v 0 = v := rfl
theorem power_succ (k : ℕ) : power H v (k+1) = H (power H v k) := rfl
theorem low_zero : low H v f 0 = 0 := rfl
theorem low_succ (k : ℕ) : low H v f (k+1) = H (low H v f k)+f k • v := rfl

theorem low_head (k : ℕ) :
    low H v f (k+1) = f 0 • power H v k + low H v (fun i => f (i+1)) k := by
  induction k with
  | zero => rw [low_succ,low_zero,map_zero,zero_add,power_zero,low_zero,add_zero]
  | succ k ih =>
    rw [low_succ,ih,map_add,map_smul,low_succ H v (fun i => f (i+1)),power_succ,add_assoc]

theorem low_congr (h : ∀ i < k, f i = g i) : low H v f k = low H v g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [low_succ,low_succ,ih (fun i hi => h i (by omega)),h k (by omega)]

theorem low_add (k : ℕ) :
    low H v (fun i => f i + g i) k = low H v f k+low H v g k := by
  induction k with
  | zero => rw [low_zero,low_zero,low_zero,zero_add]
  | succ k ih =>
    rw [low_succ,ih,map_add,add_smul,low_succ,low_succ]
    abel

theorem low_smul (t : ℝ) (k : ℕ) :
    low H v (fun i => t*f i) k = t • low H v f k := by
  induction k with
  | zero => rw [low_zero,low_zero,smul_zero]
  | succ k ih => rw [low_succ,ih,map_smul,low_succ,smul_add,smul_smul]

theorem low_null (k : ℕ) : low H v (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [low_succ,ih,map_zero,zero_smul,add_zero]

theorem horner (w : Vec n) (k : ℕ) :
    monic v (fun i => f i • v + g i • w) k H =
      power H v k + low H v f k + low H w g k := by
  induction k with
  | zero => simp only [monic_zero,power_zero,low_zero,add_zero]
  | succ k ih =>
    simp only [monic_succ,step,ih,power_succ,low_succ,map_add]
    abel

def prepend (a : ℝ) (f : ℕ → ℝ) (i : ℕ) := if i = 0 then a else f (i-1)
theorem low_prepend (k : ℕ) (a : ℝ) :
    low H v (prepend a f) (k+1) = a • power H v k + low H v f k := by
  rw [low_head]
  simp [prepend]

def Kry (H : Operator n) (v : Vec n) (k : ℕ) : Submodule ℝ (Vec n) where
  carrier := {u | ∃ f : ℕ → ℝ, low H v f k = u}
  zero_mem' := ⟨_,low_null H v k⟩
  add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_,low_add H v a b k⟩
  smul_mem' := by rintro t _ ⟨a,rfl⟩; exact ⟨_,low_smul H v a t k⟩

theorem kry_inc (k : ℕ) : Kry H v k ≤ Kry H v (k+1) := by
  rintro _ ⟨a,rfl⟩
  exact ⟨prepend 0 a,by rw [low_prepend,zero_smul,zero_add]⟩

theorem kry_power (k : ℕ) : power H v k ∈ Kry H v (k+1) :=
  ⟨prepend 1 (fun _ => 0),by rw [low_prepend,one_smul,low_null,add_zero]⟩

theorem kry_step {u : Vec n} (hu : u ∈ Kry H v k) : H u ∈ Kry H v (k+1) := by
  obtain ⟨a,rfl⟩ := hu
  let b := fun i => if i = k then 0 else a i
  exact ⟨b,by rw [low_succ,low_congr H v b a (fun i hi => by simp [b,hi.ne])]
              simp [b]⟩
end TwoPoint.Uniform
