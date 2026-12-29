import TwoPoint.SquareMGF
import TwoPoint.DampingStep

/-! A rank-one update for an elementary proof of the quadratic-form
concentration used in (4.3). All arrays are real symmetric. The
contraction bound survives integrating out the first variable. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint

abbrev RealForm (n : ℕ) := Fin n → Fin n → ℝ

namespace RealForm
variable {n : ℕ} {k r : ℝ}

def mass (v : Fin n → ℝ) := ∑ i, (v i)^2
def action (A : RealForm n) (x : Fin n → ℝ) := fun i => rowForm (A i) x
def quad (A : RealForm n) (x : Fin n → ℝ) := rowForm x (action A x)
def trace (A : RealForm n) := ∑ i, A i i
def weight (A : RealForm n) := ∑ i, mass (A i)
def Symm (A : RealForm n) := ∀ i j, A i j = A j i
def Contract (A : RealForm n) (r : ℝ) := ∀ x, mass (action A x) ≤ r^2*mass x

def first (A : RealForm (n+1)) := fun i : Fin n => A 0 i.succ
def block (A : RealForm (n+1)) : RealForm n := fun i j => A i.succ j.succ
def update (A : RealForm (n+1)) (k : ℝ) : RealForm n :=
  fun i j => block A i j + k*first A i*first A j

theorem mass_nonneg (v : Fin n → ℝ) : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _

theorem quad_le {A : RealForm n} (hr : 0 < r) (h : Contract A r) (x : Fin n → ℝ) :
    quad A x ≤ r*mass x := by
  have hh : 2*r*quad A x ≤ r^2*mass x+mass (action A x) := by
    unfold quad rowForm mass
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (r*x i-action A x i)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  linarith [h x]

variable {A : RealForm (n+1)}

theorem Symm.update (h : Symm A) (k : ℝ) : Symm (RealForm.update A k) := by
  intro i j
  unfold RealForm.update block
  rw [h i.succ j.succ]
  ring

theorem Contract.first_bound (h : Contract A r) (ha : Symm A) :
    (A 0 0)^2+mass (first A) ≤ r^2 := by
  let x := fun i : Fin (n+1) => if i = 0 then (1:ℝ) else 0
  have hx : mass x = 1 := by simp [mass,x,ite_pow]
  have he (i) : action A x i = A 0 i := by simp [action,rowForm,x,ha i 0]
  have hh := h x
  rw [hx,mul_one,mass,Fin.sum_univ_succ] at hh
  simp_rw [he] at hh
  exact hh

theorem Contract.entry (hr : 0 < r) (h : Contract A r) (ha : Symm A) :
    |A 0 0| ≤ r := by
  apply le_of_sq_le_sq _ hr.le
  rw [sq_abs]
  linarith [h.first_bound ha,mass_nonneg (first A)]

theorem mass_split (x : Fin (n+1) → ℝ) :
    mass x = (x 0)^2+mass (fun i : Fin n => x i.succ) := Fin.sum_univ_succ _

theorem action_split (ha : Symm A) (x : Fin (n+1) → ℝ) :
    action A x 0 = A 0 0*x 0+rowForm (first A) (fun i : Fin n => x i.succ) ∧
    ∀ i : Fin n, action A x i.succ = first A i*x 0+action (block A)
      (fun j : Fin n => x j.succ) i := by
  constructor
  · exact Fin.sum_univ_succ _
  intro i
  unfold action rowForm first block
  rw [Fin.sum_univ_succ,ha i.succ 0]

theorem action_update (A : RealForm (n+1)) (k : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    action (update A k) x i =
      action (block A) x i+k*first A i*rowForm (first A) x := by
  simp only [action,update,rowForm,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem Contract.update (hr : 0 < r) (hk : 0 < k) (hkr : k*r ≤ 1/2)
    (h : Contract A r) (ha : Symm A) : Contract (RealForm.update A k) r := by
  intro x
  let u := rowForm (first A) x
  let z : Fin (n+1) → ℝ := Fin.cons (k*u) x
  have hz : z 0 = k*u := rfl
  have hx : (fun i : Fin n => z i.succ) = x := by funext i; simp [z]
  obtain ⟨hf,ht⟩ := action_split ha z
  rw [hz,hx] at hf
  have ht' : (fun i : Fin n => action A z i.succ) = action (RealForm.update A k) x := by
    funext i
    rw [ht,hz,hx,action_update]
    unfold u; ring
  have h₁ := h z
  rw [mass_split (action _ _),mass_split z,ht',hz,hx,hf] at h₁
  have ha' := (abs_le.mp (h.entry hr ha)).1
  have h₂ : (k*r)^2 ≤ (A 0 0*k+1)^2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  change (A 0 0*(k*u)+u)^2+_ ≤ _ at h₁
  linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg u)]
end RealForm
end TwoPoint
