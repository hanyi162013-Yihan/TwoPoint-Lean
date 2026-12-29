import TwoPoint.QuadraticStep

/-! The Hilbert–Schmidt budget in the one-coordinate integration. -/
noncomputable section
open Real Finset
namespace TwoPoint.RealForm
variable {n : ℕ} {A : RealForm (n+1)} {k r : ℝ}

theorem Contract.block (h : Contract A r) (ha : Symm A) :
    Contract (RealForm.block A) r := by
  intro x
  let z : Fin (n+1) → ℝ := Fin.cons (0:ℝ) x
  have hz : z 0 = 0 := rfl
  have hx : (fun i : Fin n => z i.succ) = x := by funext i; simp [z]
  have he : (fun i : Fin n => action A z i.succ) = action (RealForm.block A) x := by
    funext i
    rw [(action_split ha z).2,hx,hz,mul_zero,zero_add]
  have hh := h z
  rw [mass_split (action _ _),he,mass_split z,hx,hz,zero_pow (by decide : 2 ≠ 0),zero_add] at hh
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans hh

theorem weight_split (ha : Symm A) :
    weight A = (A 0 0)^2+2*mass (first A)+weight (block A) := by
  rw [weight,Fin.sum_univ_succ,mass_split (A 0)]
  have he (i : Fin n) : mass (A i.succ) = (first A i)^2+mass (block A i) := by
    rw [mass_split,ha i.succ 0]
    rfl
  simp_rw [he]
  rw [sum_add_distrib]
  change (A 0 0)^2+mass (first A)+(mass (first A)+weight (block A)) = _
  ring

theorem weight_update (A : RealForm (n+1)) (k : ℝ) :
    weight (update A k) = weight (block A)+2*k*quad (block A) (first A)+k^2*mass (first A)^2 := by
  have hh (i : Fin n) : mass (update A k i) = mass (block A i)+
      2*k*(first A i*action (block A) (first A) i)+k^2*(first A i)^2*mass (first A) := by
    unfold mass action rowForm
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold update
    ring
  rw [weight]
  simp_rw [hh]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,← mul_sum]
  change weight (block A)+2*k*quad (block A) (first A)+
    k^2*mass (first A)*mass (first A) = _
  ring

theorem weight_drop (hr : 0 < r) (hk : 0 < k) (hkr : k*r ≤ 1/4)
    (h : Contract A r) (ha : Symm A) :
    weight (update A k)+(A 0 0)^2+mass (first A) ≤ weight A := by
  have he := quad_le hr (h.block ha) (first A)
  have hh : mass (first A) ≤ r^2 := by linarith [h.first_bound ha,sq_nonneg (A 0 0)]
  have hp := mass_nonneg (first A)
  have h₁ : 2*k*r+(k*r)^2 ≤ 1 := by nlinarith [mul_pos hk hr]
  rw [weight_update,weight_split ha]
  linarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*k),
    mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ k^2*mass (first A)),
    mul_le_mul_of_nonneg_right h₁ hp]

theorem trace_update (A : RealForm (n+1)) (k : ℝ) :
    trace (update A k)+A 0 0 = trace A+k*mass (first A) := by
  have ht : trace A = A 0 0+trace (block A) := Fin.sum_univ_succ _
  rw [ht]
  simp only [trace,update,mul_assoc,← sq,sum_add_distrib,← mul_sum,mass]
  ring

theorem quad_update (A : RealForm (n+1)) (k : ℝ) (x : Fin n → ℝ) :
    quad (update A k) x = quad (block A) x + k*(rowForm (first A) x)^2 := by
  have he (i : Fin n) : x i*action (update A k) x i =
      x i*action (block A) x i + k*rowForm (first A) x*(first A i*x i) := by
    rw [action_update]; ring
  change (∑ i, x i*action (update A k) x i) = _
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum]
  change quad (block A) x+k*rowForm (first A) x*rowForm (first A) x = _
  ring

theorem quad_split (ha : Symm A) (x : Fin (n+1) → ℝ) :
    quad A x = A 0 0*(x 0)^2+2*rowForm (first A) (fun i : Fin n => x i.succ)*x 0+
      quad (block A) (fun i : Fin n => x i.succ) := by
  change (∑ i, x i*action A x i) = _
  rw [Fin.sum_univ_succ,(action_split ha x).1]
  simp_rw [(action_split ha x).2,mul_add]
  rw [sum_add_distrib]
  have hh (i : Fin n) : x i.succ*(first A i*x 0) = first A i*x i.succ*x 0 := by ring
  simp_rw [hh]
  rw [← sum_mul]
  unfold quad rowForm
  ring
end TwoPoint.RealForm
