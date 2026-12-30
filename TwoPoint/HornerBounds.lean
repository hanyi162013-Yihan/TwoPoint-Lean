import TwoPoint.Horner
/-! Uniform control of lower coefficients using a sequence of distances
to the previously generated Krylov subspace. -/
noncomputable section
open Real Finset
namespace TwoPoint.Uniform
variable {n k : ℕ} {H : Operator n} {v w u : Vec n} {C D d ε : ℝ}
  {f g : ℕ → ℝ}

def PowerGap (H : Operator n) (w : Vec n) (k : ℕ) (d : ℝ) :=
  ∀ y ∈ Kry H w k, d ≤ ‖power H w k + y‖

def Controlled (H : Operator n) (w : Vec n) (k : ℕ) (D : ℝ) :=
  ∀ f : ℕ → ℝ, ∀ i < k, |f i| ≤ D*‖low H w f k‖

theorem power_bound (hH : ∀ v, ‖H v‖ ≤ C*‖v‖) (hC : 0 ≤ C) (hw : ‖w‖ = 1)
    (k : ℕ) : ‖power H w k‖ ≤ C^k := by
  induction k with
  | zero => rw [power_zero,hw,pow_zero]
  | succ k ih =>
    rw [power_succ,pow_succ']
    exact (hH _).trans (mul_le_mul_of_nonneg_left ih hC)

theorem PowerGap.head (h : PowerGap H w k d) (hd : 0 < d) (f : ℕ → ℝ) :
    |f 0| ≤ ‖low H w f (k+1)‖/d := by
  by_cases hz : f 0 = 0
  · rw [hz,abs_zero]; positivity
  let y := low H w (fun i => f (i+1)) k
  have hy : y ∈ Kry H w k := ⟨_,rfl⟩
  rw [le_div_iff₀ hd,low_head]
  apply (mul_le_mul_of_nonneg_left (h _ ((Kry H w k).smul_mem (f 0)⁻¹ hy))
    (abs_nonneg (f 0))).trans
  rw [← Real.norm_eq_abs,← norm_smul,smul_add,smul_inv_smul₀ hz]

theorem control_step (h : Controlled H w k D) (hg : PowerGap H w k d)
    (hd : 0 < d) (hD : 0 < D) (hC : 0 < C)
    (hH : ∀ v, ‖H v‖ ≤ C*‖v‖) (hw : ‖w‖ = 1) :
    Controlled H w (k+1) (1/d + D*(1+C^k/d)) := by
  intro f i hi
  let r := ‖low H w f (k+1)‖
  have hr : 0 ≤ r := norm_nonneg _
  have hf := hg.head hd f
  rw [add_mul]
  cases i with
  | zero =>
    rw [div_mul_eq_mul_div,one_mul]
    exact hf.trans (le_add_of_nonneg_right (by positivity))
  | succ i =>
    have he : low H w (fun j => f (j+1)) k =
        low H w f (k+1) - f 0 • power H w k := by
      rw [low_head H w f,add_sub_cancel_left]
    apply (h (fun j => f (j+1)) i (by omega)).trans
    apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hD.le
    rw [he]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    apply (add_le_add le_rfl (mul_le_mul hf (power_bound hH hC.le hw k) (norm_nonneg _)
      (by positivity))).trans
    exact le_of_eq (by ring)

theorem monic_move {p q : ℕ → Vec n} (hC : 0 < C) (he : 0 ≤ ε)
    (hH : ∀ v, ‖H v‖ ≤ C*‖v‖) (hv : ‖v-u‖ ≤ ε)
    (hp : ∀ i < k, ‖p i-q i‖ ≤ ε) :
    ‖monic v p k H - monic u q k H‖ ≤ (C+1)^k*ε := by
  induction k with
  | zero => simpa only [monic_zero,pow_zero,one_mul] using hv
  | succ k ih =>
    have hk := ih (fun i hi => hp i (by omega))
    simp only [monic_succ,step,add_sub_add_comm,← map_sub]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((hH _).trans (mul_le_mul_of_nonneg_left hk hC.le))
      (hp k (by omega))).trans
    have h := mul_le_mul_of_nonneg_right
      (one_le_pow₀ (show 1 ≤ C+1 by linarith) (n := k)) he
    rw [pow_succ]
    linarith
end TwoPoint.Uniform
