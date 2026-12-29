import TwoPoint.FrameEquation

/-! Nets in bounded coefficient spaces. Only the r²+r coefficients in
(10.3) are discretized, with r at most two. -/
noncomputable section
open Real Finset
namespace TwoPoint
variable {M t : ℝ} {r : ℕ} {ι : Type}

theorem radius_net (hM : 0 < M) (ht : 0 < t) (f : ι → Vec r) (hf : ∀ i, ‖f i‖ ≤ M) :
    ∃ J : Finset ι, (J.card:ℝ) ≤ (1+2*M/t)^r ∧ ∀ i, ∃ j ∈ J, ‖f i-f j‖ ≤ t := by
  obtain ⟨J,hJ,hnet⟩ := subset_net (fun i => M⁻¹ • f i) (show 0 < M⁻¹*t by positivity)
    (fun i => by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hM,mul_one]
      exact hf i)
  rw [show 2/(M⁻¹*t) = 2*M/t by field_simp] at hJ
  refine ⟨J,hJ,fun i => ?_⟩
  obtain ⟨j,hj,h⟩ := hnet i
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)] at h
  exact ⟨j,hj,le_of_mul_le_mul_left h (by positivity : 0 < M⁻¹)⟩

theorem scalar_cover (hM : 0 < M) (ht : 0 < t) :
    ∃ J : Finset ℝ, (J.card:ℝ) ≤ 1+2*M/t ∧ ∀ x, |x| ≤ M → ∃ y ∈ J, |x-y| ≤ t := by
  let I := {x : ℝ // |x| ≤ M}
  let f := fun x : I => x.val • axis (0 : Fin 1)
  have hf (x) : ‖f x‖ ≤ M := by
    unfold f
    rw [norm_smul,Real.norm_eq_abs,show ‖axis (0 : Fin 1)‖ = 1 by
      simp [axis,PiLp.norm_single],mul_one]
    exact x.property
  obtain ⟨J,hJ,hnet⟩ := radius_net hM ht f hf
  rw [pow_one] at hJ
  refine ⟨J.image Subtype.val,(Nat.cast_le.mpr card_image_le).trans hJ,?_⟩
  intro x hx
  obtain ⟨y,hy,h⟩ := hnet ⟨x,hx⟩
  unfold f at h
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,show ‖axis (0 : Fin 1)‖ = 1 by
    simp [axis,PiLp.norm_single],mul_one] at h
  exact ⟨y.val,mem_image_of_mem _ hy,h⟩

theorem ball_cover (hM : 0 < M) (ht : 0 < t) (r : ℕ) :
    ∃ J : Finset (Vec r), (J.card:ℝ) ≤ (1+2*M/t)^r ∧
      ∀ x, ‖x‖ ≤ M → ∃ y ∈ J, ‖x-y‖ ≤ t := by
  classical
  obtain ⟨J,hJ,h⟩ := radius_net hM ht (fun x : {v : Vec r // ‖v‖ ≤ M} => x.val)
    (fun x => x.property)
  refine ⟨J.image Subtype.val,(Nat.cast_le.mpr card_image_le).trans hJ,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := h ⟨x,hx⟩
  exact ⟨y.val,mem_image_of_mem _ hy,hxy⟩

def paramCount (M t : ℝ) := ((1+2*M)/t)^6

theorem parameter_cover (hM : 0 < M) (ht : 0 < t) (ht' : t ≤ 1) (hr : r ≤ 2) :
    ∃ (J : Finset (Vec r)) (S : Finset ℝ),
      (Fintype.card (Fin r → ↥J × ↥S) : ℝ) ≤ paramCount M t ∧
      (∀ x, ‖x‖ ≤ M → ∃ y ∈ J, ‖x-y‖ ≤ t) ∧
      (∀ a, |a| ≤ M → ∃ b ∈ S, |a-b| ≤ t) := by
  obtain ⟨J,hJ,hj⟩ := ball_cover hM ht r
  obtain ⟨S,hS,hs⟩ := scalar_cover hM ht
  refine ⟨J,S,?_,hj,hs⟩
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,
    Nat.cast_pow,Nat.cast_mul]
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul hJ hS (by positivity) (by positivity)) _).trans
  rw [← pow_succ,← pow_mul]
  have hh : 1+2*M/t ≤ (1+2*M)/t := by rw [add_div]; linarith [(one_le_div ht).mpr ht']
  apply (pow_le_pow_left₀ (by positivity) hh _).trans
  unfold paramCount
  exact pow_le_pow_right₀ ((le_add_of_nonneg_right (by positivity)).trans hh) (by nlinarith)
end TwoPoint
