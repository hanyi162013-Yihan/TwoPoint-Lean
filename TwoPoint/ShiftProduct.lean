import TwoPoint.MonicSpread
/-! The product of linear factors in §6.3 annihilates a generator
modulo a Krylov space, irrespective of multiplicity or dependence. -/
noncomputable section
open Real Finset
namespace TwoPoint.Uniform
variable {n : ℕ} (H : Operator n) {w u : Vec n} {s t K C : ℝ}

def chain (H : Operator n) : List ℝ → Operator n :=
  List.rec (LinearMap.id) fun a _ T => (shift H a).comp T

theorem chain_nil : chain H [] = LinearMap.id := rfl
theorem chain_cons (a : ℝ) (L : List ℝ) (x : Vec n) :
    chain H (a::L) x = H (chain H L x) - a • chain H L x := rfl

theorem chain_comm (L : List ℝ) (x : Vec n) : chain H L (H x) = H (chain H L x) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [chain_cons,chain_cons,ih,map_sub,map_smul]

theorem chain_kry (L : List ℝ) (w : Vec n) : chain H L w ∈ Kry H w (L.length+1) := by
  induction L with
  | nil => exact kry_power H w 0
  | cons a L ih =>
    rw [chain_cons,List.length_cons]
    exact (Kry H w _).sub_mem (kry_step H w ih)
      ((Kry H w _).smul_mem a (kry_inc H w _ ih))

theorem annihilate (L : List ℝ) (hs : s ∈ L) (hu : H u = s • u+t • w) :
    chain H L u ∈ Kry H w L.length := by
  induction L with
  | nil => simp at hs
  | cons a L ih =>
    rw [chain_cons,List.length_cons]
    rcases List.mem_cons.mp hs with he|he
    · rw [← he,← chain_comm,hu,map_add,map_smul,map_smul,add_sub_cancel_left]
      exact (Kry H w _).smul_mem t (chain_kry H L w)
    exact (Kry H w _).sub_mem (kry_step H w (ih he))
      ((Kry H w _).smul_mem a (kry_inc H w _ (ih he)))

theorem chain_bound (hC : 0 < C) (hK : 0 ≤ K) (hH : ∀ x, ‖H x‖ ≤ C*‖x‖)
    (L : List ℝ) (hL : ∀ a ∈ L, |a| ≤ K) (x : Vec n) :
    ‖chain H L x‖ ≤ (C+K)^L.length*‖x‖ := by
  induction L with
  | nil => simp [chain_nil]
  | cons a L ih =>
    rw [List.length_cons,pow_succ',mul_assoc]
    exact (shift_bound hH (hL a List.mem_cons_self) _).trans
      (mul_le_mul_of_nonneg_left (ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)))
        (by positivity))

def appendZero (k : ℕ) (f : ℕ → ℝ) (i : ℕ) := if i = k then 0 else f i

theorem low_append (v : Vec n) (k : ℕ) (f : ℕ → ℝ) :
    low H v (appendZero k f) (k+1) = H (low H v f k) := by
  rw [low_succ,low_congr H v (appendZero k f) f (fun i hi => by simp [appendZero,hi.ne])]
  simp [appendZero]

theorem chain_coeff (hK : 0 ≤ K) (L : List ℝ) (hL : ∀ a ∈ L, |a| ≤ K) :
    ∃ f, CoeffBound L.length ((1+K)^L.length) f ∧
      ∀ v, chain H L v = power H v L.length+low H v f L.length := by
  induction L with
  | nil =>
    exact ⟨fun _ => 0,fun i hi => (Nat.not_lt_zero i hi).elim,
      fun v => by simp only [chain_nil,LinearMap.id_apply,List.length_nil,
        power_zero,low_zero,add_zero]⟩
  | cons a L ih =>
    obtain ⟨f,hf,he⟩ := ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
    let k := L.length
    have ha := hL a List.mem_cons_self
    let g := fun i => appendZero k f i+(-a)*prepend 1 f i
    refine ⟨g,?_,?_⟩
    · intro i hi
      change i < k+1 at hi
      have h₁ : |appendZero k f i| ≤ (1+K)^k := by
        unfold appendZero
        split
        · rw [abs_zero]; positivity
        exact hf i (by unfold k at *; omega)
      have h₂ : |prepend 1 f i| ≤ (1+K)^k := by
        unfold prepend
        split
        · rw [abs_one]; exact one_le_pow₀ (by linarith)
        exact hf _ (by unfold k at *; omega)
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_neg,List.length_cons,pow_succ']
      exact (add_le_add h₁ (mul_le_mul ha h₂ (abs_nonneg _) hK)).trans_eq
        (by unfold k; ring)
    intro v
    unfold g k
    rw [chain_cons,he,List.length_cons,low_add,low_smul,low_append,low_prepend,
      power_succ,one_smul,map_add,neg_smul]
    abel
end TwoPoint.Uniform
