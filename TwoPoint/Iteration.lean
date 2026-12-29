import TwoPoint.Cells

/-! A uniform six-step bootstrap. A test family records a probability p,
a product of radii d and a deterministic cost P. The transfer hypothesis
is a statement about the deleted-column tests, with the lower-dimensional
probabilities still unevaluated. -/
noncomputable section
open Finset Filter
namespace TwoPoint

abbrev Family (B : ℝ) := Sample B → ℝ → ℝ → ℝ → Prop
variable {B : ℝ}

def Valid (J : Family B) := ∀ s p d P, J s p d P → p ≤ 1 ∧ 0 ≤ d ∧ 1 ≤ P

def Rate (J : Family B) (a : ℝ) (k : ℕ) :=
  Bound B fun s p x => ∃ d P, J s p d P ∧ x = P^k * d^a

def Dominated (J : Family B) (m : Sample B) (P z w : ℝ) :=
  0 ≤ w ∧ w ≤ 1 ∧ (z = 0 ∨ ∃ p d Q, J m p d Q ∧ w ≤ p ∧ d ≤ err 1 z ∧ Q ≤ 2*P)

/-- A sufficient binned version of the conditional estimate (7.5).
The first alternative covers tiny radii. The second uses mass w i j
in the bin with log S₁ in [i,i+1) and log S₂ in [j,j+1).
Indices at zero can be controlled by a marginal. The exterior region
and discarded minors are included in the additive error. -/
def Transfer (J J' : Family B) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℝ in atTop,
    ∀ (s : Sample B), s.N = n → ∀ p d P, J' s p d P →
    p ≤ A*err b n ∨ ∃ (m : Sample B) (w : ℕ → ℕ → ℝ),
      m.n + 1 = s.n ∧ m.law = s.law ∧
      (∀ i ∈ range s.n, ∀ j ∈ range s.n, Dominated J m P (i+j : ℝ) (w i j)) ∧
      p ≤ A*(err b n + ∑ i ∈ range s.n, ∑ j ∈ range s.n,
        charge P d (w i j) (i+j : ℝ))

theorem improve {J J' : Family B} (v : Valid J) (v' : Valid J') (T : Transfer J J')
    {a : ℝ} (ha : 0 < a) {k : ℕ} (H : Rate J a k) : Rate J' (gain a) (k+6) := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  obtain ⟨A,hA,b,hb,g⟩ := T
  let e := min b (c/4)
  let F := C * (2:ℝ)^k
  let G := geomCost (slack a)
  have hC0 : 0 < C := by linarith
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))
  have hF0 : 0 < F := by linarith
  have hG : 0 ≤ G := sq_nonneg _
  have he : 0 < e := by unfold e; positivity
  have hA0 : 0 < A := by linarith
  have hfe : 1 ≤ 1+2*F+2*F*G := by nlinarith
  have hec : e < c/2 := by unfold e; linarith [min_le_right b (c/4)]
  refine bound_large (one_le_mul_of_one_le_of_one_le hA hfe) he ?_ ?_
  · rintro s p _ ⟨d,P,hJ,rfl⟩
    obtain ⟨hp,hd,hP⟩ := v' _ _ _ _ hJ
    have hP0 : 0 < P := by linarith
    exact ⟨hp,by positivity⟩
  filter_upwards [g,absorb 2 hec,eventually_ge_atTop (2:ℝ)] with n hT hE hn
  rintro s rfl p _ ⟨d,P,hJ,rfl⟩
  obtain ⟨_,hd,hP⟩ := v' _ _ _ _ hJ
  have hP0 : 0 < P := by linarith
  have hd' : 0 ≤ P^(k+6)*d^(gain a) := by positivity
  have he' := err_pos e s.N
  have heb : err b s.N ≤ err e s.N := err_mono (min_le_left _ _) s.positive.le
  rw [mul_assoc A]
  rcases hT s rfl p d P hJ with hs|⟨m,w,hm,_,hw,hp⟩
  · exact hs.trans (mul_le_mul_of_nonneg_left
      ((heb.trans (le_add_of_nonneg_left hd')).trans
        (le_mul_of_one_le_left (by positivity) hfe)) hA0.le)
  have hm' : m.N+1 = s.N := by exact_mod_cast hm
  have herr : err c m.N ≤ err (c/2) s.N :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcell : ∀ i ∈ range s.n, ∀ j ∈ range s.n,
      w i j ≤ F*(P^k * err a (i+j : ℝ) + err (c/2) s.N) := by
    intro i hi j hj
    obtain ⟨_,hw1,hz|⟨p',d',Q,hQ,hp',hdq,hQP⟩⟩ := hw i hi j hj
    · rw [hz,show err a 0 = 1 by simp [err],mul_one]
      exact hw1.trans (one_le_mul_of_one_le_of_one_le hF
        (le_add_of_le_of_nonneg (one_le_pow₀ hP) (err_pos _ _).le))
    obtain ⟨_,hd0,hQ1⟩ := v _ _ _ _ hQ
    have hk := pow_le_pow_left₀ (by linarith : 0 ≤ Q) hQP k
    rw [mul_pow] at hk
    have hr := Real.rpow_le_rpow hd0 hdq ha.le
    rw [err_power, one_mul] at hr
    refine (hp'.trans (h _ _ _ ⟨d',Q,hQ,rfl⟩)).trans ?_
    unfold F
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC0.le
    rw [mul_add, ← mul_assoc ((2:ℝ)^k)]
    exact add_le_add (mul_le_mul hk hr (by positivity) (by positivity))
      (herr.trans (le_mul_of_one_le_left (err_pos _ _).le (one_le_pow₀ (by norm_num))))
  have hsum := cells_sum (slack_pos ha)
    (M := 2*F*(P^(k+6)*d^(gain a))) (E := 2*F*err (c/2) s.N)
    (by positivity) s.n (fun i j => charge P d (w i j) (i+j : ℝ))
    (fun i hi j hj => cell_estimate ha (hw i hi j hj).1 (hw i hi j hj).2.1
      hP hd hF (err_pos _ _).le (hcell i hi j hj))
  have hE' : s.N^2 * err (c/2) s.N ≤ err e s.N := by norm_num at hE; exact hE
  apply hp.trans
  apply mul_le_mul_of_nonneg_left _ hA0.le
  apply (add_le_add heb hsum).trans
  change err e s.N + (2*F*(P^(k+6)*d^(gain a))*G + s.N^2*(2*F*err (c/2) s.N)) ≤ _
  have h1 := mul_le_mul_of_nonneg_left hE' (by positivity : 0 ≤ 2*F)
  have h2 := mul_nonneg (by positivity : 0 ≤ 1+2*F) hd'
  have h3 := mul_nonneg (by positivity : 0 ≤ 2*F*G) he'.le
  linarith only [h1,h2,h3]

theorem iterate_six (J : ℕ → Family B) (V : ∀ i ≤ 6, Valid (J i))
    (T : ∀ i < 6, Transfer (J i) (J (i+1))) {a : ℝ} {k : ℕ}
    (ha : 0 < a) (ha6 : gain (gain (gain (gain (gain (gain a))))) = 1)
    (H : Rate (J 0) a k) : Rate (J 6) 1 (k+36) := by
  have step := fun (i : ℕ) (hi : i < 6) =>
    @improve B (J i) (J (i+1)) (V i hi.le) (V (i+1) hi) (T i hi)
  have h1 := step 0 (by decide) ha H
  have h2 := step 1 (by decide) (gain_pos ha) h1
  have h3 := step 2 (by decide) (gain_pos (gain_pos ha)) h2
  have h4 := step 3 (by decide) (gain_pos (gain_pos (gain_pos ha))) h3
  have h5 := step 4 (by decide) (gain_pos (gain_pos (gain_pos (gain_pos ha)))) h4
  have h6 := step 5 (by decide) (gain_pos (gain_pos (gain_pos (gain_pos (gain_pos ha))))) h5
  rw [ha6] at h6
  exact h6

theorem one_six : gain (gain (gain (gain (gain (gain (8/15)))))) = 1 := by
  norm_num [gain, min_def]

theorem pair_six : gain (gain (gain (gain (gain (gain (1/2)))))) = 1 := by
  norm_num [gain, min_def]

end TwoPoint
