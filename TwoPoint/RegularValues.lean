import TwoPoint.SchurWitness

/-! The one scale of the conditional estimate (2.6) used by the proof.
The pole cutoff, Gram restrictions, and power of the random coefficient
are specified separately. All expectations here use the actual product law. -/
noncomputable section
open MeasureTheory Real Set Filter
namespace TwoPoint.Uniform
variable {B N x y R h r C L K : ℝ} (m : Sample B)

def regularAt (N R x y h r C : ℝ) (W : m.Ω) :=
  away m W N x h → away m W N y h → ∀ a b : ℝ,
  (m.law.cols m.n).real (testPair m W N R x y (price R*r) a b) ≤
    C*(kStar m N x y W ^ (20:ℕ))*r^2 + C*r^2

/-- Sufficient two-dimensional specialization of Lemma 2.3.
Use h = exp(-αN), r = exp(-4αN). Both exponential errors may be
relaxed to O(r²) once α is sufficiently small. -/
def RegularValues (B : ℝ) :=
  ∀ K R : ℝ, 1 ≤ K → 1 ≤ R → ∃ α C : ℝ, 0 < α ∧ 1 ≤ C ∧
  ∀ᶠ N : ℝ in atTop, ∀ m : Sample B, m.N+1 = N → ∃ E : Set m.Ω,
    m.μ.real E ≤ C*(err (4*α) N)^2 ∧ ∀ W ∉ E, ∀ x y : ℝ, |x| ≤ K*N → |y| ≤ K*N →
    regularAt m N R x y (err α N) (err (4*α) N) C W

theorem data_cost {E : Set m.Ω} (hC : 1 ≤ C)
    (hE : m.μ.real E ≤ C*r^2) (hg : ∀ W ∉ E, regularAt m N R x y h r C W)
    (hi : Integrable (fun W => kStar m N x y W ^ (20:ℕ)) m.μ)
    (hL : (∫ W, kStar m N x y W ^ (20:ℕ) ∂m.μ) ≤ L) :
    m.dataLaw.real (schurData m N R x y h (price R*r)) ≤ C*(L+2)*r^2 := by
  have hc : 0 < C := by linarith
  let S := schurData m N R x y h (price R*r)
  let G := fun W => C*(kStar m N x y W ^ (20:ℕ))*r^2
  have hG : Integrable G m.μ := (hi.const_mul _).mul_const _
  have hp (W) : 0 ≤ G W := by unfold G; positivity
  obtain ⟨F,hF,_,ht,hu⟩ := fiber_residual m (S := S) (data_measurable m _ _ _ _ _ _) E hG hp
  have hf (W) : F W ≤ C*r^2 := by
    apply hu W _ (by positivity)
    intro hw a
    rcases Classical.em (away m W N x h ∧ away m W N y h) with H|H
    · rw [add_comm]
      apply le_trans _ (hg W hw H.1 H.2 ((x-√N*a)/N) ((y-√N*a)/N))
      exact measureReal_mono (fun _ hm => hm.2.2) (measure_ne_top _ _)
    have he : m.columnSection S W a = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h' => H ⟨h'.1,h'.2.1⟩
    rw [he,measureReal_empty]
    exact add_nonneg (by positivity) (hp W)
  have hf' := integral_mono hF (integrable_const _) hf
  rw [integral_const,probReal_univ,one_smul] at hf'
  have he : (∫ W, G W ∂m.μ) ≤ C*L*r^2 := by
    unfold G
    rw [integral_mul_const,integral_const_mul]
    gcongr
  apply ht.trans
  linarith

theorem averaged_regular (H : RegularValues B) (hK : 1 ≤ K) (hR : 1 ≤ R) :
    ∃ α D : ℝ, 0 < α ∧ 1 ≤ D ∧
    ∀ᶠ N : ℝ in atTop, ∀ (m : Sample B), m.N+1 = N → ∀ x y : ℝ,
      |x| ≤ K*N → |y| ≤ K*N →
      m.dataLaw.real (schurData m N R x y (err α N) (price R*err (4*α) N)) ≤
        D*(err (4*α) N)^2 := by
  obtain ⟨L,hL,hM⟩ := twentieth_moment B
  obtain ⟨α,C,hα,hC,hh⟩ := H K R hK hR
  refine ⟨α,C*(L+2),hα,one_le_mul_of_one_le_of_one_le hC (by linarith),?_⟩
  filter_upwards [hh] with N hN
  intro m hm x y hx hy
  obtain ⟨E,hE,he⟩ := hN m hm
  obtain ⟨hi,hL'⟩ := hM m N x y (by linarith)
  exact data_cost m hC hE (fun W hw => he W hw x y hx hy) hi hL'
end TwoPoint.Uniform
