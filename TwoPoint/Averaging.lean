import TwoPoint.Holder
import TwoPoint.Intervals

/-! §7. The conditional expectation implies Transfer. The marginal
cases i=0 or j=0 require no probability estimate for the missing ball.
The two-dimensional rectangle has product of radii exactly exp(-(i+j)). -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint

variable {B K P : ℝ} {r : ℕ} {m : Sample B} {D E : m.Ω → ℝ}

def Tracks (m : Sample B) (D : m.Ω → ℝ) (x : ℝ) :=
  ∀ ω t, 0 < t → t < 1 → D ω ≤ t → ω ∈ m.hit x t

def Rectangles (J : Family B) (m : Sample B) (P : ℝ) (D E : m.Ω → ℝ) :=
  ∀ i j : ℕ, Dominated J m P (i+j : ℝ) (m.μ.real (band D i ∩ band E j))

theorem err_index {i : ℕ} (hi : i ≠ 0) : err 1 i < 1 :=
  Real.exp_lt_one_iff.mpr (by have : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi
                              linarith)

theorem single_rectangles {x : ℝ}
    (hx : |x| ≤ K*m.N) (hp : m.N^r ≤ 2*P) (hd : Tracks m D x) :
    Rectangles (single B K r) m P D (fun _ => 1) := by
  intro i j
  refine ⟨measureReal_nonneg,measureReal_le_one,?_⟩
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · exact Or.inl (by simp [hi,hj])
    · refine Or.inr ⟨_,0,_,⟨x,hx,le_rfl,zero_le_one,rfl,rfl⟩,?_,(err_pos _ _).le,hp⟩
      refine measureReal_mono ?_ (measure_ne_top _ _)
      exact fun _ h => False.elim ((err_index hj).not_ge h.2.2)
  by_cases hj : j = 0
  · refine Or.inr ⟨_,err 1 i,_,⟨x,hx,(err_pos _ _).le,(err_index hi).le,rfl,rfl⟩,
      ?_,by simp [hj],hp⟩
    exact measureReal_mono (fun ω h => hd ω _ (err_pos _ _) (err_index hi) h.1.2)
      (measure_ne_top _ _)
  · refine Or.inr ⟨_,0,_,⟨x,hx,le_rfl,zero_le_one,rfl,rfl⟩,?_,(err_pos _ _).le,hp⟩
    exact measureReal_mono (fun _ h => False.elim ((err_index hj).not_ge h.2.2))
      (measure_ne_top _ _)

theorem double_rectangles {x y : ℝ}
    (hx : |x| ≤ K*m.N) (hy : |y| ≤ K*m.N) (hxy : x ≠ y)
    (hp : m.N^r*(sep x y)⁻¹ ≤ 2*P) (hd : Tracks m D x) (he : Tracks m E y) :
    Rectangles (double B K r) m P D E := by
  have hpm : m.N^r ≤ 2*P := (le_mul_of_one_le_right (pow_nonneg m.positive.le _)
    (sep_cost hxy)).trans hp
  intro i j
  refine ⟨measureReal_nonneg,measureReal_le_one,?_⟩
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · exact Or.inl (by simp [hi,hj])
    refine Or.inr ⟨_,err 1 j,_,Or.inl ⟨y,hy,(err_pos _ _).le,(err_index hj).le,rfl,rfl⟩,
      ?_,by simp [hi],hpm⟩
    exact measureReal_mono (fun ω h => he ω _ (err_pos _ _) (err_index hj) h.2.2)
      (measure_ne_top _ _)
  by_cases hj : j = 0
  · refine Or.inr ⟨_,err 1 i,_,Or.inl ⟨x,hx,(err_pos _ _).le,(err_index hi).le,rfl,rfl⟩,
      ?_,by simp [hj],hpm⟩
    exact measureReal_mono (fun ω h => hd ω _ (err_pos _ _) (err_index hi) h.1.2)
      (measure_ne_top _ _)
  refine Or.inr ⟨_,_,_,Or.inr ⟨x,y,err 1 i,err 1 j,hx,hy,hxy,(err_pos _ _).le,
    (err_index hi).le,(err_pos _ _).le,(err_index hj).le,rfl,rfl,rfl⟩,?_,?_,hp⟩
  · exact measureReal_mono (fun ω h => ⟨hd ω _ (err_pos _ _) (err_index hi) h.1.2,
      he ω _ (err_pos _ _) (err_index hj) h.2.2⟩) (measure_ne_top _ _)
  · simp only [err,mul_add,Real.exp_add,le_refl]

/-- An unbinned conditional estimate. F is the good-minor contribution,
D,E the two distances clipped above by one. For one location E=1.
Z includes the fixed within-band factor exp(7/4), the scale L^6 and
constant losses. The negligible region D or E ≤ exp(-n) is discarded
in the additive error, using the starting one-point estimate. -/
def Averaged (J J' : Family B) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℝ in atTop,
    ∀ (s : Sample B), s.N = n → ∀ p d P, J' s p d P →
    p ≤ A*err b n ∨ ∃ (m : Sample B) (D E F Z : m.Ω → ℝ),
      m.n+1 = s.n ∧ m.law = s.law ∧ Measurable D ∧ Measurable E ∧
      Rectangles J m P D E ∧ Integrable F m.μ ∧ Moment m.μ Z A ∧
      (∀ ω, 0 ≤ F ω ∧ F ω ≤ 1) ∧
      (∀ ω, 0 < F ω → err 1 n < D ω ∧ D ω ≤ 1 ∧ err 1 n < E ω ∧ E ω ≤ 1 ∧
        exp (7/4)*F ω ≤ d*P^6*(D ω*E ω)^(-7/8:ℝ)*Z ω) ∧
      p ≤ A*err b n + A*(∫ ω, F ω ∂m.μ)

theorem transfer_of_averaged {J J' : Family B} (v : Valid J') (H : Averaged J J') :
    Transfer J J' := by
  obtain ⟨A,hA,b,hb,h⟩ := H
  have hA0 : 0 < A := by linarith
  refine ⟨A*A,one_le_mul_of_one_le_of_one_le hA hA,b,hb,?_⟩
  filter_upwards [h] with n hn
  rintro s rfl p d P hJ
  have hd := (v _ _ _ _ hJ).2.1
  have hinc : A*err b s.N ≤ A*A*err b s.N :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA0.le hA) (err_pos _ _).le
  rcases hn s rfl p d P hJ with hsmall|⟨m,D,E,F,Z,hm,hl,hD,hE,hR,hF,hZ,h1,h2,hp⟩
  · exact Or.inl (hsmall.trans hinc)
  let S := fun i j => band D i ∩ band E j
  have hs : ∀ i j, MeasurableSet (S i j) :=
    fun i j => (band_measurable hD i).inter (band_measurable hE j)
  refine Or.inr ⟨m,fun i j => m.μ.real (S i j),hm,hl,fun i _ j _ => hR i j,?_⟩
  have hi := integral_cover s.n hs hF (fun ω => (h1 ω).1) (by
    intro ω hw
    obtain ⟨hd,hd',he,he',_⟩ := h2 ω hw
    obtain ⟨i,hi,hwi⟩ := band_cover hd hd'
    obtain ⟨j,hj,hwj⟩ := band_cover he he'
    exact ⟨i,hi,j,hj,hwi,hwj⟩)
  rw [mul_add]
  apply hp.trans
  apply add_le_add hinc
  rw [mul_assoc A A]
  apply mul_le_mul_of_nonneg_left _ hA0.le
  apply hi.trans
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  apply integrate_charge (hs i j) hF hZ hA hd (fun ω _ => (h1 ω).2)
  intro ω hw
  have hz := hZ.nonneg ω
  rcases (h1 ω).1.eq_or_lt with h0|h0
  · rw [← h0]
    positivity
  have hw' := band_weight hw.1 hw.2
  have ht := (h2 ω h0).2.2.2.2
  apply le_of_mul_le_mul_left _ (exp_pos (7/4))
  apply ht.trans
  convert mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ d*P^6)) hz using 1
  ring

end TwoPoint
