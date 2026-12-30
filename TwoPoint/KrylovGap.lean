import TwoPoint.MonicNet
/-! Uniform Krylov distances at each fixed degree. We retain a
prescribed unit vector and an operator norm bound throughout. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint.Uniform
variable {B C D : ℝ}

abbrev OpProperty := ∀ {n : ℕ}, Operator n → Vec n → Prop

def Typical (B C : ℝ) (P : OpProperty) :=
  ∃ A a : ℝ, 0 ≤ A ∧ 0 < a ∧ ∀ᶠ N : ℝ in atTop, ∀ m : Sample B, m.N = N →
    ∀ w : Vec m.n, ‖w‖ = 1 → ∃ E : Set m.Ω, m.μ.real E ≤ A*err a N ∧
    ∀ x ∉ E, (∀ z, ‖m.normalized x z‖ ≤ C*‖z‖) → P (m.normalized x) w

theorem Typical.combine {P Q R : OpProperty} (hp : Typical B C P) (hq : Typical B C Q)
    (h : ∀ {n} (H : Operator n) (w : Vec n), ‖w‖ = 1 → (∀ z, ‖H z‖ ≤ C*‖z‖) →
      P H w → Q H w → R H w) : Typical B C R := by
  obtain ⟨A,a,hA,ha,fp⟩ := hp
  obtain ⟨L,b,hL,hb,fq⟩ := hq
  refine ⟨A+L,min a b,by positivity,by positivity,?_⟩
  filter_upwards [fp,fq] with N h₁ h₂
  rintro m rfl w hw
  obtain ⟨E,hE,he⟩ := h₁ m rfl w hw
  obtain ⟨F,hF,hf⟩ := h₂ m rfl w hw
  refine ⟨E ∪ F,?_,fun x hx hH => h _ _ hw hH (he _ (fun t => hx (Or.inl t)) hH)
    (hf _ (fun t => hx (Or.inr t)) hH)⟩
  rw [add_mul]
  exact (measureReal_union_le _ _).trans (add_le_add
    (hE.trans (mul_le_mul_of_nonneg_left (err_mono (min_le_left _ _) m.positive.le) hA))
    (hF.trans (mul_le_mul_of_nonneg_left (err_mono (min_le_right _ _) m.positive.le) hL)))

def BoundedGap (k : ℕ) (D d : ℝ) : OpProperty := fun H w =>
  ∀ f : ℕ → ℝ, CoeffBound k D f → d ≤ ‖power H w k + low H w f k‖

theorem bounded_gap (B : ℝ) (k : ℕ) (hC : 0 < C) (hD : 0 < D) :
    ∃ d : ℝ, 0 < d ∧ Typical B C (BoundedGap k D d) := by
  obtain ⟨d,A,a,hd,hA,ha,h⟩ := bad_poly_tail B k hC hD
  refine ⟨d,hd,A,a,hA,ha,?_⟩
  filter_upwards [h] with N hN
  intro m hm w hw
  refine ⟨_,hN m hm w w hw hw,?_⟩
  intro x hx hH f hf
  by_contra! hl
  exact hx ⟨hH,w,f,fun _ => 0,by rw [sub_self,norm_zero]; positivity,hf,
    fun _ _ => by simpa using hD.le,by simpa only [testPoly,low_null,add_zero] using hl.le⟩

def ControlAt (k : ℕ) (D : ℝ) : OpProperty := fun H w => Controlled H w k D
def GapAt (k : ℕ) (d : ℝ) : OpProperty := fun H w => PowerGap H w k d

theorem gap_of_control {k : ℕ} (hC : 0 < C) (hD : 0 < D)
    (h : Typical B C (ControlAt k D)) : ∃ d : ℝ, 0 < d ∧ Typical B C (GapAt k d) := by
  obtain ⟨d,hd,hh⟩ := bounded_gap B k hC (show 0 < D*(1+C^k) by positivity)
  refine ⟨min 1 d,by positivity,h.combine hh ?_⟩
  intro n H w hw hH hc hg y hy
  obtain ⟨f,rfl⟩ := hy
  rcases le_total 1 ‖power H w k + low H w f k‖ with h₁|h₁
  · exact (min_le_left _ _).trans h₁
  have hl : ‖low H w f k‖ ≤ 1+C^k := by
    simpa only [add_sub_cancel_left] using
      (norm_sub_le (power H w k+low H w f k) (power H w k)).trans
        (add_le_add h₁ (power_bound hH hC.le hw k))
  exact (min_le_right _ _).trans (hg f (fun i hi =>
    (hc f i hi).trans (mul_le_mul_of_nonneg_left hl hD.le)))

theorem uniform_control (B : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ Typical B C (ControlAt k D) := by
  induction k with
  | zero =>
    refine ⟨1,zero_lt_one,0,1,le_rfl,zero_lt_one,Eventually.of_forall ?_⟩
    intro N m _ w _
    exact ⟨∅,by simp,fun _ _ _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨D,hD,h⟩ := ih
    obtain ⟨d,hd,hg⟩ := gap_of_control hC hD h
    exact ⟨1/d+D*(1+C^k/d),by positivity,h.combine hg
      (fun _ _ hw hH hc hgap => control_step hc hgap hd hD hC hH hw)⟩
end TwoPoint.Uniform
