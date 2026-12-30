import TwoPoint.RegularRegion
/-! All window radii at or above the exponential cutoff, with one
choice of rate fixed across smaller admissible exponents. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}
variable {d l K t r M : ℝ}
open scoped ENNReal

def pairRegion (m : Sample B) (W : m.Ω) (N x y l d r u v : ℝ) :=
  {X : Col m.n | gramRange l d (inverseAt m W N x (column X)) (inverseAt m W N y (column X))}
    ∩ window (Q m W N x) (Q m W N y) u v r

theorem phase_mono (hr : 0 < r) (ht : r ≤ t) : phaseBand t ⊆ phaseBand r := by
  have h := one_div_le_one_div_of_le hr ht
  exact Set.Icc_subset_Icc (neg_le_neg h) h

def DecayShells.narrow {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {D E : Set X} (S : DecayShells μ D f C a) (h : E ⊆ D) : DecayShells μ E f C a :=
  { S with initial := fun x hx => S.initial x (h hx)
           decay := fun j hj x hx => S.decay j hj x (h hx) }

def compareCost (l d : ℝ) := (l^8*exp (-(2*d)))⁻¹

def pairCost (l d M : ℝ) := compareCost l d * (512*M)

theorem regular_pair (hc : 0 < c) (h : Fresnel.Ready B b c a δ C)
    (hj : Fresnel.Family m W K 44 b c a) (hN : m.N+1 = N) (hx : |x| ≤ K*N) (hy : |y| ≤ K*N)
    (hn : Ample α N) (ha : 0 < α) (hb : 4*α ≤ b) (hd : 1000000*α ≤ δ)
    (hM : 1 ≤ M) (hm : gramFactor 0*tailCost B C ≤ M) (hs : shellCost 0 C δ ≤ M)
    (h₁ : away m W N x (err α N)) (h₂ : away m W N y (err α N)) (hl : 0 < l)
    (ht : err (4*α) N ≤ t) (u v : ℝ) :
    (m.law.cols m.n).real (pairRegion m W N x y l d t u v) ≤
      pairCost l d M*(kStar m N x y W^20*t^2+err (8*α) N) := by
  obtain ⟨S⟩ := selection_exists m W N x y
  have ht' : IsFiniteMeasure (S.law 0) := S.finite 0
    (S.estimate hc h hj hN hx hy hn ha hb hd h₁ h₂ hm (box_zero 0 (err_pos _ _))
      le_rfl (Or.inl rfl)).1
  obtain ⟨D⟩ := S.shells (err_pos _ _) h.2.1 hM hs
    (f := char2 (S.law 0) (Q m W N x) (Q m W N y))
    fun _ hθ _ hu hz => (S.estimate hc h hj hN hx hy hn ha hb hd h₁ h₂ hm hθ hu hz).2
  have hu : phaseBand t ⊆ phaseBand (price 0*err (4*α) N) := by
    simpa [price] using phase_mono (err_pos _ _) ht
  have hv := rectangle_smoothing (S.law 0) (Q_measurable _ _ _ _) (Q_measurable _ _ _ _)
    ((err_pos _ _).trans_le ht) (D.narrow (Set.prod_mono hu hu)) u v
  apply (weighted_lower (S.major_cont 0).measurable (ν := S.law 0) rfl
    (A := pairRegion m W N x y l d t u v)
    (T := window (Q m W N x) (Q m W N y) u v t) Set.inter_subset_right
    (by positivity : 0 < l^8*exp (-(2*d))) fun _ hx => S.range_lower hl hx.1).trans
  unfold pairCost compareCost
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left (hv.trans ?_) (by positivity)
  have he : (err (4*α) N)^2 = err (8*α) N := by
    unfold err
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  linarith only [mul_pos (zero_lt_one.trans_le hM) (err_pos (8*α) N)]
end TwoPoint.Uniform
