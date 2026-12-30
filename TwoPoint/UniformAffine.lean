import TwoPoint.AffineArea
import TwoPoint.Overlap
import TwoPoint.GapMinimum

/-! Affine relations without restrictions on location, sign, offset or
separation. The rate is chosen before the bound on the slope. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint.Uniform
variable {B : ℝ} (s : Sample B)

def affineEvent (b D ε : ℝ) : Set s.Ω :=
  {ω | ∃ i j, i ≠ j ∧ |s.eig ω i+b*s.eig ω j-D| ≤ ε/s.N}

theorem affine_subset (b D ε K : ℝ) :
    affineEvent s b D ε ⊆ occurs (orderedPair s) (strip b D (K*s.N) (ε/s.N)) ∪
      s.outside K := by
  rintro ω ⟨i,j,hij,h⟩
  rcases le_or_gt |s.eig ω j| (K*s.N) with hj|hj
  · exact Or.inl ⟨⟨(i,j),hij⟩,hj,h⟩
  exact Or.inr ⟨j,hj⟩

theorem affine_original (b D ε : ℝ) :
    {ω | ∃ i j, i ≠ j ∧ |Paper.eigen s ω i+b*Paper.eigen s ω j-D| ≤ ε*s.N^(-3/2:ℝ)} =
      affineEvent s b (√s.N*D) ε := by
  have hs := sqrt_pos.mpr s.positive
  have he (x y : ℝ) : |x+b*y-D| ≤ ε*s.N^(-3/2:ℝ) ↔
      |√s.N*x+b*(√s.N*y)-√s.N*D| ≤ ε/s.N := by
    rw [← mul_le_mul_iff_right₀ hs,Paper.scale_radius,
      show √s.N*|x+b*y-D| = |√s.N*(x+b*y-D)| by rw [abs_mul,abs_of_pos hs]]
    rw [show √s.N*(x+b*y-D) = √s.N*x+b*(√s.N*y)-√s.N*D by ring]
  simp only [affineEvent,he,Sample.eig,Paper.eigen]

theorem gap_strip (ε : ℝ) :
    s.gap univ ε ⊆ affineEvent s (-1) 0 ε ∪ affineEvent s 1 0 ε := by
  rintro ω ⟨i,j,hij,_,_,hg⟩
  rcases signs (abs_nonneg _) (abs_nonneg _) hg with h|⟨_,h⟩
  · exact Or.inl ⟨i,j,hij,by simpa [sub_eq_add_neg] using h⟩
  exact Or.inr ⟨i,j,hij,by simpa using h⟩

theorem linear_err {a : ℝ} (ha : 0 < a) (n : ℝ) :
    n*err a n ≤ (2/a)*err (a/2) n := by
  have h : n ≤ (2/a)*exp (a/2*n) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith [Real.add_one_le_exp (a/2*n)]
  apply (mul_le_mul_of_nonneg_right h (err_pos a n).le).trans
  unfold err
  rw [mul_assoc,← Real.exp_add]
  exact le_of_eq (by congr 2; ring)

def AffineEstimate (B : ℝ) := ∃ q : ℝ, 0 < q ∧ ∀ A : ℝ, 0 ≤ A →
  ∃ L : ℝ, 1 ≤ L ∧ ∀ (s : Sample B) (b D ε : ℝ), |b| ≤ A → 0 ≤ ε →
    s.μ.real (affineEvent s b D ε) ≤ L*(ε+err q s.N)

theorem affine_of_factorial (H : Nonempty (FactorialBound B)) : AffineEstimate B := by
  obtain ⟨F⟩ := H
  let K := 2*threshold B
  have hK : 0 < K := by unfold K threshold; positivity
  obtain ⟨D,hD,d,hd,hN⟩ := norm_bound B
  let q := min d (min F.c (F.a/2))
  have hc := F.rate
  have ha := F.radius
  have hq : 0 < q := by unfold q; positivity
  refine ⟨q,hq,?_⟩
  intro A hA
  let W := 8*(K+2)*(1+A)
  have hw : 0 < W := by unfold W; positivity
  have hf : 0 < F.C := by linarith [F.one]
  have hD' : 0 < D := by linarith
  refine ⟨F.C*(W*(1+2/F.a)+1)+D,by
    linarith [show 0 < F.C*(W*(1+2/F.a)+1) by positivity],?_⟩
  intro s b z ε hb hε
  have hn := s.positive
  have he := err_pos q s.N
  have hr := err_pos F.a s.N
  have h₁ := strip_area z hK.le s.one hb hε hr (err_le_one ha.le hn.le)
  have h₂ := F.second s _ (measurable_strip _ _ _ _) (W*(ε+s.N*err F.a s.N)) (by positivity) h₁
  have h₃ : s.μ.real (s.outside K) ≤ D*err q s.N := by
    have ht := hN s _ _ ⟨rfl,rfl⟩
    rw [zero_add] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (err_mono (min_le_left _ _) hn.le) hD'.le)
  have h₄ := (linear_err ha s.N).trans (mul_le_mul_of_nonneg_left
    (err_mono (show q ≤ F.a/2 by unfold q; simp) hn.le) (by positivity))
  have h₅ := err_mono (show q ≤ F.c by unfold q; simp) hn.le
  apply (measureReal_mono (affine_subset s b z ε K) (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add ((occurs_le_mass _ _ _).trans h₂) h₃).trans
  rw [add_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hε) hD'.le)
  rw [mul_assoc F.C]
  apply mul_le_mul_of_nonneg_left _ hf.le
  rw [add_mul,one_mul,mul_assoc W]
  apply add_le_add (mul_le_mul_of_nonneg_left _ hw.le) (h₅.trans (le_add_of_nonneg_left hε))
  linarith [show 0 ≤ 2/F.a*ε by positivity]

theorem gap_of_affine (H : AffineEstimate B) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (ε : ℝ), 0 ≤ ε →
      s.μ.real {ω | Paper.gapMin s ω univ ≤ ↑(ε*s.N^(-3/2:ℝ))} ≤
        C*ε+C*exp (-c*s.N) := by
  obtain ⟨c,hc,h⟩ := H
  obtain ⟨L,hL,g⟩ := h 1 zero_le_one
  refine ⟨L+L,c,by linarith,hc,?_⟩
  intro s ε hε
  rw [← Paper.gapEvent_eq_min,Paper.gapEvent_eq s univ univ inferInstance
    (fun _ => iff_of_true trivial trivial)]
  apply (measureReal_mono (gap_strip s ε) (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  rw [← mul_add,add_mul]
  exact add_le_add (g s _ _ _ (by norm_num) hε) (g s _ _ _ (by norm_num) hε)
end TwoPoint.Uniform
