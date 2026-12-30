import TwoPoint.RegularValues
import TwoPoint.FactorialReduction
/-! Average over the common deleted coordinates. Exceptional full
matrices are removed once, not charged to each pair of centers. -/
noncomputable section
open MeasureTheory Real Set Filter
namespace TwoPoint.Uniform
variable {B b K h r x y D : ℝ} (s : Sample B)

def excluded (b K h : ℝ) :=
  {ω | ¬ Delocalized (s.normalized ω) b} ∪ (s.outside K ∪ poleSet s K b h)

theorem deletion_cost (hn : 1024 ≤ s.N) (hb : 0 < b)
    (hh : 0 < h) (hr : 0 < r) (hr' : r ≤ h) (hr₁ : r ≤ 1)
    (hs : r/h*cap b ≤ slack (cap b)) (hd : 2*r < |x-y|) (hD : 1 ≤ D)
    (hc : ∀ (m : Sample B), m.N+1 = s.N → |x| ≤ (K+1)*s.N → |y| ≤ (K+1)*s.N →
      m.dataLaw.real (schurData m s.N (cap b) x y h (price (cap b)*r)) ≤ D*r^2) :
    s.μ.real (s.pair x y r r \ excluded s b K h) ≤ D*(2*r)^2 := by
  let A := s.pair x y r r \ excluded s b K h
  have hDp : 0 < D := by linarith
  by_cases hA : A.Nonempty
  swap
  · change s.μ.real A ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hA,measureReal_empty]
    positivity
  have centers : |x| ≤ (K+1)*s.N ∧ |y| ≤ (K+1)*s.N := by
    obtain ⟨ω,⟨⟨i,hi⟩,⟨j,hj⟩⟩,he⟩ := hA
    have hmax (l) : |s.eig ω l| ≤ K*s.N := le_of_not_gt fun hv => he (Or.inr (Or.inl ⟨l,hv⟩))
    have H (l) (w) (hw : |s.eig ω l-w| ≤ r) : |w| ≤ (K+1)*s.N := by
      have hl := hmax l
      rw [abs_le] at hl hw ⊢
      constructor <;> linarith
    exact ⟨H i x hi,H j y hj⟩
  have hk : ∀ k : Fin s.n, 0 < (keep k).card := by
    have : 2 ≤ s.n := by exact_mod_cast (by linarith : 2 ≤ s.N)
    intro k
    rw [keep_card]
    omega
  let T := fun k => s.deletedData k ⁻¹'
    schurData (s.blockSample (hk k)) s.N (cap b) x y h (price (cap b)*r)
  have hm (k) : MeasurableSet (T k) :=
    (data_measurable _ _ _ _ _ _ _).preimage (s.deletedData_law k (hk k)).measurable
  have hT (k) : s.μ.real (T k) ≤ D*r^2 := by
    have he : (s.blockSample (hk k)).N+1 = s.N := by
      change ((keep k).card:ℝ)+1 = s.N
      rw [keep_card,Nat.cast_sub s.pos,Nat.cast_one,sub_add_cancel]
    exact (preimage_prob (s.deletedData_law k (hk k)) _ (measure_ne_top _ _)).trans
      (hc _ he centers.1 centers.2)
  apply (average_rows s.μ s.pos (E := ∅) T hm (by norm_num : (0:ℝ) < 1/2) hT ?_).trans
  · rw [measureReal_empty]
    linarith [show 0 ≤ D*r^2 by positivity]
  rintro ω ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,he⟩ _
  have hij : i ≠ j := by
    rintro rfl
    rw [abs_le] at hi hj
    exact hd.not_ge (abs_le.mpr (by constructor <;> linarith))
  have hg : Delocalized (s.normalized ω) b := not_not.mp fun hf => he (Or.inl hf)
  obtain ⟨S,hS,hel⟩ := common_eligible s.pos hg ((s.basis ω).norm_eq_one i)
    ((s.basis ω).norm_eq_one j) (s.basis_eigen ω i) (s.basis_eigen ω j)
  exact ⟨S,hS,fun k hk' => row_needed s k (hk k) ω hn hb hh hr.le hr' hs
    (fun h => he (Or.inr (Or.inl h))) (fun h => he (Or.inr (Or.inr h)))
    hij hi hj (hel k hk').1 (hel k hk').2⟩

theorem pole_eventually (B : ℝ) {α : ℝ} (ha : 0 < α) (hb : 0 < b) (K : ℝ) :
    ∃ L d : ℝ, 1 ≤ L ∧ 0 < d ∧ ∀ᶠ N : ℝ in atTop, ∀ s : Sample B, s.N = N →
      s.μ.real (poleSet s K b (err α N)) ≤ L*err d N := by
  obtain ⟨C,c,hC,hc,H⟩ := pole_cost B
  let d := min α (c/2)/2
  have hd : 0 < d := by unfold d; positivity
  have h₁ : d < α := by unfold d; linarith [min_le_left α (c/2)]
  have h₂ : d < c/2 := by unfold d; linarith [min_le_right α (c/2)]
  refine ⟨C*(2/b+1),d,one_le_mul_of_one_le_of_one_le hC
    (le_add_of_nonneg_left (by positivity)),hd,?_⟩
  filter_upwards [absorb 2 h₁,absorb 2 h₂,eventually_ge_atTop (2:ℝ)] with N ha' hc' hn
  rintro s rfl
  norm_num at ha' hc'
  apply (H s K b _ hn hb (err_pos α s.N).le).trans
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ C)
  rw [mul_add,add_mul,one_mul]
  rw [show s.N^2*(2*err α s.N/b) = 2/b*(s.N^2*err α s.N) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left ha' (by positivity)) hc'
end TwoPoint.Uniform
