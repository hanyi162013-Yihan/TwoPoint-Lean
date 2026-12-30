import TwoPoint.SchurTest
/-! From two distinct eigenvalue labels to simultaneous regular values
on the same column. The argument imposes no separation between the roots. -/
noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {B b K N R x y h r a : ℝ}

theorem data_witness (m : Sample B) (W : m.Ω) (X : Col m.n)
    (hn : 1024 ≤ N) (hR : 1 ≤ R) (hh : 0 < h) (hr : 0 ≤ r) (hs : r/h*R ≤ slack R)
    (hx : away m W N x h) (hy : away m W N y h)
    {u v : Vec m.n} {η ξ : ℝ}
    (hu : 1/8 ≤ ‖u‖ ∧ ‖u‖ ≤ R) (hv : 1/8 ≤ ‖v‖ ∧ ‖v‖ ≤ R)
    (ho : ⟪u,v⟫ = -1/N)
    (h₁ : |η-x| ≤ r) (h₂ : |ξ-y| ≤ r)
    (he : response N (m.op W).toLinearMap η u = column X ∧
      ⟪column X,u⟫ = (η-√N*a)/N)
    (hf : response N (m.op W).toLinearMap ξ v = column X ∧
      ⟪column X,v⟫ = (ξ-√N*a)/N) :
    (W,a,X) ∈ schurData m N R x y h (price R*r) := by
  obtain ⟨u',he',hu'⟩ := move_response m W hh hx h₁ he.1
  obtain ⟨v',hf',hv'⟩ := move_response m W hh hy h₂ hf.1
  have hg := moved_gram hR hn hu.1 hu.2 hv.1 hv.2 ho
    (move_small hr hh hu.2 hs hu') (move_small hr hh hv.2 hs hv')
  have H {t z : Vec m.n} (ht : ‖t‖ ≤ R) (hz : ‖z‖ ≤ 2*R) :
      r*(1+‖t‖*‖z‖) ≤ price R*r := by
    rw [mul_comm (price R)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((mul_le_mul ht hz (norm_nonneg z) (by linarith)).trans_eq (by ring))) hr
  exact ⟨hx,hy,u',v',he',hf',hg,
    (phase_error (m.op_symmetric W) (by linarith : 1 ≤ N) he.1 he' he.2 h₁).trans
      (H hu.2 hg.2.1),
    (phase_error (m.op_symmetric W) (by linarith : 1 ≤ N) hf.1 hf' hf.2 h₂).trans
      (H hv.2 hg.2.2.2.1)⟩

def cap (b : ℝ) := max 1 b⁻¹

theorem row_needed (s : Sample B) (k : Fin s.n) (hk : 0 < (keep k).card)
    (ω : s.Ω) (hn : 1024 ≤ s.N) (hb : 0 < b)
    (hh : 0 < h) (hr : 0 ≤ r) (hr' : r ≤ h) (hs : r/h*cap b ≤ slack (cap b))
    (hK : ω ∉ s.outside K) (hp : ω ∉ poleSet s K b h)
    {i j : Fin s.n} (hij : i ≠ j)
    (hx : |s.eig ω i-x| ≤ r) (hy : |s.eig ω j-y| ≤ r)
    (hi : eligible s.N b (s.basis ω i k)) (hj : eligible s.N b (s.basis ω j k)) :
    s.deletedData k ω ∈ schurData (s.blockSample hk) s.N (cap b) x y h (price (cap b)*r) := by
  have hv (l) : |s.ev ω l| ≤ K*√s.N := by
    have h : |√s.N*s.ev ω l| ≤ K*s.N := le_of_not_gt fun h => hK ⟨l,h⟩
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at h
    apply (mul_le_mul_iff_right₀ (sqrt_pos.mpr s.positive)).mp
    rw [mul_left_comm,Real.mul_self_sqrt s.positive.le]
    exact h
  have hw : ω ∉ s.rowEvent k hk (K*√s.N) (√s.N/b) (2*h/√s.N) :=
    fun he => hp ⟨k,hk,he⟩
  have hu (l) (hl : eligible s.N b (s.basis ω l k)) :
      1/8 ≤ ‖scaledCut k (s.basis ω l)‖ ∧ ‖scaledCut k (s.basis ω l)‖ ≤ cap b := by
    obtain ⟨g,g'⟩ := root_norm k _ ((s.basis ω).norm_eq_one l) hn hb hl
    exact ⟨g,g'.trans (le_max_right _ _)⟩
  have h₁ := eligible_ne s.positive hb hi
  have h₂ := eligible_ne s.positive hb hj
  exact data_witness (s.blockSample hk) (s.deletion k ω).1 (s.deletion k ω).2 hn
    (le_max_left _ _) hh hr hs
    (pole_free s k hk ω i hb hi (hv i) hx hr' hw)
    (pole_free s k hk ω j hb hj (hv j) hy hr' hw)
    (hu i hi) (hu j hj)
    (gram_off k _ _ h₁ h₂ ((s.basis ω).orthonormal.inner_eq_zero hij)) hx hy
    (deleted_root s k hk ω i h₁) (deleted_root s k hk ω j h₂)
end TwoPoint.Uniform
