import TwoPoint.CommonDeletion
import TwoPoint.Conditional

/-! The spectral weights in (5.15). These are the squared diagonal
entries of the normalized resolvent in the minor eigenbasis. -/
noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B H b δ l : ℝ} {n : ℕ}

def widthFactor (b : ℝ) := 1+2/b
def binWidth (b δ H : ℝ) (j : ℕ) := widthFactor b*((j:ℝ)+1)*δ*H

theorem widthFactor_one (hb : 0 < b) : 1 ≤ widthFactor b :=
  le_add_of_nonneg_right (by positivity)

theorem binWidth_lo (hb : 0 < b) (hδ : 0 ≤ δ) (hH : 0 ≤ H) (j : ℕ) :
    δ*H ≤ binWidth b δ H j := by
  unfold binWidth
  rw [mul_assoc _ δ H]
  exact le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (widthFactor_one hb) (by simp))

theorem binWidth_cover {r z : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (hH : 1 ≤ H)
    (hr : r ≤ 1) (j : ℕ) (hz : z/H < (j:ℝ)+1) :
    δ/b*(r+z) ≤ binWidth b δ H j := by
  have hH' : 0 < H := by linarith
  rw [div_lt_iff₀ hH'] at hz
  have hr' : r ≤ ((j:ℝ)+1)*H :=
    hr.trans (one_le_mul_of_one_le_of_one_le (by simp) hH)
  have hu : r+z ≤ 2*(((j:ℝ)+1)*H) := by linarith
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ δ/b)).trans
  unfold binWidth widthFactor
  field_simp
  nlinarith [show 0 ≤ (j:ℝ)*b by positivity]

namespace Sample
variable (s : Sample B) (ω : s.Ω)

structure Width (a H : ℝ) : Prop where
  large : s.poleScale ω a ≤ H
  square : s.hsSq ω a ≤ H^2

theorem Width.one {s : Sample B} {ω : s.Ω} {a H : ℝ} (h : s.Width ω a H) : 1 ≤ H :=
  (s.scale_one ω a).trans h.large

theorem bounded_width (a : ℝ) (ha : s.offSpectrum ω a) :
    s.Width ω a (√s.N*s.poleScale ω a) := by
  have hs := s.scale_one ω a
  refine ⟨le_mul_of_one_le_left (by linarith) (Real.one_le_sqrt.mpr s.one),?_⟩
  rw [mul_pow,sq_sqrt s.positive.le]
  exact s.hs_bound ω a ha

def probWeight (a H : ℝ) (i : Fin s.n) := (s.reciprocal ω a i)^2/H^2
def relativeWidth (a H : ℝ) (x : Col s.n) := ‖s.resolvent ω a (column x)‖/H
def basisTest (i : Fin s.n) (x : Col s.n) := ⟪s.basis ω i,column x⟫

theorem probWeight_sum {a : ℝ} (h : s.Width ω a H) :
    ∑ i, s.probWeight ω a H i ≤ 1 := by
  have hp : 0 < H := zero_lt_one.trans_le h.one
  unfold probWeight
  rw [← sum_div,div_le_iff₀ (by positivity),one_mul]
  exact h.square

theorem relativeWidth_sq (a H : ℝ) (x : Col s.n) :
    s.relativeWidth ω a H x ^ 2 = ∑ i, s.probWeight ω a H i*(s.basisTest ω i x)^2 := by
  unfold relativeWidth probWeight basisTest
  rw [div_pow,resolvent_norm,sum_div]
  exact sum_congr rfl fun i _ => by ring

theorem relativeWidth_cover {x : Col s.n} {a : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (h : s.Width ω (√s.N*l) H) (hx : x ∈ s.quadraticEvent ω l b δ a)
    (j : ℕ) (hj : s.relativeWidth ω (√s.N*l) H x < (j:ℝ)+1) :
    x ∈ test (s.resolvent ω (√s.N*l)) ((√s.N)⁻¹*(a-l)) (binWidth b δ H j) :=
  le_trans hx (binWidth_cover hb hδ h.one (inv_le_one_of_one_le₀ (one_le_sqrt.mpr s.one)) j hj)

theorem basisTest_measurable (i : Fin s.n) : Measurable (s.basisTest ω i) :=
  (continuous_const.inner (𝕜 := ℝ) column_continuous).measurable

theorem basisTest_tilt (i : Fin s.n) (x : Col s.n) :
    tilt (s.basisTest ω i x) = weight (s.basis ω i) x + weight (-s.basis ω i) x := by
  simp only [basisTest,tilt,weight,inner_neg_left]

theorem tilt_basis_integrable (i : Fin s.n) :
    Integrable (fun x => tilt (s.basisTest ω i x)) (s.law.cols s.n) := by
  simp_rw [s.basisTest_tilt]
  exact (s.law.weight_integrable _).add (s.law.weight_integrable _)
end Sample
end TwoPoint
