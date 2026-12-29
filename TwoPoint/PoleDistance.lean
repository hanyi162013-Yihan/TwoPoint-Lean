import TwoPoint.Resolvent
import TwoPoint.WeightedTests

/-! Spectral distance, the norm identity in (2.2), and the bounded-window
Hilbert–Schmidt estimate. The clipped distance is the reciprocal of S. -/
noncomputable section
open Real MeasureTheory Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Sample
variable {B K : ℝ} (s : Sample B) (ω : s.Ω) (a : ℝ)

theorem exists_nearest : ∃ i, ∀ j, |s.eig ω i-a| ≤ |s.eig ω j-a| := by
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset (Fin s.n)) (fun j => |s.eig ω j-a|)
    ⟨⟨0,s.pos⟩,mem_univ _⟩
  exact ⟨i,fun j => hi j (mem_univ _)⟩

def nearest := (s.exists_nearest ω a).choose
def poleDistance := |s.eig ω (s.nearest ω a)-a|
def poleScale := max 1 (s.poleDistance ω a)⁻¹

theorem distance_le (i : Fin s.n) : s.poleDistance ω a ≤ |s.eig ω i-a| :=
  (s.exists_nearest ω a).choose_spec i

theorem distance_hit (t : ℝ) : s.poleDistance ω a ≤ t ↔ ω ∈ s.hit a t := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨i,hi⟩
    exact (s.distance_le ω a i).trans hi

theorem distance_pos : 0 < s.poleDistance ω a ↔ s.offSpectrum ω a := by
  constructor
  · intro h i
    exact sub_ne_zero.mp (abs_pos.mp (h.trans_le (s.distance_le ω a i)))
  · intro h
    exact abs_pos.mpr (sub_ne_zero.mpr (h _))

theorem reciprocal_le (ha : s.offSpectrum ω a) (i : Fin s.n) :
    |s.reciprocal ω a i| ≤ (s.poleDistance ω a)⁻¹ := by
  rw [reciprocal,abs_inv]
  exact (inv_le_inv₀ (abs_pos.mpr (sub_ne_zero.mpr (ha i)))
    ((s.distance_pos ω a).mpr ha)).mpr (s.distance_le ω a i)

theorem resolvent_bound (ha : s.offSpectrum ω a) (x : Vec s.n) :
    ‖s.resolvent ω a x‖ ≤ (s.poleDistance ω a)⁻¹*‖x‖ := by
  have hd := (s.distance_pos ω a).mpr ha
  apply le_of_sq_le_sq _ (by positivity)
  rw [s.resolvent_norm,mul_pow,← (s.basis ω).sum_sq_inner_right x,mul_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (s.reciprocal_le ω a ha i) 2

theorem resolvent_basis (i : Fin s.n) :
    s.resolvent ω a (s.basis ω i) = s.reciprocal ω a i • s.basis ω i := by
  apply basis_ext (s.basis ω)
  intro j
  rw [resolvent,multiplier_inner,real_inner_smul_right]
  by_cases he : j = i
  · rw [he]
  rw [(s.basis ω).orthonormal.inner_eq_zero he,mul_zero,mul_zero]

theorem resolvent_opNorm (ha : s.offSpectrum ω a) :
    ‖(s.resolvent ω a).toContinuousLinearMap‖ = (s.poleDistance ω a)⁻¹ := by
  have hd := (s.distance_pos ω a).mpr ha
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (s.resolvent_bound ω a ha)
  let i := s.nearest ω a
  have ht := (s.resolvent ω a).toContinuousLinearMap.le_opNorm (s.basis ω i)
  change ‖s.resolvent ω a (s.basis ω i)‖ ≤ _ at ht
  rw [s.resolvent_basis ω a,norm_smul,Real.norm_eq_abs,(s.basis ω).norm_eq_one,mul_one,mul_one,
    reciprocal,abs_inv] at ht
  exact ht

theorem scale_one : 1 ≤ s.poleScale ω a := le_max_left _ _

theorem scale_inv (ha : s.offSpectrum ω a) :
    (s.poleScale ω a)⁻¹ = min 1 (s.poleDistance ω a) := by
  have hd := (s.distance_pos ω a).mpr ha
  unfold poleScale
  rcases le_total 1 (s.poleDistance ω a) with h|h
  · rw [max_eq_left (inv_le_one_of_one_le₀ h),inv_one,min_eq_left h]
  · rw [max_eq_right (one_le_inv₀ hd |>.mpr h),inv_inv,min_eq_right h]

theorem hs_bound (ha : s.offSpectrum ω a) :
    s.hsSq ω a ≤ s.N*(s.poleScale ω a)^2 := by
  have h : ∀ i, (s.reciprocal ω a i)^2 ≤ (s.poleScale ω a)^2 := by
    intro i
    simpa only [sq_abs,poleScale] using pow_le_pow_left₀ (abs_nonneg _)
      ((s.reciprocal_le ω a ha i).trans (le_max_right 1 _)) 2
  simpa only [hsSq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h i)

theorem resolvent_response (ha : s.offSpectrum ω a) (hk : |a| ≤ K*s.N) :
    ResponseOp (s.normalized ω) K (s.poleScale ω a) (s.resolvent ω a) := by
  refine ⟨zero_lt_one.trans_le (s.scale_one ω a),s.resolvent_symmetric ω a,
    fun x => (s.resolvent_bound ω a ha x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),?_⟩
  intro z hz
  have hn := s.positive
  have he := s.resolvent_normalized ω a ha z
  refine ⟨?_,a/s.N,s.N⁻¹,?_,he⟩
  · intro h
    rw [h,map_zero,smul_zero,zero_add] at he
    exact (smul_ne_zero (inv_ne_zero hn.ne') hz) he.symm
  · rwa [abs_div,abs_of_pos hn,div_le_iff₀ hn]
end TwoPoint.Sample
