import TwoPoint.Model

/-! §§9–10. Deterministic change of basis in a solution span.
The estimates are independent of the angle, and do not require
the two solutions to be distinct. -/
noncomputable section
namespace TwoPoint
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : E →ₗ[ℝ] E} {s t a b C K κ : ℝ} {w u v x : E}

def shift (H : E →ₗ[ℝ] E) (s : ℝ) : E →ₗ[ℝ] E := H - s • LinearMap.id
def quad (H : E →ₗ[ℝ] E) (s t : ℝ) := (shift H s).comp (shift H t)

theorem quad_eval (H : E →ₗ[ℝ] E) (s t : ℝ) (x : E) :
    quad H s t x = H (H x) - (s+t) • H x + (s*t) • x := by
  simp [quad,shift]
  module

theorem quad_span (hu : H u = s • u + a • w) (hv : H v = t • v + b • w)
    (hx : x ∈ span ℝ ({u,v} : Set E)) :
    quad H s t x ∈ span ℝ ({w,H w} : Set E) := by
  obtain ⟨c,d,rfl⟩ := mem_span_pair.mp hx
  refine mem_span_pair.mpr ⟨-(c*a*t+d*b*s),c*a+d*b,?_⟩
  rw [quad_eval]
  simp only [map_add,map_smul,hu,hv]
  module

theorem shift_bound (hH : ∀ y, ‖H y‖ ≤ C*‖y‖) (hs : |s| ≤ K) (y : E) :
    ‖shift H s y‖ ≤ (C+K)*‖y‖ := by
  change ‖H y - s • y‖ ≤ _
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, add_mul]
  exact add_le_add (hH _) (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

theorem krylov_separation (hu : H u = s • u + a • w) (hv : H v = t • v + b • w)
    (hH : ∀ y, ‖H y‖ ≤ C*‖y‖) (hs : |s| ≤ K) (ht : |t| ≤ K)
    (hc : 0 < C+K)
    (hk : ∀ y ∈ span ℝ ({w,H w} : Set E), κ ≤ ‖H (H w)-y‖)
    (hx : x ∈ span ℝ ({u,v} : Set E)) :
    κ/(C+K)^2 ≤ ‖w-x‖ := by
  let y := quad H s t x + ((s+t) • H w - (s*t) • w)
  have hy : y ∈ span ℝ ({w,H w} : Set E) := by
    apply add_mem (quad_span hu hv hx)
    exact mem_span_pair.mpr ⟨-(s*t),s+t,by module⟩
  have he : H (H w)-y = quad H s t (w-x) := by
    unfold y
    rw [map_sub,quad_eval H s t w]
    module
  rw [div_le_iff₀ (by positivity), mul_comm, sq,mul_assoc]
  have h := hk y hy
  rw [he] at h
  exact h.trans ((shift_bound hH hs _).trans
    (mul_le_mul_of_nonneg_left (shift_bound hH ht _) hc.le))

theorem invariant_modulo (hu : H u = s • u + a • w) (hv : H v = t • v + b • w)
    (hx : x ∈ span ℝ ({u,v} : Set E)) :
    ∃ y ∈ span ℝ ({u,v} : Set E), ∃ z : ℝ, H x = y + z • w := by
  obtain ⟨c,d,rfl⟩ := mem_span_pair.mp hx
  refine ⟨(c*s) • u + (d*t) • v,mem_span_pair.mpr ⟨_,_,rfl⟩,c*a+d*b,?_⟩
  simp only [map_add,map_smul,hu,hv]
  module

/-- Pointwise version of (10.3). It applies simultaneously to every
unit input, hence bounds the operator norm of the coefficient maps. -/
theorem coefficient_bound {L : Submodule ℝ E} {δ z : ℝ} {y : E}
    (hδ : 0 < δ) (hw : ‖w‖ = 1) (hC : 0 ≤ C)
    (hsep : ∀ v ∈ L, δ ≤ ‖w-v‖)
    (hy : y ∈ L) (he : H x = y + z • w) (hh : ‖H x‖ ≤ C) :
    |z| ≤ C/δ ∧ ‖y‖ ≤ C+C/δ := by
  have hb : |z| ≤ C/δ := by
    by_cases hz : z = 0
    · simpa [hz] using div_nonneg hC hδ.le
    have h := hsep _ (L.smul_mem (-z⁻¹) hy)
    have he' : z • (w - (-z⁻¹) • y) = H x := by
      rw [he,smul_sub,smul_smul,mul_neg,mul_inv_cancel₀ hz,neg_smul,one_smul]
      module
    rw [le_div_iff₀ hδ]
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg z)).trans ?_
    rw [← Real.norm_eq_abs,← norm_smul,he']
    exact hh
  refine ⟨hb,?_⟩
  rw [show y = H x - z • w by rw [he]; abel]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,hw,mul_one,Real.norm_eq_abs]
  exact add_le_add hh hb

end TwoPoint
