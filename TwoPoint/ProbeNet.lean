import TwoPoint.SparseTest
import TwoPoint.SparseNet
import TwoPoint.Entropy

/-! Parameter and vector perturbations for the quadratic test in §10. -/
noncomputable section
open MeasureTheory Real Finset Submodule
namespace TwoPoint
variable {n : ℕ} {H : Vec n →ₗ[ℝ] Vec n} {v u w : Vec n} {C D K d ρ η : ℝ}

def probeCost (C D : ℝ) := 3*(C^2+D*C+D) + 2*C + 2

theorem probe_near (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hc : 0 < C) (_hd : 0 < D)
    (hH : ∀ x, ‖H x‖ ≤ C*‖x‖) (_he : 0 < η)
    {a b z e A B Z E : ℝ} (ha : |a| ≤ D) (hb : |b| ≤ D)
    (h : probe H v w a b z e = 0) (hvu : ‖v-u‖ ≤ 3*η)
    (hA : |a-A| ≤ η) (hB : |b-B| ≤ η) (hZ : |z-Z| ≤ η) (hE : |e-E| ≤ η) :
    ‖probe H u w A B Z E‖ ≤ probeCost C D*η := by
  have ht : ∀ x, ‖x‖ = 1 → ‖H x‖ ≤ C := fun x hx => by simpa [hx] using hH x
  have hvu' : ‖u-v‖ ≤ 3*η := by rwa [norm_sub_rev]
  have h₁ := (hH _).trans (mul_le_mul_of_nonneg_left hvu' hc.le)
  have h₂ := (hH _).trans (mul_le_mul_of_nonneg_left h₁ hc.le)
  have hs : ∀ {a d t : ℝ} {x : Vec n}, |a| ≤ d → ‖x‖ ≤ t → ‖a • x‖ ≤ d*t := by
    intro a d t x ha hx
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ha hx (norm_nonneg _) ((abs_nonneg _).trans ha)
  have heq : probe H u w A B Z E =
      H (H (u-v)) - a • H (u-v) - b • (u-v) +
      ((a-A) • H u + (b-B) • u) + ((z-Z) • H w + (e-E) • w) := by
    conv_lhs => rw [← sub_zero (probe _ _ _ _ _ _ _),← h]
    unfold probe residual
    simp only [map_sub]
    module
  have h₃ := (norm_sub_le _ _).trans (add_le_add h₂ (hs ha h₁))
  have h₄ := (norm_sub_le _ _).trans (add_le_add h₃ (hs hb hvu'))
  have h₅ := (norm_add_le _ _).trans (add_le_add (hs hA (ht u hu)) (hs hB hu.le))
  have h₆ := (norm_add_le _ _).trans (add_le_add (hs hZ (ht w hw)) (hs hE hw.le))
  rw [heq]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add h₄ h₅)) h₆).trans
  exact le_of_eq (by unfold probeCost; ring)

def parameterRange (C d ρ K : ℝ) :=
  1+2*K+K^2+inverseCost C d ρ*(C+K)^2

theorem solution_probe {B : ℝ} {s : Sample B} {w v x y : Vec s.n} {ω : s.Ω}
    (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (hc : 0 < C) (hd : 0 < d)
    (hr : 0 < ρ) (hK : 0 ≤ K) (hs : Stable s w C d ρ ω)
    (hx : Solution (s.normalized ω) w x K) (hy : Solution (s.normalized ω) w y K)
    (hxy : v ∈ span ℝ ({x,y} : Set (Vec s.n))) :
    ∃ a b z e : ℝ, |a| ≤ parameterRange C d ρ K ∧ |b| ≤ parameterRange C d ρ K ∧
      |z| ≤ parameterRange C d ρ K ∧ |e| ≤ parameterRange C d ρ K ∧
      probe (s.normalized ω) v w a b z e = 0 := by
  let H := s.normalized ω
  obtain ⟨hH,hl,hq⟩ := hs
  obtain ⟨_,a,b,ha,hx⟩ := hx
  obtain ⟨_,t,f,ht,hy⟩ := hy
  obtain ⟨e,z,hz⟩ := mem_span_pair.mp (quad_span hx hy hxy)
  have hi := inverseCost_pos hc hd hr
  have hb := three_columns hc hd hr hw hH hl hq e z 0
  rw [zero_smul,add_zero,abs_zero,add_zero,hz] at hb
  have hp : ‖quad H a t v‖ ≤ (C+K)^2 := by
    apply (shift_bound hH ha (shift H t v)).trans
    have ht' := shift_bound hH ht v
    rw [hv,mul_one] at ht'
    rw [sq]
    exact mul_le_mul_of_nonneg_left ht' (by positivity)
  have hu := hb.trans (mul_le_mul_of_nonneg_left hp hi.le)
  have hat := (abs_add_le a t).trans (add_le_add ha ht)
  have hat' : |a*t| ≤ K^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul ha ht (abs_nonneg _) hK
  refine ⟨a+t,-(a*t),z,e,?_,?_,?_,?_,?_⟩
  · unfold parameterRange
    linarith [sq_nonneg K,abs_nonneg z,abs_nonneg e]
  · rw [abs_neg]
    unfold parameterRange
    linarith [abs_nonneg z,abs_nonneg e]
  · unfold parameterRange
    linarith [sq_nonneg K,abs_nonneg e]
  · unfold parameterRange
    linarith [sq_nonneg K,abs_nonneg z]
  · rw [quad_eval] at hz
    unfold probe residual
    rw [neg_smul,sub_neg_eq_add,← hz]
    abel

end TwoPoint
