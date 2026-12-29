import TwoPoint.VariableNet
import TwoPoint.Cut

/-! Nets for all the unit vectors on a fixed support. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {n : ℕ} (S : Finset (Fin n))

def Sparse := {u : Vec n // ‖u‖ = 1 ∧ cut Sᶜ u = 0}

theorem restrict_near {v : Vec n} (hv : ‖v‖ = 1) {η : ℝ} (he : η ≤ 1/2)
    (h : ‖cut Sᶜ v‖ ≤ η) :
    ∃ x : Sparse S, ‖v-x.val‖ ≤ 2*η := by
  let u : Vec n := WithLp.toLp 2 (fun i => if i ∈ S then v i else 0)
  have hu : cut Sᶜ u = 0 := by
    ext i
    change (if idx Sᶜ i ∈ S then v (idx Sᶜ i) else 0) = 0
    exact ite_eq_right (mem_compl.mp (idx_mem Sᶜ i))
  have h0 : cut S (v-u) = 0 := by
    ext i
    change v (idx S i) - (if idx S i ∈ S then v (idx S i) else 0) = 0
    rw [ite_eq_left (idx_mem S i),sub_self]
  have hvu : ‖v-u‖ ≤ η := by
    have h' := cut_compl S (v-u)
    rw [h0,norm_zero,map_sub,hu,sub_zero] at h'
    nlinarith [norm_nonneg (cut Sᶜ v)]
  have hh := (abs_norm_sub_norm_le v u).trans hvu
  rw [hv] at hh
  have hp : 0 < ‖u‖ := by linarith [(abs_le.mp hh).2]
  let x := ‖u‖⁻¹ • u
  have hx : ‖x‖ = 1 := by
    rw [show x = ‖u‖⁻¹ • u from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ hp.ne']
  have hu' : ‖u-x‖ ≤ η := by
    have ht : u-x = (‖u‖-1) • x := by
      unfold x
      rw [smul_smul,sub_mul,mul_inv_cancel₀ hp.ne',one_mul]
      module
    rw [ht,norm_smul,hx,mul_one,Real.norm_eq_abs,abs_sub_comm]
    exact hh
  refine ⟨⟨x,hx,by unfold x; rw [map_smul,hu,smul_zero]⟩,?_⟩
  change ‖v-x‖ ≤ 2*η
  exact (norm_sub_le_norm_sub_add_norm_sub v u x).trans (by linarith)

theorem sparse_net {η : ℝ} (he : 0 < η) (he' : η ≤ 1/2) :
    ∃ N : Finset (Sparse S), (N.card:ℝ) ≤ (1+2/η)^S.card ∧ ∀ v : Vec n,
      ‖v‖ = 1 → ‖cut Sᶜ v‖ ≤ η → ∃ y ∈ N, ‖v-y.val‖ ≤ 3*η := by
  let f := fun x : Sparse S => cut S x.val
  have hf : ∀ x, ‖f x‖ ≤ 1 := fun x => (cut_le S x.val).trans x.property.1.le
  obtain ⟨N,hN,hh⟩ := subset_net f he hf
  refine ⟨N,hN,?_⟩
  intro v hv h
  obtain ⟨x,hx⟩ := restrict_near S hv he' h
  obtain ⟨y,hy,hxy⟩ := hh x
  have hu : ‖x.val-y.val‖ ≤ η := by
    have ht := cut_compl S (x.val-y.val)
    rw [map_sub,map_sub,x.property.2,y.property.2,sub_zero,norm_zero] at ht
    unfold f at hxy
    nlinarith [norm_nonneg (cut S x.val-cut S y.val)]
  exact ⟨y,hy,(norm_sub_le_norm_sub_add_norm_sub v x.val y.val).trans (by linarith)⟩

end TwoPoint
