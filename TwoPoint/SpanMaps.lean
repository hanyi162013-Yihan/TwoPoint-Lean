import TwoPoint.ThreeColumns

/-! Lemma 10.2, first two steps. The two coefficient maps live on L,
so they are independent of the orthonormal basis used to represent them. -/
noncomputable section
open MeasureTheory Submodule
namespace TwoPoint
variable {n : ℕ} {H : Vec n →ₗ[ℝ] Vec n} {w : Vec n} {L : Submodule ℝ (Vec n)}
  {δ K C : ℝ}

def MapControl (H : Vec n →ₗ[ℝ] Vec n) (w : Vec n) (L : Submodule ℝ (Vec n)) (M : ℝ) :=
  ∃ (T : L →L[ℝ] L) (b : L →L[ℝ] ℝ), ‖T‖ + ‖b‖ ≤ M ∧
    ∀ x : L, H x = (T x : Vec n) + b x • w

theorem linear_coefficients (hw : ‖w‖ = 1) (hd : 0 < δ) (hc : 0 < C)
    (hH : ∀ x, ‖H x‖ ≤ C*‖x‖) (hs : ∀ u ∈ L, δ ≤ ‖w-u‖)
    (h : ∀ x ∈ L, ∃ y ∈ L, ∃ z : ℝ, H x = y + z • w) :
    MapControl H w L (C+2*(C/δ)) := by
  have he : ∀ x : L, ∃ (v : L) (a : ℝ), H x = (v : Vec n) + a • w := by
    intro x
    obtain ⟨y,hy,z,hz⟩ := h _ x.property
    exact ⟨⟨y,hy⟩,z,hz⟩
  choose v a ha using he
  have hu : ∀ (x y : L) (z : ℝ), H x = (y : Vec n) + z • w → v x = y ∧ a x = z := by
    intro x y z hz
    have heq : (a x-z) • w = (y : Vec n) - (v x : Vec n) := by
      rw [sub_smul]
      have h' := (ha x).symm.trans hz
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (a x • w),h'])
    have he' : a x = z := by
      by_contra hh
      have hmem := L.smul_mem (a x-z)⁻¹ (L.sub_mem y.property (v x).property)
      rw [← heq,inv_smul_smul₀ (sub_ne_zero.mpr hh)] at hmem
      have h' := hs _ hmem
      rw [sub_self,norm_zero] at h'
      exact hd.not_ge h'
    refine ⟨Subtype.ext ?_,he'⟩
    rw [he',sub_self,zero_smul] at heq
    exact (sub_eq_zero.mp heq.symm).symm
  have hadd : ∀ x y, v (x+y) = v x+v y ∧ a (x+y) = a x+a y := by
    intro x y
    apply hu
    rw [Submodule.coe_add,Submodule.coe_add,map_add,ha,ha,add_smul]
    abel
  have hsmul : ∀ (r : ℝ) x, v (r • x) = r • v x ∧ a (r • x) = r • a x := by
    intro r x
    apply hu
    rw [Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,map_smul,ha,smul_add,
      smul_smul,smul_eq_mul]
  let V : L →ₗ[ℝ] L := ⟨⟨v,fun x y => (hadd x y).1⟩,fun r x => (hsmul r x).1⟩
  let b : L →ₗ[ℝ] ℝ := ⟨⟨a,fun x y => (hadd x y).2⟩,fun r x => (hsmul r x).2⟩
  have hnorm : ∀ x : L, |a x| ≤ C/δ*‖x‖ ∧ ‖v x‖ ≤ (C+C/δ)*‖x‖ := by
    intro x
    have h' := coefficient_bound hd hw (mul_nonneg hc.le (norm_nonneg _))
      hs (v x).property (ha x) (hH x)
    rw [add_mul,div_mul_eq_mul_div]
    exact h'
  refine ⟨V.toContinuousLinearMap,b.toContinuousLinearMap,?_,ha⟩
  have hv : ‖V.toContinuousLinearMap‖ ≤ C+C/δ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => (hnorm x).2)
  have hb : ‖b.toContinuousLinearMap‖ ≤ C/δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [Real.norm_eq_abs]
    exact (hnorm x).1
  linarith

def SpansBounded (H : Vec n →ₗ[ℝ] Vec n) (w : Vec n) (K δ M : ℝ) :=
  ∀ u v, Solution H w u K → Solution H w v K →
    let S := span ℝ ({u,v} : Set (Vec n))
    (∀ x ∈ S, δ ≤ ‖w-x‖) ∧ MapControl H w S M

theorem stable_spans {B C d ρ : ℝ} {s : Sample B} {w : Vec s.n} {ω : s.Ω}
    (hw : ‖w‖ = 1) (hc : 0 < C) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hs : Stable s w C d ρ ω) :
    SpansBounded (s.normalized ω) w K (ρ/(C+K)^2) (C + 2*(C/(ρ/(C+K)^2))) := by
  obtain ⟨hH,_,h⟩ := hs
  rintro u v ⟨_,a,b,ha,hu⟩ ⟨_,c,e,hc',hv⟩
  let H := s.normalized ω
  have hk : ∀ y ∈ span ℝ ({w,H w} : Set (Vec s.n)), ρ ≤ ‖H (H w)-y‖ := by
    intro y hy
    obtain ⟨z,t,rfl⟩ := mem_span_pair.mp hy
    rw [show H (H w) - (z • w + t • H w) = residual H w t z by unfold residual; module]
    exact h t z
  have hsep := fun x hx => krylov_separation hu hv hH ha hc' (by positivity) hk (x := x) hx
  exact ⟨hsep,linear_coefficients hw (by positivity) hc hH hsep
    (fun _ hx => invariant_modulo hu hv hx)⟩

theorem uniform_maps (B K : ℝ) (hK : 0 ≤ K) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ Bound B fun s p z => ∃ w : Vec s.n, ‖w‖ = 1 ∧
      p = s.μ.real {ω | ¬ SpansBounded (s.normalized ω) w K δ M} ∧ z = 0 := by
  obtain ⟨C,d,ρ,hc,_,hr,D,hD,e,he,h⟩ := stable_tail B
  refine ⟨ρ/(C+K)^2,C+2*(C/(ρ/(C+K)^2)),by positivity,by positivity,D,hD,e,he,?_⟩
  rintro s _ _ ⟨w,hw,rfl,rfl⟩
  apply le_trans _ (h s _ _ ⟨w,hw,rfl,rfl⟩)
  exact measureReal_mono (fun _ hn hs => hn (stable_spans hw hc hr hK hs)) (measure_ne_top _ _)
end TwoPoint
