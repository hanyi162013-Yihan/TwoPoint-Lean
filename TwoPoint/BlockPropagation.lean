import TwoPoint.BlockRefresh
/-! The action of a rectangular difference on the newest block is a
translated iid rectangle conditional on the old sample. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.Uniform
variable {B : ℝ} (m : Sample B) (I J : Finset (Fin m.n))
open scoped Classical

def propagate (x y : m.Ω) (u : Vec J.card) :=
  scaledBlock m.N (rectangle m I J y) u - scaledBlock m.N (rectangle m I J x) u

theorem propagate_eq (h : Disjoint I J) (x y : m.Ω) (v : Vec m.n) :
    cut I (increment m I J x y v) = propagate m I J x y (cut J v) := by
  ext i
  rw [cut_apply,increment_apply]
  let j := idx I i
  have hj : j ∈ I := idx_mem I _
  have hn : j ∉ J := disjoint_left.mp h hj
  change (√m.N)⁻¹*(∑ k, (if cross I J (j,k) then m.matrix y j k-m.matrix x j k else 0)*v k) =
    (√m.N)⁻¹*(∑ k, m.matrix y j (idx J k)*v (idx J k)) -
    (√m.N)⁻¹*(∑ k, m.matrix x j (idx J k)*v (idx J k))
  rw [← mul_sub,← sum_sub_distrib,idx_sum J (fun k => m.matrix y j k*v k-m.matrix x j k*v k)]
  congr 1
  simp only [cross,hj,hn,and_false,or_false,true_and,ite_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter,sub_mul]

theorem propagate_tail (h : Disjoint I J) (x : m.Ω) {u : Vec J.card} (hu : u ≠ 0) :
    m.μ.real {y | ‖propagate m I J x y u‖ ≤ blockRate B*√((I.card:ℝ)/m.N)*‖u‖} ≤
      err (blockRate B) I.card := by
  exact (preimage_prob (rectangle_law m I J h) _ (measure_ne_top _ _)).trans
    (lemma94_rectangular m.law m.positive hu (scaledBlock m.N (rectangle m I J x) u))

theorem propagate_continuous {u : m.Ω → Vec J.card} (hu : Continuous u) :
    Continuous (fun p : m.Ω × m.Ω => propagate m I J p.1 p.2 (u p.1)) :=
  (continuous_scaled ((continuous_rect m I J).comp continuous_snd) (hu.comp continuous_fst)).sub
    (continuous_scaled ((continuous_rect m I J).comp continuous_fst) (hu.comp continuous_fst))

def Agree (U : Finset (Fin m.n)) (x y : m.Ω) :=
  ∀ i ∈ U, ∀ j ∈ U, x (i,j) = y (i,j)

theorem agree_refresh {U : Finset (Fin m.n)} (h : Disjoint U I) (x y : m.Ω) :
    Agree m U x (refresh m I J (x,y)) := by
  intro i hi j hj
  simp [refresh,cross,disjoint_left.mp h hi,disjoint_left.mp h hj]

theorem increment_agree {x y : m.Ω} {U : Finset (Fin m.n)} (z : m.Ω)
    (hj : J ⊆ U) (h : Agree m (I ∪ U) x y) :
    increment m I J x z = increment m I J y z := by
  ext v i
  rw [increment_apply,increment_apply]
  congr 1
  apply sum_congr rfl
  intro j _
  split
  next hc =>
    have ha : i ∈ I ∪ U ∧ j ∈ I ∪ U := by
      rcases hc with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨mem_union_left _ a,mem_union_right _ (hj b)⟩
      exact ⟨mem_union_right _ (hj b),mem_union_left _ a⟩
    have he : m.matrix x i j = m.matrix y i j := by
      change x (min i j,max i j) = y (min i j,max i j)
      rcases le_total i j with hl|hl
      · rw [min_eq_left hl,max_eq_right hl]; exact h _ ha.1 _ ha.2
      rw [min_eq_right hl,max_eq_left hl]; exact h _ ha.2 _ ha.1
    rw [he]
  rfl
end TwoPoint.Uniform
