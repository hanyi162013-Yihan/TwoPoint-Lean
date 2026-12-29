import TwoPoint.Arithmetic

/-! The sphere net in §9.2. A direct volume comparison gives the
bound 9^n for a 1/4-net, with all centers on the unit sphere. -/
noncomputable section
open MeasureTheory Finset Metric
namespace TwoPoint
variable {n : ℕ}

def SeparatedNet (N : Finset (Vec n)) : Prop :=
  (∀ x ∈ N, ‖x‖ = 1) ∧ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → 1/4 < dist x y

theorem sphere_packing (N : Finset (Vec n)) (h : SeparatedNet N) : N.card ≤ 9^n := by
  let μ := (volume : Measure (Vec n))
  let U := fun x : Vec n => ball x (1/8)
  have hdis : (N : Set (Vec n)).PairwiseDisjoint U := by
    intro x hx y hy hxy
    rw [Function.onFun,Set.disjoint_left]
    intro z h₁ h₂
    have h₃ := h.2 x hx y hy hxy
    have hz := mem_ball.mp h₁
    rw [dist_comm] at hz
    linarith [mem_ball.mp h₂,dist_triangle x z y]
  have hsub : (⋃ x ∈ N, U x) ⊆ ball (0:Vec n) (9/8) := by
    intro z hz
    obtain ⟨x,hx,hm⟩ := Set.mem_iUnion₂.mp hz
    apply mem_ball.mpr
    have ht := dist_triangle z x 0
    rw [dist_zero_right x,h.1 x hx] at ht
    linarith [mem_ball.mp hm]
  have hm := measureReal_mono hsub (measure_ball_lt_top (μ := μ)).ne
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at hm
  let V := μ.real (ball (0:Vec n) 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (isOpen_ball.measure_pos μ ⟨0,mem_ball_self zero_lt_one⟩).ne' measure_ball_lt_top.ne
  have hv : ∀ x (r : ℝ), 0 < r → μ.real (ball x r) = r^n*V := by
    intro x r hr
    rw [Measure.real_def,Measure.addHaar_ball_of_pos μ x hr,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace,Fintype.card_fin]
    rfl
  unfold U at hm
  simp_rw [hv _ _ (by norm_num : (0:ℝ) < 1/8), hv _ _ (by norm_num : (0:ℝ) < 9/8),
    sum_const, nsmul_eq_mul] at hm
  rw [show (9/8:ℝ) = 9*(1/8) by norm_num,mul_pow,mul_assoc] at hm
  have hcard := le_of_mul_le_mul_right hm (by positivity : 0 < (1/8:ℝ)^n*V)
  exact_mod_cast hcard

theorem sphere_net (n : ℕ) :
    ∃ N : Finset (Vec n), N.card ≤ 9^n ∧ (∀ x ∈ N, ‖x‖ = 1) ∧
      ∀ x, ‖x‖ = 1 → ∃ y ∈ N, ‖x-y‖ ≤ 1/4 := by
  classical
  by_contra! hb
  have h : ∀ k : ℕ, ∃ N : Finset (Vec n), N.card = k ∧ SeparatedNet N := by
    intro k
    induction k with
    | zero => exact ⟨∅,by simp,by simp [SeparatedNet]⟩
    | succ k ih =>
      obtain ⟨N,hN,hn⟩ := ih
      obtain ⟨x,hx,hfar⟩ := hb N (sphere_packing N hn) hn.1
      have hnot : x ∉ N := by
        intro hm
        have := hfar x hm
        norm_num at this
      refine ⟨insert x N,by rw [card_insert_of_notMem hnot,hN],?_,?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl|h'
        · exact hx
        · exact hn.1 _ h'
      · intro y hy z hz hyz
        rcases mem_insert.mp hy with rfl|hyi <;> rcases mem_insert.mp hz with rfl|hzi
        · contradiction
        · rw [dist_eq_norm]; exact hfar _ hzi
        · rw [dist_comm,dist_eq_norm]; exact hfar _ hyi
        · exact hn.2 _ hyi _ hzi hyz
  obtain ⟨N,hN,hp⟩ := h (9^n+1)
  have := sphere_packing N hp
  omega

end TwoPoint
