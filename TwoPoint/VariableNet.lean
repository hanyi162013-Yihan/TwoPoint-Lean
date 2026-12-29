import TwoPoint.LightBlock

/-! A net of an arbitrary subset of a unit ball, with representatives
in the original indexing set. Used to cover sparse unit vectors. -/
noncomputable section
open MeasureTheory Finset Metric
namespace TwoPoint
variable {n : ℕ} {σ : Type*} {η : ℝ}

def Packed (f : σ → Vec n) (η : ℝ) (N : Finset σ) : Prop :=
  (∀ x ∈ N, ‖f x‖ ≤ 1) ∧ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → η < dist (f x) (f y)

theorem packed_size (f : σ → Vec n) (N : Finset σ) (he : 0 < η) (h : Packed f η N) :
    (N.card:ℝ) ≤ (1+2/η)^n := by
  let μ := (volume : Measure (Vec n))
  let U := fun x : σ => ball (f x) (η/2)
  have hdis : (N : Set σ).PairwiseDisjoint U := by
    intro x hx y hy hxy
    rw [Function.onFun,Set.disjoint_left]
    intro z h₁ h₂
    have h₃ := h.2 x hx y hy hxy
    have hz := mem_ball.mp h₁
    rw [dist_comm] at hz
    linarith [mem_ball.mp h₂,dist_triangle (f x) z (f y)]
  have hsub : (⋃ x ∈ N, U x) ⊆ ball (0:Vec n) (1+η/2) := by
    intro z hz
    obtain ⟨x,hx,hm⟩ := Set.mem_iUnion₂.mp hz
    apply mem_ball.mpr
    have ht := dist_triangle z (f x) 0
    rw [dist_zero_right (f x)] at ht
    linarith [mem_ball.mp hm,h.1 x hx]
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
  simp_rw [hv _ _ (by positivity : (0:ℝ) < η/2), hv _ _ (by positivity : (0:ℝ) < 1+η/2),
    sum_const,nsmul_eq_mul] at hm
  rw [show 1+η/2 = (1+2/η)*(η/2) by field_simp; ring,mul_pow,mul_assoc] at hm
  exact le_of_mul_le_mul_right hm (by positivity : 0 < (η/2)^n*V)

theorem subset_net (f : σ → Vec n) (he : 0 < η) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ N : Finset σ, (N.card:ℝ) ≤ (1+2/η)^n ∧ ∀ x, ∃ y ∈ N, ‖f x-f y‖ ≤ η := by
  classical
  by_contra! hb
  have h : ∀ k : ℕ, ∃ N : Finset σ, N.card = k ∧ Packed f η N := by
    intro k
    induction k with
    | zero => exact ⟨∅,by simp,by simp [Packed]⟩
    | succ k ih =>
      obtain ⟨N,hN,hn⟩ := ih
      obtain ⟨x,hfar⟩ := hb N (packed_size f N he hn)
      have hnot : x ∉ N := by
        intro hm
        have := hfar x hm
        norm_num at this
        linarith
      refine ⟨insert x N,by rw [card_insert_of_notMem hnot,hN],?_,?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl|h'
        · exact hf _
        · exact hn.1 _ h'
      · intro y hy z hz hyz
        rcases mem_insert.mp hy with rfl|hyi <;> rcases mem_insert.mp hz with rfl|hzi
        · contradiction
        · rw [dist_eq_norm]; exact hfar _ hzi
        · rw [dist_comm,dist_eq_norm]; exact hfar _ hyi
        · exact hn.2 _ hyi _ hzi hyz
  obtain ⟨N,hN,hp⟩ := h (⌊(1+2/η)^n⌋₊+1)
  have hle := packed_size f N he hp
  rw [hN,Nat.cast_add,Nat.cast_one] at hle
  exact (Nat.lt_floor_add_one _).not_ge hle

end TwoPoint
