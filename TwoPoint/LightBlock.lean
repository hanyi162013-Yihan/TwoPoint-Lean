import TwoPoint.FirstDistance

/-! Lemma 10.1, step 2. A block among the coordinates of squared
size at most 2/n suffices and costs a factor of √2 in the norm. -/
noncomputable section
open Real Finset
namespace TwoPoint
variable {n k : ℕ}

theorem light_block {u : Vec n} (hu : ‖u‖ = 1) (hn : 0 < n) (hk : 2*k ≤ n) :
    ∃ I : Finset (Fin n), I.card = k ∧ ∑ i ∈ I, (u i)^2 ≤ 2*(k:ℝ)/n := by
  let S := univ.filter fun i => (u i)^2 ≤ 2/(n:ℝ)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h : (Sᶜ.card:ℝ)*(2/(n:ℝ)) ≤ 1 := by
    calc
      _ = ∑ _i ∈ Sᶜ, 2/(n:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ Sᶜ, (u i)^2 := by
        apply sum_le_sum
        intro i hi
        simp [S] at hi
        exact hi.le
      _ ≤ ∑ i, (u i)^2 := sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ = _ := unit_mass hu
  rw [← mul_div_assoc,div_le_iff₀ hn',one_mul] at h
  have ht : Sᶜ.card*2 ≤ n := by exact_mod_cast h
  rw [card_compl,Fintype.card_fin] at ht
  obtain ⟨I,hI,hk'⟩ := exists_subset_card_eq (s := S) (n := k) (by omega)
  refine ⟨I,hk',?_⟩
  apply (sum_le_sum (s := I) (fun i hi => (mem_filter.mp (hI hi)).2)).trans
  rw [sum_const,hk',nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem light_scale {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hn : 2 ≤ δ*n) :
    ∃ k : ℕ, 0 < k ∧ 2*k ≤ n ∧ δ*n/2 ≤ k ∧ (k:ℝ) ≤ δ*n := by
  let k := ⌊δ*n⌋₊
  have hi : (k:ℝ) ≤ δ*n := Nat.floor_le (by positivity)
  have hl : δ*n < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k,?_,?_,by linarith,hi⟩
  · exact_mod_cast (show (0:ℝ) < k by linarith)
  · exact_mod_cast (show (2:ℝ)*k ≤ n by nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem mass_split (u : Vec n) (I : Finset (Fin n)) (hu : ‖u‖ = 1) :
    (∑ i : I, (u i.val)^2) + (∑ j : ↥Iᶜ, (u j.val)^2) = 1 := by
  rw [sum_coe_sort I (fun i => (u i)^2),sum_coe_sort Iᶜ (fun i => (u i)^2),
    add_comm,sum_compl_add_sum,unit_mass hu]

end TwoPoint
