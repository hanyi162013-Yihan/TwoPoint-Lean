import TwoPoint.CommonDeletion
import TwoPoint.Delocalization

/-! Lemma 2.2, coordinate selection. Keep at least half the coordinates
of an arbitrary orthonormal pair, bounding both from above and below. -/
noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {n : ℕ} {B : ℝ}

def largeRows (u : Vec n) := univ.filter (fun k => 4/√(n:ℝ) < |u k|)
theorem largeRows_card (hn : 0 < n) (u : Vec n) (hu : ‖u‖ = 1) :
    16*(largeRows u).card ≤ n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : ∑ _k ∈ largeRows u, (4/√(n:ℝ))^2 ≤ ∑ k, (u k)^2 := by
    apply le_trans (b := ∑ k ∈ largeRows u, (u k)^2) _ (sum_le_univ_sum_of_nonneg (fun i => sq_nonneg (u i)))
    apply sum_le_sum
    intro k hk
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity)
      ((mem_filter.mp hk).2.le : 4/√(n:ℝ) ≤ |u k|) 2
  rw [sum_const,nsmul_eq_mul,coord_energy,hu,one_pow,div_pow,sq_sqrt hn'.le,
    ← mul_div_assoc,div_le_iff₀ hn'] at h
  have hc : 16*((largeRows u).card:ℝ) ≤ n := by linarith
  exact_mod_cast hc

def eligible (N b q : ℝ) := b/√N ≤ |q| ∧ |q| ≤ 4/√N

theorem common_eligible {T : Vec n →ₗ[ℝ] Vec n} {b a e : ℝ}
    (hn : 0 < n) (hT : Delocalized T b) {u v : Vec n}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h₁ : T u = a • u) (h₂ : T v = e • v) :
    ∃ S : Finset (Fin n), (1/2:ℝ)*n ≤ S.card ∧
      ∀ k ∈ S, eligible n b (u k) ∧ eligible n b (v k) := by
  let I := univ.filter (fun i => b/√(n:ℝ) ≤ |u i|)
  let J := univ.filter (fun i => b/√(n:ℝ) ≤ |v i|)
  have h : 3*n ≤ 4*(I ∩ J).card :=
    common_rows _ _ (hT u hu a h₁) (hT v hv e h₂)
  let S := I ∩ J
  let L := largeRows u ∪ largeRows v
  refine ⟨S \ L,?_,?_⟩
  · have hL : 16*L.card ≤ 2*n := by
      have h' : L.card ≤ (largeRows u).card+(largeRows v).card := card_union_le _ _
      have hu' := largeRows_card hn u hu
      have hv' := largeRows_card hn v hv
      omega
    have h' : S.card - L.card ≤ (S \ L).card := le_card_sdiff _ _
    have hS : n ≤ 2*(S \ L).card := by unfold S at *; omega
    have hS' : (n:ℝ) ≤ 2*((S \ L).card:ℝ) := by exact_mod_cast hS
    linarith
  intro k hk
  obtain ⟨hS,hL⟩ := mem_sdiff.mp hk
  obtain ⟨hi,hj⟩ := mem_inter.mp hS
  simp only [L,largeRows,mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at hL
  exact ⟨⟨(mem_filter.mp hi).2,hL.1⟩,⟨(mem_filter.mp hj).2,hL.2⟩⟩

theorem lemma22 (B : ℝ) :
    ∃ b C c : ℝ, 0 < b ∧ 1 ≤ C ∧ 0 < c ∧ ∀ s : Sample B, ∃ E : Set s.Ω,
    s.μ.real E ≤ C*err c s.N ∧ ∀ ω ∉ E, ∀ i j : Fin s.n, ∃ S : Finset (Fin s.n),
      1/2*s.N ≤ S.card ∧ ∀ k ∈ S,
        eligible s.N b (s.basis ω i k) ∧ eligible s.N b (s.basis ω j k) := by
  obtain ⟨b,hb,C,hC,c,hc,h⟩ := TwoPoint.lemma21 B
  refine ⟨b,C,c,hb,hC,hc,fun s => ⟨{ω | ¬ Delocalized (s.normalized ω) b},?_,?_⟩⟩
  · simpa only [zero_add] using h s _ _ ⟨rfl,rfl⟩
  intro ω hw i j
  exact common_eligible s.pos (not_not.mp hw) ((s.basis ω).norm_eq_one i)
    ((s.basis ω).norm_eq_one j) (s.basis_eigen ω i) (s.basis_eigen ω j)

theorem cut_inner (k : Fin n) (u v : Vec n) :
    ⟪cut (keep k) u,cut (keep k) v⟫ + u k*v k = ⟪u,v⟫ := by
  have h := keep_energy k (u-v)
  rw [map_sub,norm_sub_sq_real,norm_sub_sq_real] at h
  change _ + (u k-v k)^2 = _ at h
  linarith [keep_energy k u,keep_energy k v]

end TwoPoint.Uniform
