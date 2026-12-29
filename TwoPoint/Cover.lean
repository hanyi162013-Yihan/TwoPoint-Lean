import TwoPoint.Model

/-! A one-dimensional cover of the affine strip in §8.
Choose an actual admissible point in each occupied cell, preserving
separation even near the endpoints. This costs a factor 2+A in width. -/

noncomputable section
open MeasureTheory Set
namespace TwoPoint
variable {B : ℝ}

private theorem cell {R t y : ℝ} (ht : 0 < t) (hy : |y| ≤ R) :
    ∃ j ∈ Finset.range (⌊2*R/t⌋₊ + 1),
      (j : ℝ)*t ≤ y+R ∧ y+R < (j+1 : ℝ)*t := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  refine ⟨⌊(y+R)/t⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_, ?_⟩
  · exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) ht.le)
  · exact (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (by linarith) ht.le))
  · exact (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)

private theorem strip_diameter {x y X Y a A D t : ℝ} (_ht : 0 < t)
    (ha : |a| ≤ A) (h : |x + a*y - D| ≤ t) (h' : |X + a*Y - D| ≤ t)
    (hy : |y-Y| ≤ t) : |x-X| ≤ (2+A)*t := by
  have hm : |a*(y-Y)| ≤ A*t := by
    rw [abs_mul]
    exact mul_le_mul ha hy (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [abs_le] at *
  constructor <;> linarith

theorem affine_cover (s : Sample B) {K Δ a D A ε u q : ℝ} (hK : 0 ≤ K)
    (ha : |a| ≤ A) (hu : 0 < u) (hu1 : u ≤ 1) (he : ε ≤ u) (hq : 0 ≤ q)
    (hp : ∀ x y : ℝ, |x| ≤ K*s.N → |y| ≤ K*s.N → Δ ≤ |x-y| →
      s.μ.real (s.pair x y ((2+A)*(u/s.N)) ((2+A)*(u/s.N))) ≤ q) :
    s.μ.real (s.affine (K*s.N) Δ a D ε) ≤ (2*K+1)*s.N^2/u*q := by
  have hn := s.positive
  have hA := (abs_nonneg a).trans ha
  let t := u/s.N
  let R := K*s.N
  have ht : 0 < t := div_pos hu hn
  have hR : 0 ≤ R := mul_nonneg hK hn.le
  let J := Finset.range (⌊2*R/t⌋₊ + 1)
  let ok := fun (j : ℕ) (x y : ℝ) => |x| ≤ R ∧ |y| ≤ R ∧ Δ ≤ |x-y| ∧
    |x+a*y-D| ≤ t ∧ (j : ℝ)*t ≤ y+R ∧ y+R < (j+1 : ℝ)*t
  let E := fun j => {ω : s.Ω | ∃ i l, ok j (s.eig ω i) (s.eig ω l)}
  have hs : s.affine R Δ a D ε ⊆ ⋃ j ∈ J, E j := by
    rintro ω ⟨i,l,hi,hl,hil,hd⟩
    obtain ⟨j,hj,hcell⟩ := cell ht hl
    exact mem_iUnion₂.mpr ⟨j,hj,i,l,hi,hl,hil,
      hd.trans (div_le_div_of_nonneg_right he hn.le),hcell⟩
  have heach : ∀ j ∈ J, s.μ.real (E j) ≤ q := by
    intro j _
    by_cases h : (E j).Nonempty
    · obtain ⟨ω,i,l,hi,hl,hsep,hstrip,hlo,hhi⟩ := h
      apply le_trans _ (hp _ _ hi hl hsep)
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro ω' ⟨i',l',_,_,_,hstrip',hlo',hhi'⟩
      have hy : |s.eig ω' l' - s.eig ω l| ≤ t :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨i',strip_diameter ht ha hstrip' hstrip hy⟩,
        ⟨l',hy.trans (by change t ≤ (2+A)*t; nlinarith)⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty]
      exact hq
  have hc : (J.card : ℝ) ≤ (2*K+1)*s.N^2/u := by
    simp only [J, Finset.card_range, Nat.cast_add, Nat.cast_one]
    have hfl := Nat.floor_le (div_nonneg (by linarith : 0 ≤ 2*R) ht.le)
    have h1 : 1 ≤ s.N^2/u := (le_div_iff₀ hu).mpr (by nlinarith [s.one])
    calc
      _ ≤ 2*R/t + s.N^2/u := add_le_add hfl h1
      _ = _ := by unfold R t; field_simp
  calc
    _ ≤ s.μ.real (⋃ j ∈ J, E j) := measureReal_mono hs (measure_ne_top _ _)
    _ ≤ ∑ j ∈ J, s.μ.real (E j) := measureReal_biUnion_finset_le J E
    _ ≤ ∑ _j ∈ J, q := Finset.sum_le_sum heach
    _ = J.card * q := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hq

theorem product_separated {K Δ : ℝ} {l : ℕ} (hΔ : 0 < Δ)
    (H : ProductBound B K 0 l) : Separated B K Δ := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  have hC' : 0 ≤ C := by linarith
  have hd : 0 < min 1 Δ := by positivity
  have hd1 : 1 ≤ (min 1 Δ)⁻¹ ^ l :=
    one_le_pow₀ ((one_le_inv₀ hd).mpr (min_le_left _ _))
  refine ⟨C * (min 1 Δ)⁻¹^l, one_le_mul_of_one_le_of_one_le hC hd1, c, hc, ?_⟩
  rintro s _ _ ⟨x,y,t,u,hx,hy,hsep,ht,hu,rfl,rfl⟩
  have hxy : x ≠ y := sub_ne_zero.mp (abs_pos.mp (hΔ.trans_le hsep))
  have hl : min 1 Δ ≤ sep x y := min_le_min le_rfl hsep
  have hi := (inv_le_inv₀ (hd.trans_le hl) hd).mpr hl
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (hd.trans_le hl).le) hi l
  refine (h s _ _ ⟨x,y,t,u,hx,hy,hxy,ht,hu,rfl,rfl⟩).trans ?_
  rw [pow_zero, one_mul, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC'
  rw [mul_assoc, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hpow (mul_nonneg ht hu))
    (le_mul_of_one_le_left (err_pos _ _).le hd1)

theorem corollary13 (H : Theorem12 B) : Corollary13 B :=
  fun κ _ hκ hk hΔ => product_separated hΔ (H κ hκ hk)

end TwoPoint
