import TwoPoint.DiffuseRows
import TwoPoint.SmallScales
import TwoPoint.SpreadRows

/-! Reserve a small coordinate set for anti-concentration. A spread
vector has enough moderately sized coordinates even after throwing away
all entries larger than the Gaussian frequency range. -/
noncomputable section
open Real MeasureTheory Finset
open scoped Matrix
namespace TwoPoint
variable {n : ℕ} {B δ η t : ℝ} {v : Vec n}

def dispersed (v : Vec n) (δ η : ℝ) :=
  ∀ S : Finset (Fin n), (S.card:ℝ) ≤ δ*n → η ≤ ‖cut Sᶜ v‖

def reserveMass (δ η : ℝ) := δ*η^2/16
def reserveStart (B δ t : ℝ) := max (4/δ) (2*(upperScale B)^2/(δ*t^2))
def reserveSize (δ n : ℝ) := ⌊δ*n/2⌋₊

theorem reserveSize_bounds (hn : 0 < n) (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (h : 4/δ ≤ (n:ℝ)) :
    δ*n/4 ≤ (reserveSize δ n:ℝ) ∧ (reserveSize δ n:ℝ) ≤ δ*n/2 ∧
      15*n ≤ 16*(n-reserveSize δ n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : (reserveSize δ n:ℝ) ≤ δ*n/2 := Nat.floor_le (by positivity)
  have hl : δ*n/2 < (reserveSize δ n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨by linarith [(div_le_iff₀ hd).mp h],hu,?_⟩
  have h₁ : 16*(reserveSize δ n:ℝ) ≤ n := by nlinarith
  have h₂ : 16*reserveSize δ n ≤ n := by exact_mod_cast h₁
  omega

theorem reserve (hn : 0 < n) (hd : 0 < δ) (hd' : δ ≤ 1/8) (he : 0 < η)
    (ht : 0 < t) (h : reserveStart B δ t ≤ n) (hv : ‖v‖ = 1)
    (hs : dispersed v δ η) :
    ∃ I : Finset (Fin n), I.card = n-reserveSize δ n ∧
      reserveMass δ η ≤ ∑ i ∈ Iᶜ, (v i)^2 ∧ ∀ i ∈ Iᶜ, upperScale B * |v i| ≤ t := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hl,hu,_⟩ := reserveSize_bounds hn hd hd' (max_le_iff.mp h).1
  have hscale := (div_le_iff₀ (by positivity : 0 < δ*t^2)).mp (max_le_iff.mp h).2
  obtain ⟨T,hT,hsmall⟩ := large_coords hn hd hv
  let S := univ.filter fun i => η/2/√(n:ℝ) ≤ |v i|
  have hS : δ*n ≤ (S.card:ℝ) := many_rows hn he hs
  have hcard : (S.card:ℝ) ≤ ((S \ T).card:ℝ)+T.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := S) (t := T))
  have hk : reserveSize δ n ≤ (S \ T).card := by
    exact_mod_cast (show (reserveSize δ n:ℝ) ≤ ((S \ T).card:ℝ) by linarith)
  obtain ⟨J,hJ,hk'⟩ := exists_subset_card_eq hk
  refine ⟨Jᶜ,by rw [card_compl,Fintype.card_fin,hk'],?_⟩
  rw [compl_compl]
  constructor
  · calc
      _ = δ*n/4*(η/2/√(n:ℝ))^2 := by
        rw [div_pow,sq_sqrt hn'.le]; unfold reserveMass; field_simp; norm_num
      _ ≤ (J.card:ℝ)*(η/2/√(n:ℝ))^2 := by
        rw [hk']; exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
      _ = ∑ _i ∈ J, (η/2/√(n:ℝ))^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hi' : η/2/√(n:ℝ) ≤ |v i| := (mem_filter.mp (mem_sdiff.mp (hJ hi)).1).2
        simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hi' 2
  · intro i hi
    have hi' := hsmall i (mem_sdiff.mp (hJ hi)).2
    apply le_of_sq_le_sq _ ht.le
    rw [mul_pow,sq_abs]
    apply (mul_le_mul_of_nonneg_left hi' (sq_nonneg (upperScale B))).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith

theorem dispersed_probability (s : Sample B) (hd : 0 < δ) (hd' : δ ≤ 1/8) (he : 0 < η)
    (ht : 0 < t) (h : reserveStart B δ t ≤ s.N) {u : Vec s.n} (hv : ‖u‖ = 1)
    (hs : dispersed u δ η) (y : Vec s.n) :
    s.μ.real {ω | ‖s.normalized ω u-y‖ ≤ t} ≤
      exp s.N*(diffuseMoment B (reserveMass δ η)*t)^(s.n-reserveSize δ s.N) := by
  obtain ⟨I,hI,hm,hi⟩ := reserve s.pos hd hd' he ht h hv hs
  have ha : 0 < reserveMass δ η := by unfold reserveMass; positivity
  rw [← hI]
  apply le_trans _ (diffuse_symmetric s I ha hm ht hi (fun i => √s.N*y i))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  have heq : ∀ i, √s.N*(s.normalized ω u-y) i =
      rowForm u (fun j => s.matrix ω i j) - √s.N*y i := by
    intro i
    change √s.N*((√s.N)⁻¹*((s.matrix ω *ᵥ u.ofLp) i) - y i) = _
    rw [mul_sub, mul_inv_cancel_left₀ (sqrt_pos.mpr s.positive).ne']
    simp [Matrix.mulVec,dotProduct,rowForm,mul_comm]
  change (∑ i, (rowForm u (fun j => s.matrix ω i j)-√s.N*y i)^2) ≤ _
  simp_rw [← heq,mul_pow,sq_sqrt s.positive.le,← mul_sum,coord_energy]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2) s.positive.le
end TwoPoint
