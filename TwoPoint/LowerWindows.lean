import TwoPoint.LocalCounts
import TwoPoint.LeastShift

/-! Uniform lower examples, §1.2 of the December 30 revision.
Use two fixed bulk windows of high probability, then subdivide. -/
noncomputable section
open MeasureTheory Real Filter Set Finset
namespace TwoPoint.Uniform
variable {B R t p : ℝ}

theorem refine_hit (s : Sample B) (F : Set s.Ω) (x : ℝ)
    (hR : 1 ≤ R) (ht : 0 < t) (ht' : t ≤ 1) (hp : 0 < p)
    (h : p ≤ s.μ.real (s.hit x R ∩ F)) :
    ∃ y : ℝ, |y-x| ≤ R ∧ p*(t/(4*R)) ≤ s.μ.real (s.hit y t ∩ F) := by
  let J := Finset.range (⌊2*R/t⌋₊+1)
  let y := fun j : ℕ => x-R+j*t
  have hr : 0 < R := by linarith
  have hJ : ∀ j ∈ J, |y j-x| ≤ R := by
    intro j hj
    have he : j ≤ ⌊2*R/t⌋₊ := Nat.le_of_lt_succ (mem_range.mp hj)
    have hm := (le_div_iff₀ ht).mp ((Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity)))
    unfold y
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (j:ℝ)*t by positivity]
  let E := fun j => s.hit (y j) t ∩ F
  have hsub : s.hit x R ∩ F ⊆ ⋃ j ∈ J, E j := by
    rintro ω ⟨⟨i,hi⟩,hf⟩
    obtain ⟨hl,hu⟩ := abs_le.mp hi
    let z := s.eig ω i-x+R
    have hz : 0 ≤ z := by unfold z; linarith
    have hh := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hz ht.le))
    have hh' := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (z/t))
    refine Set.mem_iUnion₂.mpr ⟨⌊z/t⌋₊,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (by unfold z; linarith) ht.le))),⟨i,?_⟩,hf⟩
    rw [abs_le]
    unfold y
    change -t ≤ _ ∧ _ ≤ t
    dsimp [z] at *
    constructor <;> linarith
  have hcard : (J.card:ℝ) ≤ 3*R/t := by
    rw [show J.card = _ from card_range _,Nat.cast_add,Nat.cast_one]
    have he := Nat.floor_le (show 0 ≤ 2*R/t by positivity)
    rw [le_div_iff₀ ht]
    linarith [(le_div_iff₀ ht).mp he]
  by_contra! hn
  have hsum := (h.trans (measureReal_mono hsub (measure_ne_top _ _))).trans
    (measureReal_biUnion_finset_le J E)
  have hc := hsum.trans (sum_le_sum fun j hj => (hn _ (hJ j hj)).le)
  rw [sum_const,nsmul_eq_mul] at hc
  have hh := hc.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  rw [show 3*R/t*(p*(t/(4*R))) = 3*p/4 by field_simp] at hh
  linarith

theorem large_windows (B : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s : Sample B, 4*R ≤ s.N →
    1/2 ≤ s.μ.real (s.hit (-(2*R)) R ∩ s.hit (2*R) R) := by
  obtain ⟨c,C,T,hc,hC,_,h⟩ := count_large B (K := 1) zero_lt_one (by norm_num)
  have hCp : 0 < C := by linarith
  obtain ⟨R,hR,hT,he⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop T).and
      ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hc)).eventually
        (gt_mem_nhds (show 0 < 1/(4*C) by positivity))))).exists
  have he' : C*err c R ≤ 1/4 := by
    change exp (-(R*c)) < 1/(4*C) at he
    rw [lt_div_iff₀ (by linarith : 0 < 4*C)] at he
    unfold err
    rw [neg_mul,mul_comm c R]
    linarith
  refine ⟨R,hR,?_⟩
  intro s hn
  have miss : ∀ x : ℝ, |x| ≤ 2*R → s.μ.real (s.hit x R)ᶜ ≤ 1/4 := by
    intro x hx
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      ((h s x R (by linarith) hT (by linarith)).trans he')
    intro ω hw hw'
    have hpos : 0 < pointCount (s.eig ω) x R :=
      Nat.cast_pos (α := ℝ) |>.mp ((mul_pos hc (by linarith)).trans_le hw'.1)
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
    exact hw ⟨i,(mem_filter.mp hi).2⟩
  let F := s.hit (-(2*R)) R ∩ s.hit (2*R) R
  have hu : s.μ.real Fᶜ ≤ 1/4+1/4 := by
    unfold F
    rw [compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add
      (miss _ (by rw [abs_neg,abs_of_nonneg (by linarith)]))
      (miss _ (by rw [abs_of_nonneg (by linarith)])))
  have hl := measureReal_union_le (μ := s.μ) F Fᶜ
  rw [union_compl_self,probReal_univ] at hl
  change _ ≤ s.μ.real F
  linarith
end TwoPoint.Uniform
