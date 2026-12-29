import TwoPoint.RectangleHS
import TwoPoint.GridDetection

/-! Proposition 11.3. The event is formulated using a frame of small
total image norm. This also covers the event obtained by taking k
orthogonal right singular vectors. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B t M : ℝ} {l n k p : ℕ}

theorem TorusBudget.nonneg {Y : Fin n → Vec p} (hM : TorusBudget B Y t M) : 0 ≤ M := by
  have hu : 1 ≤ upperScale B := by
    rw [upperScale,Real.one_le_sqrt]
    exact (one_le_div (smallConst_bounds B).1).mpr (by linarith [(smallConst_bounds B).2])
  have hz : ((1/2,0) : ℝ × ℝ) ∈ dilationSet B := by
    change 1/2 ≤ |(1:ℝ)/2-0| ∧ |(1:ℝ)/2-0| ≤ _
    norm_num
    linarith
  exact (integral_nonneg fun _ => (err_pos _ _).le).trans (hM _ hz)

def RectEvent (C s : ℝ) (l n k : ℕ) : Set (Fin l → Col n) :=
  {P | hsEnergy P ≤ C*l*n ∧ HasSmallFrame P k s}

theorem test_zero (ν : EntryLaw B) (Y : Fin n → Vec p) (Q : Fin l → Vec p)
    (hM : TorusBudget B Y t M) (S : Set (Fin l → Col n)) :
    (∫ X, S.indicator (fun X => exp (-rowLoss Y Q t X)) X ∂LazyMatrix ν l n) ≤ M^l := by
  classical
  let U : Fin n → Vec 0 := 0
  have hu : TestRows U := by
    constructor
    · intro g
      simp [U]
    · simp [energy,U]
  have hN : (({U} : Finset _).card:ℝ) ≤ exp (jointRate B*l*(0:ℕ)/4) := by simp
  have hh : ∀ X ∈ S, ∃ F ∈ ({U} : Finset _), testLoss F X ≤ jointRate B*l*(0:ℕ)/4 :=
    fun X _ => ⟨U,mem_singleton_self _,by simp [U,testLoss,synthesis]⟩
  simpa using tested_matrix ν Y Q hM hM.nonneg {U}
    (fun _ h => (mem_singleton.mp h).symm ▸ hu) hN S hh

open Rounding in
theorem proposition113 (B : ℝ) :
    ∃ C s α : ℝ, 0 < C ∧ 0 < s ∧ 0 < α ∧
      (∀ (ν : EntryLaw B) (l n : ℕ),
        (LazyMatrix ν l n).real {P | C*l*n < hsEnergy P} ≤ err 1 ((l:ℝ)*n)) ∧
      ∀ (ν : EntryLaw B) (l n k p : ℕ), (n:ℝ) ≤ α*l → k ≤ n →
        ∀ (Y : Fin n → Vec p) (Q : Fin l → Vec p) (t M : ℝ), TorusBudget B Y t M →
        (∫ X, (RectEvent C s l n k).indicator (fun X => exp (-rowLoss Y Q t X)) X
          ∂LazyMatrix ν l n) ≤ exp (-(jointRate B)*l*k/2)*M^l := by
  obtain ⟨C,hC,hcut⟩ := rectangle_cutoff B
  let c := jointRate B
  have hc : 0 < c := jointRate_pos B
  let η := min (1/42) (√(c/(1536*C)))
  have hη : 0 < η := by unfold η; positivity
  have hd := gridCost_pos hη
  have ht : 192*C*η^2 ≤ c/8 := by
    have hh := pow_le_pow_left₀ hη.le
      (show η ≤ √(c/(1536*C)) from min_le_right _ _) 2
    rw [sq_sqrt (by positivity),le_div_iff₀ (by positivity)] at hh
    linarith
  refine ⟨C,c/16,c/(4*gridCost η),hC,by positivity,by positivity,hcut,?_⟩
  intro ν l n k p hα hk Y Q t M hM
  rcases Nat.eq_zero_or_pos k with rfl|hk₀
  · simpa using test_zero ν Y Q hM (RectEvent C (c/16) l n 0)
  have hn := hk₀.trans_le hk
  have hl : 0 < l := by
    by_contra! h
    have he : l = 0 := by omega
    rw [he,Nat.cast_zero,mul_zero] at hα
    exact (by positivity : 0 < (n:ℝ)).not_ge hα
  apply tested_matrix ν Y Q hM hM.nonneg (gridTests n k η)
    (fun _ h => gridTests_valid h) (pay_grid k hη hα)
  exact fun _ h => detect_frame hn hl hk₀ hk hη (min_le_left _ _) hC ht h.1 h.2

end TwoPoint
