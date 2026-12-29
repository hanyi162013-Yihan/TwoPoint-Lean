import TwoPoint.Green

/-! Orthogonal change of coordinates from the full basis to a deleted
coordinate and an eigenbasis of the minor. The coupling b absorbs the
scaling factor of the matrix. -/
noncomputable section
open Real Finset
namespace TwoPoint
variable {n m : ℕ} {v : ℝ}

structure Arrow (t : Fin n → ℝ) (y b : Fin m → ℝ) (d : ℝ) where
  w : Fin n → ℂ
  u : Fin n → Fin m → ℂ
  unit : ∑ i, w i ^ 2 = 1
  perp : ∀ k, ∑ i, u i k * w i = 0
  col : ∀ k, ∑ i, u i k ^ 2 = 1
  row : ∀ i, w i ^ 2 + ∑ k, u i k ^ 2 = 1
  upper : ∀ i k, ((t i : ℂ) - y k) * u i k = b k * w i
  lower : ∀ i, ((t i : ℂ) - d) * w i = ∑ k, (b k : ℂ) * u i k

def coupling (y b : Fin m → ℝ) (v : ℝ) : ℂ :=
  ∑ k, green (y k) v * (b k : ℂ)^2

namespace Arrow
variable {t : Fin n → ℝ} {y b : Fin m → ℝ} {d : ℝ} (A : Arrow t y b d)

def entry (v : ℝ) := ∑ i, green (t i) v * A.w i ^ 2

theorem shift (hv : 0 < v) (k : Fin m) (r : Fin n → ℂ) :
    ∑ i, green (t i) v * (A.u i k * r i) =
      green (y k) v * ∑ i, A.u i k * r i -
      green (y k) v * b k * ∑ i, green (t i) v * (A.w i * r i) := by
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  linear_combination
    A.u i k * r i * green_diff (t i) (y k) hv -
    green (t i) v * green (y k) v * r i * A.upper i k

theorem mixed (hv : 0 < v) (k : Fin m) :
    ∑ i, green (t i) v * (A.u i k * A.w i) =
      -(green (y k) v * b k * A.entry v) := by
  rw [A.shift hv, A.perp, mul_zero, zero_sub]
  simp only [entry,sq]

theorem diagonal (hv : 0 < v) (k : Fin m) :
    ∑ i, green (t i) v * A.u i k ^ 2 =
      green (y k) v + (green (y k) v * b k)^2 * A.entry v := by
  have h := A.shift hv k (fun i => A.u i k)
  simp only [← sq, A.col,mul_one] at h
  simp_rw [fun i => mul_comm (A.w i) (A.u i k), A.mixed hv k] at h
  rw [h]
  ring

theorem trace (hv : 0 < v) :
    transform t v - transform y v =
      (1 + ∑ k, (green (y k) v * b k)^2) * A.entry v := by
  have h : transform t v = A.entry v + ∑ i, ∑ k, green (t i) v * A.u i k ^ 2 := by
    unfold transform entry
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum,← mul_add,A.row,mul_one]
  rw [h,sum_comm]
  simp_rw [A.diagonal hv]
  rw [sum_add_distrib,← sum_mul]
  unfold transform
  ring

theorem schur (hv : 0 < v) :
    ((d : ℂ) - v * Complex.I - coupling y b v) * A.entry v = 1 := by
  have h : (∑ i, A.w i ^ 2) = ((d : ℂ) - v * Complex.I) * A.entry v +
      ∑ i, ∑ k, (b k : ℂ) * (green (t i) v * (A.u i k * A.w i)) := by
    rw [entry,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hh : (∑ k, (b k : ℂ) * (green (t i) v * (A.u i k * A.w i))) =
        (∑ k, (b k : ℂ) * A.u i k) * (green (t i) v * A.w i) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    rw [hh,← A.lower i]
    linear_combination - A.w i ^ 2 * green_mul (t i) hv
  rw [A.unit,sum_comm] at h
  simp_rw [← mul_sum,A.mixed hv] at h
  rw [h,sub_mul,coupling,sum_mul,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end Arrow
end TwoPoint
