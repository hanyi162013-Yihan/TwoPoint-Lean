import TwoPoint.UniformWindows
/-! The exact overlap length and the inverse first power of the separation.
Endpoint contact contributes zero length, with the atom in the error term. -/
noncomputable section
open Real MeasureTheory Metric Set
namespace TwoPoint.Uniform
variable {B x y t u g : ℝ}

theorem overlap_bound (ht : 0 ≤ t) (hu : 0 ≤ u) (hg : 0 < g) (hd : g ≤ |x-y|) :
    overlap x y t u * g ≤ 4*t*u := by
  let l := max (x-t) (y-u)
  let r := min (x+t) (y+u)
  have h₁ : x-t ≤ l := le_max_left _ _
  have h₂ : y-u ≤ l := le_max_right _ _
  have h₃ : r ≤ x+t := min_le_left _ _
  have h₄ : r ≤ y+u := min_le_right _ _
  change max 0 (r-l)*g ≤ _
  rcases le_total r l with h|h
  · rw [max_eq_left (by linarith : r-l ≤ 0),zero_mul]
    positivity
  rw [max_eq_right (by linarith : 0 ≤ r-l)]
  have hs : g ≤ t+u := hd.trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  rcases le_total t u with h'|h'
  · apply (mul_le_mul (by linarith : r-l ≤ 2*t) (by linarith : g ≤ 2*u) hg.le
      (by positivity)).trans
    exact le_of_eq (by ring)
  apply (mul_le_mul (by linarith : r-l ≤ 2*u) (by linarith : g ≤ 2*t) hg.le
    (by positivity)).trans
  exact le_of_eq (by ring)

theorem FactorialBound.inverse (F : FactorialBound B) (s : Sample B)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hg : 0 < g) (hg' : g ≤ 1) (hd : g ≤ |x-y|) :
    s.μ.real (s.pair x y t u) ≤ 80*F.C*(g⁻¹*t*u+err F.q s.N) := by
  have hc : 0 < F.C := by linarith [F.one]
  have h₁ : (t*u+overlap x y t u)*g ≤ 5*t*u := by
    linarith [overlap_bound ht hu hg hd,mul_le_mul_of_nonneg_left hg' (mul_nonneg ht hu)]
  have h₂ := (le_div_iff₀ hg).mpr h₁
  rw [show 5*t*u/g = 5*(g⁻¹*t*u) by ring] at h₂
  apply (F.pair s x y t u ht hu).trans
  linarith [mul_le_mul_of_nonneg_left h₂ hc.le,mul_pos hc (err_pos F.q s.N)]

def interval (s : Sample B) (a t : ℝ) := Icc (a-t/√s.N) (a+t/√s.N)

theorem overlap_eq (s : Sample B) (a b t u : ℝ) :
    overlap (√s.N*a) (√s.N*b) t u =
      √s.N * volume.real (interval s a t ∩ interval s b u) := by
  have hs := sqrt_pos.mpr s.positive
  rw [interval,interval,Icc_inter_Icc,Real.volume_real_Icc]
  change _ = √s.N * max (min (a+t/√s.N) (b+u/√s.N) - max (a-t/√s.N) (b-u/√s.N)) 0
  simp only [mul_max_of_nonneg _ _ hs.le,mul_sub,
    mul_min_of_nonneg _ _ hs.le,mul_add,mul_div_cancel₀ _ hs.ne',mul_zero,overlap]
  exact max_comm _ _

theorem count_product (s : Sample B) (ω : s.Ω) (U V : Set ℝ) :
    count (levels s) U ω * count (levels s) V ω =
    count (orderedPair s) (U ×ˢ V) ω + count (levels s) (U ∩ V) ω := by
  classical
  let f := fun ij : Fin s.n × Fin s.n =>
    U.indicator (fun _ => (1:ℝ)) (s.eig ω ij.1) * V.indicator (fun _ => (1:ℝ)) (s.eig ω ij.2)
  have h := sum_off_diagonal f
  rw [Fintype.sum_prod_type] at h
  have he : ∀ x y, (U ×ˢ V).indicator (fun _ => (1:ℝ)) (x,y) =
      U.indicator (fun _ => (1:ℝ)) x * V.indicator (fun _ => (1:ℝ)) y := by
    intro x y
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ V <;> simp [hx,hy]
  have hd : ∀ x, (U ∩ V).indicator (fun _ => (1:ℝ)) x =
      U.indicator (fun _ => (1:ℝ)) x * V.indicator (fun _ => (1:ℝ)) x := by
    intro x
    by_cases hx : x ∈ U <;> by_cases hy : x ∈ V <;> simp [hx,hy]
  simp only [count,levels,orderedPair,he,hd,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact h.symm
end TwoPoint.Uniform
