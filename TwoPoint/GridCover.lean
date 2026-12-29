import TwoPoint.CodeSize

/-! Internal net at a small threshold in §13.2. Only the distinguished
column needs to have a lattice approximation. -/
noncomputable section
open Real Finset
namespace TwoPoint
variable {n r : ℕ} {a R c t : ℝ} {I : Finset (Fin n)}

theorem first_approximation {v : Vec n} {u : Vec I.card} {y : ℝ}
    (hx : ‖cut I v-partNorm I v • u‖ ≤ 2*t) (hu : ‖u‖ = 1)
    (hy : |partNorm I v-y| ≤ t) : ‖cut I v-y • u‖ ≤ 3*t := by
  have hh := norm_sub_le_norm_sub_add_norm_sub (cut I v) (partNorm I v • u) (y • u)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,hu,mul_one] at hh
  linarith

set_option maxHeartbeats 500000 in
theorem grid_cover (hn : 0 < n) (hr : r ≤ 2) (hc : 0 < c) (ha : 0 < a) (hR : 0 < R)
    (hI : (n:ℝ) ≤ 2*I.card) (ht : t = a*√(n:ℝ)/R) (ht' : t ≤ 1/10)
    (htc : t*c ≤ a) (j : Fin r) {S : Set (Fin n → Vec r)}
    (hs : ∀ V ∈ S, IsFrame V ∧ CloseToGrid I a R (frameColumn V j)) :
    FrameNet S t ((gridFactor c/t)^(r*n+1)*a^I.card) := by
  have hp : 0 < t := by rw [ht]; positivity
  obtain ⟨A,hA,ha'⟩ := scalar_cover zero_lt_one hp
  obtain ⟨Y,hY,hy⟩ := ball_cover zero_lt_one hp Iᶜ.card
  obtain ⟨Z,hZ,hz⟩ := ball_cover zero_lt_one hp n
  let P := fun p : GridCode j I a t A Y Z => CodeFits I j t
    (p.2.1.val • integerDirection p.1.val) p.2.2.1.val (fun k => (p.2.2.2 k).val)
  apply net_by_code (code_size hc ha hp (by linarith) htc j hA hY hZ) P
  · intro V hV
    obtain ⟨hF,hg⟩ := hs V hV
    have hv := hF.column_norm j
    obtain ⟨p,hp',h₁,h₂⟩ := projection_code hn ha hR hI ht ht' hv hg
    have hb : |partNorm I (frameColumn V j)| ≤ 1 := by
      rw [partNorm_eq,abs_of_nonneg (norm_nonneg _)]
      exact (cut_le I _).trans hv.le
    obtain ⟨x,hx,hx'⟩ := ha' _ hb
    obtain ⟨y,hy',hy''⟩ := hy (cut Iᶜ (frameColumn V j)) ((cut_le _ _).trans hv.le)
    choose z hz' hz'' using fun k : ↥(others j) => hz _ (hF.column_norm k.val).le
    exact ⟨(⟨p,hp'⟩,⟨x,hx⟩,⟨y,hy'⟩,fun k => ⟨z k,hz' k⟩),
      first_approximation h₂ h₁ hx',hy'',hz''⟩
  · exact fun _ _ _ hv hw => code_diameter hr hv hw

def lowerLevel {B : ℝ} (ν : EntryLaw B) (D I : Finset (Fin n))
    (j : Fin r) (L b a R : ℝ) :=
  {V : Fin n → Vec r | IsFrame V ∧ SmallThreshold ν D L (err b n) V ∧
    CloseToGrid I a R (frameColumn V j)}

theorem grid_scale (hn : 0 < n) (hc : 0 < c) (ha : 0 < a) (ha' : a ≤ c/10)
    (hR : c*√(n:ℝ) ≤ R) (ht : t = a*√(n:ℝ)/R) :
    0 < R ∧ 0 < t ∧ t*c ≤ a ∧ t ≤ 1/10 := by
  have hp : 0 < R := lt_of_lt_of_le (by positivity) hR
  have ht' : 0 < t := by rw [ht]; positivity
  have h : t*c ≤ a := by
    rw [ht,div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hR ha.le]
  exact ⟨hp,ht',h,le_of_mul_le_mul_right (by linarith) hc⟩
end TwoPoint
