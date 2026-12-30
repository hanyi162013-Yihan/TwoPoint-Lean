import TwoPoint.SignedBasis
/-! The projection bounds allow the list to be chosen after sampling
the minor, with no assumption on the signs or order. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {m : Sample B} {W : m.Ω}
  {A S : Finset (Fin m.n)} {i : Fin m.n}
variable {g d r C L : ℝ} {q n : ℕ}
variable {k : ℕ}

def ListTests (m : Sample B) (W : m.Ω) (q : ℕ) (s C a : ℝ) :=
  ∀ k : ℕ, k ≤ q → ∀ v : Fin k → Vec m.n, Orthonormal ℝ v →
    (∀ j, ∃ t : ℝ, m.op W (v j) = t • v j) →
    ∀ y t : Fin k → ℝ, (∀ i, 0 ≤ t i) →
      (m.law.cols m.n).real (listBox v y t) ≤ C*((∏ i, min 1 (t i))+err a m.N) ∧
      ∀ w : Vec m.n, ‖w‖ ≤ 1 → Integrable (weightAt w s) (m.law.cols m.n) ∧
        (∫ X in listBox v y t, weightAt w s X ∂m.law.cols m.n) ≤
          C*((∏ i, min 1 (t i))+err a m.N)

theorem Tests.lists {s : ℝ} (h : Tests m W q s C a) (hw : W ∉ m.repeated) :
    ListTests m W q s C a := by
  intro k hk v hv he y t ht
  obtain ⟨e,u,hu⟩ := eigen_list hw hv he
  obtain ⟨y',t',ht',hb⟩ := signed_box e u hu y t
  have hh : ∀ i ∈ univ.map e, 0 ≤ t' i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    rw [ht']
    exact ht _
  rw [hb]
  simpa only [widths,prod_map,ht'] using h (univ.map e) (by simpa) y' t' hh

theorem lemma31_lists (B : ℝ) (q : ℕ) :
    ∃ C a : ℝ, 1 ≤ C ∧ 0 < a ∧ ∃ E : (m : Sample B) → Set m.Ω,
      (∀ m : Sample B, m.μ.real (E m) ≤ C*err a m.N) ∧
      ∀ s : ℝ, 1 ≤ s → ∃ D d : ℝ, 0 < D ∧ 0 < d ∧
        ∀ (m : Sample B) (W : m.Ω), W ∉ E m → ListTests m W q s D d := by
  obtain ⟨C,a,hC,ha,E,hE,h⟩ := lemma31 B q
  obtain ⟨D,hD,b,hb,hb'⟩ := Paper.direct_simple B
  refine ⟨C+D,min a b,by linarith,by positivity,fun m => E m ∪ m.repeated,?_,?_⟩
  · intro m
    apply (measureReal_union_le _ _).trans
    rw [add_mul]
    have hs := hb' m
    rw [← Paper.repeated_eq] at hs
    exact add_le_add ((hE m).trans (mul_le_mul_of_nonneg_left
      (err_mono (min_le_left _ _) m.positive.le) (by linarith)))
      (hs.trans (mul_le_mul_of_nonneg_left
        (err_mono (min_le_right _ _) m.positive.le) (by linarith)))
  intro s hs
  obtain ⟨D,d,hD,hd,hh⟩ := h s hs
  exact ⟨D,d,hD,hd,fun m W hw =>
    (hh m W fun h' => hw (Or.inl h')).lists (fun h' => hw (Or.inr h'))⟩
end TwoPoint.Uniform.Fresnel
