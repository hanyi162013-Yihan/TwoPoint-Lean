import TwoPoint.UpperRows
/-! The upper estimate in Lemma 2.4 is uniform over the entire real
axis. The descent stops at the first failure of just the upper bound. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.Uniform
variable {B b x v M : ℝ} (s : Sample B)

theorem upper_slice (hb : 0 < b) (hM : 2 ≤ M) (hM' : 4/b^2 ≤ M)
    (hv : 4 ≤ v) (hn : 2 ≤ s.n) (hu : v ≤ 2*s.N) :
    s.μ.real {ω | Delocalized (s.normalized ω) b ∧ M < (s.stieltjes ω x v).im ∧
      (s.stieltjes ω x v).im ≤ 2*M} ≤ 12*err (rowRate B (2*M) 1) v := by
  have hk : ∀ j : Fin s.n, 0 < (keep j).card := by intro j; rw [keep_card]; omega
  let A := fun j => s.badRow x j (hk j) (2*M) 1 v
  have hA (j) : s.μ.real (toMeasurable s.μ (A j)) ≤ 6*err (rowRate B (2*M) 1) v := by
    rw [measureReal_def,measure_toMeasurable]
    exact s.row_error_tail x j (hk j) (by linarith) zero_lt_one (by linarith) (by linarith) hu
  apply (average_rows s.μ s.pos (E := ∅) (fun j => toMeasurable s.μ (A j))
    (fun _ => measurableSet_toMeasurable _ _) (by norm_num : (0:ℝ) < 1/2) hA ?_).trans
  · rw [measureReal_empty]
    exact le_of_eq (by ring)
  rintro ω ⟨hd,h,h'⟩ _
  refine ⟨univ.filter (fun j => 1 < ‖s.diagGreen ω x v j‖),?_,?_⟩
  · rw [one_div,inv_mul_eq_div]
    exact many_diagonal s ω hb hd (by linarith : 0 < v) (hM'.trans_lt h)
  intro j hj
  exact subset_toMeasurable s.μ (A j) ⟨h',row_forced s ω j (hk j) (by linarith)
    (hM.trans_lt h) (mem_filter.mp hj).2⟩

theorem upper_descent (hb : 0 < b) (hM : 2 ≤ M) (hM' : 4/b^2 ≤ M)
    (hv : 4 ≤ v) (hv' : v ≤ s.N) :
    s.μ.real {ω | Delocalized (s.normalized ω) b ∧ M < (s.stieltjes ω x v).im} ≤
    12/(1-exp (-(rowRate B (2*M) 1))) * err (rowRate B (2*M) 1) v := by
  have hv₀ : 0 < v := by linarith
  have hn : 2 ≤ s.n := by exact_mod_cast (by linarith : 2 ≤ s.N)
  obtain ⟨J,hJ,hu⟩ := height_top hv₀ hv'
  let E := fun k => {ω | Delocalized (s.normalized ω) b ∧ M < (s.stieltjes ω x (stepHeight v k)).im}
  have h₀ : E 0 = {ω | Delocalized (s.normalized ω) b ∧ M < (s.stieltjes ω x v).im} :=
    by simp [E,stepHeight]
  rw [← h₀,div_mul_eq_mul_div]
  apply first_failure s.μ E J (by norm_num) (rowRate_pos B (by linarith) zero_lt_one) (by linarith)
  intro k hk
  have hkv := hv₀.trans_le (step_ge hv₀ k)
  apply le_trans _ (upper_slice s (x := x) hb hM hM' (hv.trans (step_ge hv₀ k)) hn
    ((step_mono hv₀ hk).trans hu))
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨⟨hd,hi⟩,hp⟩
  refine ⟨hd,hi,?_⟩
  rcases eq_or_lt_of_le hk with rfl|hlt
  · have hm := (s.stieltjes_max ω x hkv).trans ((div_le_one hkv).mpr hJ)
    linarith
  have hm : (s.stieltjes ω x (stepHeight v (k+1))).im ≤ M :=
    le_of_not_gt fun h => hp (k+1) (by omega) hlt ⟨hd,h⟩
  rw [show stepHeight v (k+1) = 2*stepHeight v k by unfold stepHeight; rw [pow_succ]; ring] at hm
  linarith [(s.stieltjes_double ω x hkv).1]

theorem upper_stieltjes (B : ℝ) :
    ∃ M C c : ℝ, 2 ≤ M ∧ 1 ≤ C ∧ 0 < c ∧
    ∀ (s : Sample B) (x v : ℝ), 4 ≤ v →
    s.μ.real {ω | M < (s.stieltjes ω x v).im} ≤ C*err c v := by
  obtain ⟨b,hb,C,hC,c,hc,h⟩ := TwoPoint.lemma21 B
  let M := max 2 (4/b^2)
  have hM : 2 ≤ M := le_max_left _ _
  let d := rowRate B (2*M) 1
  have hd : 0 < d := rowRate_pos B (by linarith) zero_lt_one
  have hd' : 0 < 1-exp (-d) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hP : 0 < 12/(1-exp (-d)) := by positivity
  have hCp : 0 < C := by linarith
  refine ⟨M,C+12/(1-exp (-d)),min c d,hM,by linarith,by positivity,?_⟩
  intro s x v hv
  have hv' : 0 < v := by linarith
  by_cases hn : v ≤ s.N
  · have hu := upper_descent s (x := x) hb hM (le_max_right _ _) hv hn
    have hg := h s _ _ ⟨rfl,rfl⟩
    rw [zero_add] at hg
    have he : err c s.N ≤ err (min c d) v :=
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hc.le))).trans
        (err_mono (min_le_left _ _) hv'.le)
    rw [add_mul]
    apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add
      (hg.trans (mul_le_mul_of_nonneg_left he hCp.le))
      (hu.trans (mul_le_mul_of_nonneg_left (err_mono (min_le_right _ _) hv'.le) hP.le))))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hw
    exact or_iff_not_imp_left.mpr fun hd => ⟨not_not.mp hd,hw⟩
  have he : {ω | M < (s.stieltjes ω x v).im} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω hω
    exact (not_lt_of_ge (((s.stieltjes_max ω x hv').trans
      ((div_le_one hv').mpr (le_of_not_ge hn))).trans (by linarith : 1 ≤ M))) hω
  rw [he,measureReal_empty]
  exact mul_nonneg (by positivity) (err_pos _ _).le
end TwoPoint.Uniform
