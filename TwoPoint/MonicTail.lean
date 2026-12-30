import TwoPoint.KrylovIteration
/-! An alternative to fixed-direction moments for the needed part
of §6.3. The lower coefficients may be arbitrary deterministic vectors. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint.Uniform
variable {B δ : ℝ} {q : ℕ}

theorem starting_block (m : Sample B) {v : Vec m.n} (hv : ‖v‖ = 1)
    (hd : 0 < δ) (hu : δ ≤ 1/4) (hq : q*δ ≤ 1/4) (hn : 2 ≤ δ*m.N) :
    ∃ (l : ℕ) (J : Finset (Fin m.n)), 0 < l ∧ δ/2*m.N ≤ l ∧
      J.card+q*l ≤ m.n ∧ 1/2 ≤ ‖cut J v‖ := by
  obtain ⟨l,hl,_,he,hf⟩ := light_scale (n := m.n) hd hu hn
  have hm := m.positive
  have h : (4:ℝ)*↑(q*l) ≤ m.N := by
    rw [Nat.cast_mul]
    have h₁ := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) q)
    have h₂ := mul_le_mul_of_nonneg_right hq hm.le
    unfold Sample.N at *
    linarith
  have hc : 4*(q*l) ≤ m.n := by exact_mod_cast h
  obtain ⟨I,hI,hv'⟩ := light_block hv m.pos (show 2*(q*l) ≤ m.n by omega)
  refine ⟨l,Iᶜ,hl,by unfold Sample.N; linarith,by rw [card_compl,Fintype.card_fin]; omega,?_⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [cut_sq]
  have hD : 2*(↑(q*l):ℝ)/m.N ≤ 1/2 := (div_le_iff₀ hm).mpr (by linarith)
  have hT := sum_compl_add_sum I (fun i => (v i)^2)
  rw [unit_mass hv] at hT
  linarith [hv'.trans hD]

theorem monic_tail_at (m : Sample B) {v : Vec m.n} (hv : ‖v‖ = 1)
    (p : ℕ → Vec m.n) (hd : 0 < δ) (hu : δ ≤ 1/4) (hq : q*δ ≤ 1/4)
    (hn : 2 ≤ δ*m.N) :
    m.μ.real {x | ‖monic v p q (m.normalized x)‖ ≤
      (blockRate B*√(δ/2))^q/(4*2^q)} ≤ 16*err (blockRate B*(δ/2)/2^q) m.N := by
  obtain ⟨l,J,hl,hf,hJ,hv'⟩ := starting_block m hv hd hu hq hn
  let a := blockRate B*(δ/2)/2^q
  let g := blockRate B*√(δ/2)
  let R := g^q/(4*2^q)
  have hb := blockRate_pos B
  have hm := m.positive
  have ha : 0 < a := by unfold a; positivity
  have hg : 0 < g := by unfold g; positivity
  have he : 2^q*a*m.N ≤ blockRate B*l := by
    unfold a
    rw [mul_div_cancel₀ _ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left hf hb.le
  by_contra! hh
  let P := fun H => ‖monic v p q H‖ ≤ R
  have ho : stageCost a m.N 0 < m.μ.real {x | P (m.normalized x)} := by
    simpa only [stageCost,pow_zero,one_mul] using hh
  obtain ⟨s⟩ := initial_stage (m := m) (P := P) (v := v) (J := J) p
    (measurableSet_le (monic_continuous m v p q).norm.measurable measurable_const) ho hv'
  obtain ⟨L,I,⟨t⟩⟩ := s.iterate (by norm_num) hl ha (Nat.zero_le q) (by simpa using hJ) he
  apply t.contradiction (stage_pos _ _ _)
  rw [Nat.sub_zero]
  have hc : g ≤ gain B m.N l :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt ((le_div_iff₀ hm).mpr hf)) hb.le
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le hc q)
    (by norm_num : (0:ℝ) ≤ 1/2))
  change 2^q*R < _
  unfold R
  field_simp
  norm_num

theorem monic_tail (B : ℝ) (q : ℕ) :
    ∃ ρ a : ℝ, 0 < ρ ∧ 0 < a ∧ ∀ᶠ N : ℝ in atTop, ∀ m : Sample B, m.N = N →
      ∀ v : Vec m.n, ‖v‖ = 1 → ∀ p : ℕ → Vec m.n,
      m.μ.real {x | ‖monic v p q (m.normalized x)‖ ≤ ρ} ≤ 16*err a N := by
  let δ := 1/(4*(q+1:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  have hb := blockRate_pos B
  have hu : δ ≤ 1/4 := by unfold δ; gcongr; linarith [(Nat.cast_nonneg (α := ℝ) q)]
  have hq : q*δ ≤ 1/4 := by unfold δ; field_simp; linarith
  refine ⟨(blockRate B*√(δ/2))^q/(4*2^q),blockRate B*(δ/2)/2^q,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2/δ)] with N hN
  rintro m rfl v hv p
  exact monic_tail_at m hv p hd hu hq ((div_le_iff₀' hd).mp hN)
end TwoPoint.Uniform
