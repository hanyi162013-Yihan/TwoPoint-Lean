import TwoPoint.Model

/-! §3.2. Weighted decoupling on a product space. The random variables
X and Y give complementary coordinate blocks. Their laws need not agree.
The matrix R includes the factor 2π and the Fourier coefficients. -/
noncomputable section
open MeasureTheory Real Filter
open scoped RealInnerProductSpace ComplexConjugate
namespace TwoPoint

def wave (r : ℝ) := Complex.exp ((r:ℂ)*Complex.I)

theorem wave_sub (x y : ℝ) : wave x * conj (wave y) = wave (x-y) := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [add_mul,sub_eq_add_neg]

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave,add_mul,Complex.exp_add]

theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem integral_cs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x*g x ∂μ‖^2 ≤ (∫ x, ‖f x‖^2 ∂μ)*(∫ x, ‖g x‖^2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x => ‖f x‖) (g := fun x => ‖g x‖)
    (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ => norm_nonneg _) (by simpa using hf.norm) (by simpa using hg.norm)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at h
  have h' := norm_integral_le_integral_norm (μ := μ) (fun x => f x * g x)
  simp only [norm_mul] at h'
  apply (pow_le_pow_left₀ (norm_nonneg _) (h'.trans h) 2).trans
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

theorem copy_identity {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    (g : Ω → ℂ) :
    ((‖∫ y, g y ∂ν‖^2 : ℝ) : ℂ) = ∫ z, g z.1 * conj (g z.2) ∂ν.prod ν := by
  rw [integral_prod_mul g (fun y => conj (g y)), integral_conj,
    Complex.sq_norm, Complex.mul_conj]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def phase (R : E →ₗ[ℝ] E) (x : E) := ⟪x,R x⟫

theorem phase_diff (R : E →ₗ[ℝ] E) (hs : ∀ x y, ⟪x,R y⟫ = ⟪R x,y⟫)
    (x y z : E) :
    phase R (x+y)-phase R (x+z) =
      phase R y-phase R z + 2*⟪x,R (y-z)⟫ := by
  simp only [phase,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_right]
  rw [real_inner_comm (R x) y,real_inner_comm (R x) z]
  linarith [hs x y,hs x z]

def tilted (R : E →ₗ[ℝ] E) (u : X → E) (v : Y → E) (B : Y → ℂ)
    (x : X) (y : Y) := B y * wave (phase R (u x + v y))

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem tilted_product (R : E →ₗ[ℝ] E) (hs : ∀ x y, ⟪x,R y⟫ = ⟪R x,y⟫)
    (u : X → E) (v : Y → E) (B : Y → ℂ) (x : X) (y z : Y) :
    tilted R u v B x y * conj (tilted R u v B x z) =
      (B y * conj (B z) * wave (phase R (v y)-phase R (v z))) *
        wave (2*⟪u x,R (v y-v z)⟫) := by
  unfold tilted
  rw [map_mul,mul_mul_mul_comm,wave_sub,phase_diff R hs,wave_add,← mul_assoc]

theorem weighted_decoupling (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R : E →ₗ[ℝ] E) (hs : ∀ x y, ⟪x,R y⟫ = ⟪R x,y⟫)
    (u : X → E) (v : Y → E) (A : X → ℂ) (B : Y → ℂ)
    (ha : MemLp A 2 μ) (hb : MemLp (fun x => ∫ y, tilted R u v B x y ∂ν) 2 μ)
    (hint : Integrable (fun w : X × (Y × Y) =>
      tilted R u v B w.1 w.2.1 * conj (tilted R u v B w.1 w.2.2)) (μ.prod (ν.prod ν))) :
    ‖∫ x, A x*(∫ y, tilted R u v B x y ∂ν) ∂μ‖^2 ≤
      (∫ x, ‖A x‖^2 ∂μ) *
        ∫ z, ‖B z.1‖*‖B z.2‖*
          ‖∫ x, wave (2*⟪u x,R (v z.1-v z.2)⟫) ∂μ‖ ∂ν.prod ν := by
  apply (integral_cs ha hb).trans
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun _ => sq_nonneg _)
  let f := tilted R u v B
  have he :
      ((∫ x, ‖∫ y, f x y ∂ν‖^2 ∂μ : ℝ) : ℂ) =
        ∫ z, ∫ x, f x z.1 * conj (f x z.2) ∂μ ∂ν.prod ν := by
    rw [← integral_complex_ofReal]
    simp_rw [copy_identity ν]
    exact integral_integral_swap (f := fun x (z : Y × Y) => f x z.1 * conj (f x z.2)) hint
  have hh := congrArg norm he
  rw [Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hh
  rw [hh]
  apply (norm_integral_le_integral_norm _).trans
  unfold f
  simp_rw [tilted_product R hs, integral_const_mul, norm_mul, wave_norm,Complex.norm_conj,
    mul_one]
  exact le_rfl
end

/-- Step 3 of Lemma 3.3. A fourth moment for the tilt leads to the
3/8 power after taking the square root of the decoupling estimate. -/
theorem fourth_moment_tilt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {p C F : ℝ} (hf : MemLp f (ENNReal.ofReal 4) μ)
    (hg : MemLp g (ENNReal.ofReal (4/3)) μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g)
    (hc : 0 ≤ C) (hF : 0 ≤ F)
    (h : p^2 ≤ C * ∫ x, f x*g x ∂μ)
    (hf4 : (∫ x, (f x)^(4:ℝ) ∂μ)^(1/4 : ℝ) ≤ C)
    (hg4 : (∫ x, (g x)^(4/3:ℝ) ∂μ) ≤ F) : p ≤ C*F^(3/8:ℝ) := by
  have hpq : (4:ℝ).HolderConjugate (4/3) := by rw [Real.holderConjugate_iff]; norm_num
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf0 hg0 hf hg
  have hgn : 0 ≤ ∫ x, (g x)^(4/3:ℝ) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hg0] with x hx
    exact Real.rpow_nonneg hx _
  have hle := h.trans (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul hf4
    (Real.rpow_le_rpow hgn hg4 (by norm_num)) (Real.rpow_nonneg hgn _) hc)) hc)
  have hsq : p^2 ≤ (C*F^(3/8:ℝ))^2 := by
    rw [mul_pow,← Real.rpow_mul_natCast hF, sq C, mul_assoc]
    norm_num at hle ⊢
    exact hle
  nlinarith [show 0 ≤ C*F^(3/8:ℝ) by positivity]

end TwoPoint
