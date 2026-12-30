import TwoPoint.TwoSidedRows
/-! Schur solutions in spacing units. These identities use both block
equations without dividing by any difference of spectral parameters. -/
noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {n : ℕ} {N b a q η : ℝ} {B : ℝ}

def response (N : ℝ) (T : Vec n →ₗ[ℝ] Vec n) (z : ℝ) (v : Vec n) :=
  z • v - √N • T v

def scaledCut (k : Fin n) (u : Vec n) := (√(n:ℝ)*u k)⁻¹ • cut (keep k) u

theorem eligible_ne (hN : 0 < N) (hb : 0 < b) (he : eligible N b q) : q ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by positivity) he.1)

theorem gram_diagonal (k : Fin n) (u : Vec n) (hu : ‖u‖ = 1) (hk : u k ≠ 0) :
    ‖scaledCut k u‖^2 = ((n:ℝ)*(u k)^2)⁻¹ - 1/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Fin.pos k)
  have h := keep_energy k u
  rw [hu,one_pow] at h
  rw [scaledCut,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,mul_pow,sq_sqrt hn.le,
    show ‖cut (keep k) u‖^2 = 1-(u k)^2 by linarith]
  field_simp

theorem gram_off (k : Fin n) (u v : Vec n) (hu : u k ≠ 0) (hv : v k ≠ 0)
    (ho : ⟪u,v⟫ = 0) : ⟪scaledCut k u,scaledCut k v⟫ = -1/(n:ℝ) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Fin.pos k)
  have hs := sqrt_pos.mpr hn
  have h := cut_inner k u v
  rw [scaledCut,scaledCut,real_inner_smul_left,real_inner_smul_right,
    show ⟪cut (keep k) u,cut (keep k) v⟫ = -(u k*v k) by linarith]
  field_simp
  nlinarith [sq_sqrt hn.le]

theorem root_norm (k : Fin n) (u : Vec n) (hu : ‖u‖ = 1)
    (hn : 1024 ≤ (n:ℝ)) (hb : 0 < b) (he : eligible n b (u k)) :
    1/8 ≤ ‖scaledCut k u‖ ∧ ‖scaledCut k u‖ ≤ b⁻¹ := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hs := sqrt_pos.mpr hn'
  have hk := eligible_ne hn' hb he
  have h₁ : b ≤ √(n:ℝ)*|u k| := by
    rw [mul_comm]
    exact (div_le_iff₀ hs).mp he.1
  have h₂ : √(n:ℝ)*|u k| ≤ 4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hs).mp he.2
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [gram_diagonal k u hu hk]
    have hle := pow_le_pow_left₀ (by positivity) h₂ 2
    rw [mul_pow,sq_sqrt hn'.le,sq_abs] at hle
    have hlow := (inv_le_inv₀ (by norm_num) (by positivity)).mpr hle
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1024) hn]
  rw [scaledCut,norm_smul,Real.norm_eq_abs,abs_inv,abs_mul,abs_of_pos hs]
  apply (mul_le_of_le_one_right (by positivity) ((cut_le _ _).trans hu.le)).trans
  exact (inv_le_inv₀ (hb.trans_le h₁) hb).mpr h₁

theorem schur_block {T : Vec n →ₗ[ℝ] Vec n} {X p : Vec n}
    (hN : 0 < N) (hq : q ≠ 0)
    (h₁ : T p + q • X = η • p) (h₂ : ⟪X,p⟫+a*q = η*q) :
    let u := (√N*q)⁻¹ • p
    response N T (√N*η) u = X ∧ ⟪X,u⟫ = (√N*η-√N*a)/N := by
  have hs := sqrt_pos.mpr hN
  have hq' : √N*q ≠ 0 := mul_ne_zero hs.ne' hq
  dsimp only
  constructor
  · rw [response,map_smul,mul_smul,smul_comm η (√N*q)⁻¹,← h₁,smul_add,
      smul_add,add_sub_cancel_left,smul_smul (√N*q)⁻¹,smul_smul,
      show √N*((√N*q)⁻¹*q) = 1 by field_simp,one_smul]
  rw [real_inner_smul_right,show ⟪X,p⟫ = (η-a)*q by linarith]
  field_simp
  rw [sq_sqrt hN.le]
  ring

theorem deleted_root (s : Sample B) (k : Fin s.n) (hk : 0 < (keep k).card)
    (ω : s.Ω) (i : Fin s.n) (h : s.basis ω i k ≠ 0) :
    let u := scaledCut k (s.basis ω i)
    response s.N ((s.blockSample hk).op (s.deletion k ω).1).toLinearMap (s.eig ω i) u =
      column (s.deletion k ω).2 ∧
    ⟪column (s.deletion k ω).2,u⟫ = (s.eig ω i-√s.N*ω (k,k))/s.N :=
  schur_block (T := ((s.blockSample hk).op (s.deletion k ω).1).toLinearMap) s.positive h (s.deleted_basis k hk ω i) (s.deleted_bottom k ω i)
end TwoPoint.Uniform
