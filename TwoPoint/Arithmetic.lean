import TwoPoint.Torus
import TwoPoint.Krylov

/-! §3.1 and §13. The exact regularity and delocalization events.
Theorems 3.1 and Lemma 2.1 are declared here as propositions, without
assuming their truth. A line is represented by repeating its generator. -/
noncomputable section
open Real Finset Submodule MeasureTheory
namespace TwoPoint

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure Tolerances where
  μ : ℝ
  ρ : ℝ
  γ : ℝ
  α : ℝ
  b : ℝ
  positive : 0 < μ ∧ 0 < ρ ∧ 0 < γ ∧ 0 < α ∧ 0 < b

def partNorm {n : ℕ} (I : Finset (Fin n)) (v : Vec n) : ℝ :=
  √(∑ i ∈ I, (v i)^2)

def Regular {n : ℕ} (p : Tolerances) (L : Submodule ℝ (Vec n)) :=
  ∀ v ∈ L, ‖v‖ = 1 → ∀ I : Finset (Fin n), ((Iᶜ).card : ℝ) ≤ 2*p.μ*n →
    p.ρ ≤ partNorm I v ∧ ∀ u : ℝ, 0 < u → u ≤ exp (p.b*n) →
      min (p.γ*u) (p.α*√(n:ℝ)) ≤ √(∑ i ∈ I, tor (u*v i/partNorm I v)^2)

variable {B : ℝ}
def Sample.normalized (s : Sample B) (ω : s.Ω) : Vec s.n →ₗ[ℝ] Vec s.n :=
  (√s.N)⁻¹ • (s.matrix ω).toEuclideanLin

def Solution {n : ℕ} (H : Vec n →ₗ[ℝ] Vec n) (w v : Vec n) (K : ℝ) :=
  ‖v‖ = 1 ∧ ∃ a b : ℝ, |a| ≤ K ∧ H v = a • v + b • w

def GoodSpans {n : ℕ} (p : Tolerances) (H : Vec n →ₗ[ℝ] Vec n) (w : Vec n) (K : ℝ) :=
  ∀ u v, Solution H w u K → Solution H w v K →
    Regular p (span ℝ ({u,v} : Set (Vec n)))

def Theorem31 (B K : ℝ) := ∃ p : Tolerances, Bound B fun s q z =>
  ∃ w : Vec s.n, ‖w‖ = 1 ∧
    q = s.μ.real {ω | ¬ GoodSpans p (s.normalized ω) w K} ∧ z = 0

def Delocalized {n : ℕ} (H : Vec n →ₗ[ℝ] Vec n) (b : ℝ) :=
  ∀ v : Vec n, ‖v‖ = 1 → ∀ a : ℝ, H v = a • v →
    7*n ≤ 8*(univ.filter (fun i => b/√(n:ℝ) ≤ |v i|)).card

def Lemma21 (B : ℝ) := ∃ b : ℝ, 0 < b ∧ Bound B fun s q z =>
  q = s.μ.real {ω | ¬ Delocalized (s.normalized ω) b} ∧ z = 0

theorem eigen_regular {n : ℕ} {H : Vec n →ₗ[ℝ] Vec n} {p : Tolerances}
    {w u v : Vec n} {a b K : ℝ} (h : GoodSpans p H w K)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ha : |a| ≤ K) (hb : |b| ≤ K)
    (h₁ : H u = a • u) (h₂ : H v = b • v) :
    Regular p (span ℝ ({u,v} : Set (Vec n))) :=
  h u v ⟨hu,a,0,ha,by simpa using h₁⟩ ⟨hv,b,0,hb,by simpa using h₂⟩

theorem normalized_solution {n : ℕ} {H : Vec n →ₗ[ℝ] Vec n}
    {z v : Vec n} {s K c : ℝ} (hv : v ≠ 0) (hz : z ≠ 0)
    (hs : |s| ≤ K) (he : H v = s • v + c • z) :
    Solution H (‖z‖⁻¹ • z) (‖v‖⁻¹ • v) K := by
  refine ⟨by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)],s,‖v‖⁻¹*c*‖z‖,hs,?_⟩
  rw [map_smul,he,smul_add,smul_comm (‖v‖⁻¹) s,smul_smul,smul_smul,smul_smul,
    mul_assoc (‖v‖⁻¹*c),mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),mul_one]

/-- No small-scale lattice violation can occur on coordinates that
still carry mass ρ and on which all normalized entries are ≤ 1/2. -/
theorem small_scale {ι : Type*} (I J : Finset ι) (hs : J ⊆ I)
    {z : ι → ℝ} {u ρ : ℝ} (_hu : 0 ≤ u) (_hr : 0 ≤ ρ)
    (hm : ρ^2 ≤ ∑ i ∈ J, z i ^ 2) (h : ∀ i ∈ J, |u*z i| ≤ 1/2) :
    ρ*u ≤ √(∑ i ∈ I, tor (u*z i)^2) := by
  apply Real.le_sqrt_of_sq_le
  calc
    _ = u^2*ρ^2 := by ring
    _ ≤ u^2*∑ i ∈ J, z i^2 := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ = ∑ i ∈ J, tor (u*z i)^2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [tor_small (h i hi),sq_abs,mul_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

/-- Normalize the approximating lattice point after a violation of (9.2).
The proof works for any approximant, independently of the lattice. -/
theorem normalize_approximation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z p : E} {u R δ : ℝ} (hz : ‖z‖ = 1) (hR : 0 < R) (hu : R ≤ u)
    (hu' : u ≤ 2*R) (hd : δ ≤ u/10) (h : ‖u • z - p‖ ≤ δ) :
    0 < ‖p‖ ∧ ‖p‖ ≤ 3*R ∧ ‖z - ‖p‖⁻¹ • p‖ ≤ 2*δ/R := by
  have h0 := hR.trans_le hu
  have ha := (abs_norm_sub_norm_le (u • z) p).trans h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h0,hz,mul_one,abs_le] at ha
  have hp : 0 < ‖p‖ := by linarith
  refine ⟨hp,by linarith,?_⟩
  have h₁ : ‖p - u • (‖p‖⁻¹ • p)‖ ≤ δ := by
    rw [smul_smul,show p - (u*‖p‖⁻¹) • p = (1-u*‖p‖⁻¹) • p by module,
      norm_smul,Real.norm_eq_abs,show |1-u*‖p‖⁻¹| * ‖p‖ = |(1-u*‖p‖⁻¹)*‖p‖| by
        rw [abs_mul,abs_of_pos hp], sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (u • z) p (u • (‖p‖⁻¹ • p))
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos h0] at h₂
  rw [le_div_iff₀ hR]
  nlinarith [norm_nonneg (z - ‖p‖⁻¹ • p)]

end TwoPoint
