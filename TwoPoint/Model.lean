import Mathlib

/-!
# Wigner matrices and the six estimates in §1

The coordinates used here are √n times the paper's eigenvalues and shifts.
Thus the gap threshold is ε/n, and the bulk ends at (2-κ)n. We use a
product probability space with one coordinate per ordered pair, reading
only the upper triangle. No measurability of a selected eigenbasis is
needed in the outer-probability union bounds.
-/

noncomputable section
open MeasureTheory Set
namespace TwoPoint

structure EntryLaw (B : ℝ) where
  μ : Measure ℝ
  probability : IsProbabilityMeasure μ
  integrable : Integrable (fun x : ℝ => x) μ
  centered : (∫ x : ℝ, x ∂μ) = 0
  variance : (∫ x : ℝ, x^2 ∂μ) = 1
  moments : ∀ p : ℝ, 1 ≤ p → Integrable (fun x : ℝ => |x| ^ p) μ ∧
    (∫ x : ℝ, |x| ^ p ∂μ) ^ (1 / p) ≤ B * Real.sqrt p

attribute [instance] EntryLaw.probability

structure Sample (B : ℝ) where
  n : ℕ
  pos : 0 < n
  law : EntryLaw B

variable {B : ℝ}

namespace Sample
variable (s : Sample B)
abbrev N : ℝ := s.n
theorem one : 1 ≤ s.N := by exact_mod_cast s.pos
theorem positive : 0 < s.N := lt_of_lt_of_le zero_lt_one s.one

abbrev Ω := (Fin s.n × Fin s.n) → ℝ
def μ : Measure s.Ω := Measure.pi (fun _ : Fin s.n × Fin s.n => s.law.μ)
instance : IsProbabilityMeasure s.μ := by unfold μ; infer_instance

def matrix (ω : s.Ω) : Matrix (Fin s.n) (Fin s.n) ℝ :=
  Matrix.of fun i j => ω (min i j, max i j)

theorem hermitian (ω : s.Ω) : (s.matrix ω).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [matrix, min_comm, max_comm]

def eig (ω : s.Ω) (i : Fin s.n) : ℝ :=
  Real.sqrt s.N * (s.hermitian ω).eigenvalues i

def hit (x t : ℝ) : Set s.Ω := {ω | ∃ i, |s.eig ω i - x| ≤ t}

def pair (x y t u : ℝ) : Set s.Ω := s.hit x t ∩ s.hit y u

def outside (K : ℝ) : Set s.Ω := {ω | ∃ i, K * s.N < |s.eig ω i|}

def closeEig (ε : ℝ) : Set s.Ω :=
  {ω | ∃ i j, i ≠ j ∧ |s.eig ω i - s.eig ω j| ≤ ε / s.N}

/-- A minimum over all pairs detects the same gaps as consecutive
values on an interval. Distinct indices retain multiplicities. -/
def gap (J : Set ℝ) (ε : ℝ) : Set s.Ω :=
  {ω | ∃ i j, i ≠ j ∧ |s.eig ω i| ∈ J ∧ |s.eig ω j| ∈ J ∧
    abs (|s.eig ω i| - |s.eig ω j|) ≤ ε / s.N}

def repeated : Set s.Ω := {ω | ∃ i j, i ≠ j ∧ |s.eig ω i| = |s.eig ω j|}

theorem gap_zero : s.gap univ 0 = s.repeated := by
  ext ω
  simp [gap, repeated, sub_eq_zero]

def affine (R Δ a D ε : ℝ) : Set s.Ω :=
  {ω | ∃ i j, |s.eig ω i| ≤ R ∧ |s.eig ω j| ≤ R ∧
    Δ ≤ |s.eig ω i - s.eig ω j| ∧ |s.eig ω i + a * s.eig ω j - D| ≤ ε / s.N}

theorem hit_mono {x t u : ℝ} (htu : t ≤ u) : s.hit x t ⊆ s.hit x u :=
  fun _ ⟨i, hi⟩ => ⟨i, hi.trans htu⟩
end Sample

def sep (x y : ℝ) := min 1 |x - y|
def err (c n : ℝ) := Real.exp (-c * n)
theorem err_pos (c n : ℝ) : 0 < err c n := Real.exp_pos _
theorem err_mono {c d n : ℝ} (hd : d ≤ c) (hn : 0 ≤ n) : err c n ≤ err d n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) hn)

/-- A uniform upper bound for a family of (probability, main term) pairs.
The law and the dimension are quantified *after* both constants. -/
def Bound (B : ℝ) (Q : Sample B → ℝ → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ s p x, Q s p x → p ≤ C * (x + err c s.N)

def One (B K : ℝ) (k : ℕ) := Bound B fun s p x =>
  ∃ a t : ℝ, |a| ≤ K*s.N ∧ 0 ≤ t ∧ p = s.μ.real (s.hit a t) ∧ x = s.N^k * t

def ProductBound (B K : ℝ) (k l : ℕ) := Bound B fun s p z =>
  ∃ x y t u : ℝ, |x| ≤ K*s.N ∧ |y| ≤ K*s.N ∧ x ≠ y ∧ 0 ≤ t ∧ 0 ≤ u ∧
    p = s.μ.real (s.pair x y t u) ∧ z = s.N^k * (sep x y)⁻¹^l * t * u

def Separated (B K Δ : ℝ) := Bound B fun s p z =>
  ∃ x y t u : ℝ, |x| ≤ K*s.N ∧ |y| ≤ K*s.N ∧ Δ ≤ |x-y| ∧ 0 ≤ t ∧ 0 ≤ u ∧
    p = s.μ.real (s.pair x y t u) ∧ z = t * u

def AffineBound (B K Δ A : ℝ) := Bound B fun s p z =>
  ∃ a D : ℝ, |a| ≤ A ∧ 0 ≤ z ∧ p = s.μ.real (s.affine (K*s.N) Δ a D z)

def LikeBound (B : ℝ) := Bound B fun s p ε =>
  0 ≤ ε ∧ p = s.μ.real (s.closeEig ε)

def NormBound (B K : ℝ) := Bound B fun s p x =>
  p = s.μ.real (s.outside K) ∧ x = 0

def StartOne (B K : ℝ) := Bound B fun s p x =>
  ∃ a t : ℝ, |a| ≤ K*s.N ∧ 0 ≤ t ∧ t ≤ 1 ∧
    p = s.μ.real (s.hit a t) ∧ x = s.N^(4/3 : ℝ) * t^(8/15 : ℝ)

def StartTwo (B K : ℝ) := Bound B fun s p z =>
  ∃ x y t : ℝ, |x| ≤ K*s.N ∧ |y| ≤ K*s.N ∧ x ≠ y ∧ 0 ≤ t ∧ t ≤ 1 ∧
    p = s.μ.real (s.pair x y t t) ∧
    z = s.N^(8/3 : ℝ) * (sep x y)⁻¹^2 * t^(16/15 : ℝ)

def BulkGap (B K a : ℝ) := Bound B fun s p ε =>
  0 ≤ ε ∧ p = s.μ.real (s.gap (Icc a (K*s.N)) ε)

def FullGap (B : ℝ) := Bound B fun s p x =>
  ∃ ε : ℝ, 0 ≤ ε ∧ p = s.μ.real (s.gap univ ε) ∧
    x = s.N^(18/5 : ℝ) * ε^(4/285 : ℝ)

def Simplicity (B : ℝ) := Bound B fun s p x => p = s.μ.real s.repeated ∧ x = 0

/-- Numbered statements with the explicit losses from §7. -/
def Proposition11 (B : ℝ) :=
  (∀ κ : ℝ, 0 < κ → κ < 2 → One B (2-κ) 0) ∧ (∀ K : ℝ, 0 < K → One B K 38)
def Theorem12 (B : ℝ) := ∀ κ : ℝ, 0 < κ → κ < 2 → ProductBound B (2-κ) 0 36
def Corollary13 (B : ℝ) := ∀ κ Δ : ℝ, 0 < κ → κ < 2 → 0 < Δ → Separated B (2-κ) Δ
def Theorem14 (B : ℝ) := ∀ K : ℝ, 0 < K → ProductBound B K 74 74
def Corollary15 (B : ℝ) :=
  (∀ κ a : ℝ, 0 < κ → κ < 2 → 0 < a → BulkGap B (2-κ) a) ∧ FullGap B ∧ Simplicity B
def Corollary16 (B : ℝ) := ∀ κ Δ A : ℝ, 0 < κ → κ < 2 → 0 < Δ → 0 ≤ A →
  AffineBound B (2-κ) Δ A

end TwoPoint
