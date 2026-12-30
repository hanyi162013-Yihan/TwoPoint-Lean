import TwoPoint.PacketPrice
/-! Constants fixed once for the mixed estimates up to degree 16. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U L ε R : ℝ} {n k : ℕ} {m : Sample B} {W : m.Ω}
  {A S H F : Finset (Fin m.n)} {i : Fin m.n} {T : Operator m.n}
variable {p : Fin m.n → ℕ} {s r u : Fin m.n → ℝ}
variable {δ C : ℝ}
open Plane

def Ready (B b c a δ C : ℝ) :=
  0 < δ ∧ 1 ≤ C ∧ ∀ (m : Sample B) (W : m.Ω) (A : Finset (Fin m.n))
    (T : Operator m.n) (p : Fin m.n → ℕ), (∑ i, p i) = 16 → Joint m W A T b c a →
    ∀ L : ℝ, 0 ≤ L → sumDamping m.law T c ≤ exp (-dampRate B c*L) →
    Control m W A (fun X => (raw m W Aᶜ p X:ℂ)*carrier T X) δ
      (C*exp (-δ*L)) (C*err δ m.N)

theorem ready (B : ℝ) (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) :
    ∃ δ C, Ready B b c a δ C := by
  have ht := speed_pos hb hc ha (dampRate_pos B hc)
  let δ := speed b c a (dampRate B c)/((2^16:ℕ):ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,h⟩ := weighted_control B 16
  refine ⟨δ,C,hd,hC,?_⟩
  intro m W A T p hp hj L hL hs
  have hu : ∑ i ∈ Aᶜ, p i ≤ 16 :=
    (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans_eq hp
  exact h hu hd (mul_div_cancel₀ _ (by positivity)).le hL hj hs (raw_monomial _ _ _ _ _)

def Space (R D ε : ℝ) (s r : Fin n → ℝ) :=
  1 ≤ R ∧ 1 ≤ D ∧ 0 < ε ∧ ε ≤ 1 ∧ 4*((1+2*π)*R)^2 ≤ ε*D^2 ∧
  ∀ i, 1 ≤ s i ∧ s i^2 ≤ R ∧ |r i| ≤ R

theorem Space.bounds (hs : Space R D ε s r) (hu : 1 ≤ U)
    (hf : ∀ i ∈ F, s i^2*U^2 ≤ |r i|) (hp : ∑ i, p i = 16) :
    ∀ i ∈ H ∪ F, 0 < (params H ε s r i).re ∧ 1 ≤ s i ∧ 1 ≤ gainAt F U i ∧
      s i*gainAt F U i ≤ √‖params H ε s r i‖ ∧ p i ≤ 16 ∧
      1 ≤ (dual (params H ε s r i)).re*D^2 := by
  obtain ⟨_,_,he,he',hD,h⟩ := hs
  intro i hi
  obtain ⟨hi₁,hi₂,hi₃⟩ := h i
  let d := if i ∈ H then s i^2 else ε
  have hh := he'.trans (one_le_pow₀ hi₁ (n := 2))
  have hd : ε ≤ d ∧ d ≤ s i^2 := by unfold d; split <;> simp [hh]
  have hv : s i^2*(gainAt F U i)^2 ≤ |r i| ∨ gainAt F U i = 1 ∧ d = s i^2 := by
    by_cases hj : i ∈ F
    · exact Or.inl (by simpa [gainAt,hj] using hf i hj)
    have hk := (mem_union.mp hi).resolve_right hj
    exact Or.inr (by simp [gainAt,hj,d,hk])
  obtain ⟨h₁,h₂,h₃⟩ := param_bounds he hi₃ hi₂ hD d hd.1 hd.2 hv
  exact ⟨h₁,hi₁,gainAt_one F hu i,h₂,(single_le_sum (f := p) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq hp,h₃⟩
end TwoPoint.Uniform.Fresnel
