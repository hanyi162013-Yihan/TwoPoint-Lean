import TwoPoint.FixedLevels
import TwoPoint.Geometry
/-! A deterministic test of a unit direction in the actual dimension
of a solution span. All possible orientations are included. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint.Uniform.Many
variable {n r : ℕ} {B δ η K M γ a b t L W : ℝ}

def Trial (s : Sample B) (x : s.Ω) (w : Vec s.n) (r : ℕ) (K M δ η : ℝ) (v : Vec s.n) :=
  ‖s.op x‖ ≤ K*√s.N ∧ ‖v‖ = 1 ∧ ∃ D : Submodule ℝ (Vec s.n),
    Module.finrank ℝ D = r ∧ v ∈ D ∧ MapControl (s.normalized x) w D M ∧
    ∀ z ∈ D, ‖z‖ = 1 → dispersed z δ η

namespace Plan
variable (P : Plan r B δ η K M γ) (s : Sample B)
  (A : (I : Finset (Fin s.n)) → Finset (Vec I.card))

def hit (w : Vec s.n) (t : ℝ) (A : (I : Finset (Fin s.n)) → Finset (Vec I.card)) :=
  {x : s.Ω | err P.b s.N ≤ t ∧ t ≤ 1 ∧ ∃ v, Trial s x w r K M δ η v ∧
    ∃ I : Finset (Fin s.n), γ*s.N ≤ I.card ∧ (A I).card ≤ (codeBase r/t*P.a)^I.card ∧
    ∃ z ∈ A I, ‖TwoPoint.cut I v-z‖ ≤ 3*(t/factor r)}

theorem hit_bound (h : P.Ready s) {w : Vec s.n} (hw : ‖w‖ = 1) (hr : 0 < r) (t : ℝ) :
    s.μ.real (P.hit s w t A) ≤ cost r M * err 11 s.N := by
  rcases (P.hit s w t A).eq_empty_or_nonempty with he|⟨x,ht,hu,_⟩
  · rw [he,measureReal_empty]
    have := P.hM
    have := err_pos 11 s.N
    unfold cost
    positivity
  let j : Fin r := ⟨0,hr⟩
  apply le_trans _ (P.allLevels_bound s t A h hw ht hu j)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨_,_,v,⟨ho,hv,L,hL,hl,hm,hs⟩,I,hI,hA,hg⟩
  obtain ⟨e,he⟩ := first_basis hl hv hL hr
  have hV := basis_isFrame e
  obtain ⟨D,hD,hd⟩ := P.select_block h hr hV (basis_spread e P.he hs)
  rcases level_dichotomy (ν := s.law) s.pos hr P.hL P.hb₂
      (width_large r P.hK P.hM) hV hd with hsmall|⟨i,hi,ht,hlarge⟩
  · refine Set.mem_iUnion.mpr ⟨(D,I,0),Or.inr ⟨hI,hA,ho,basisRows e,
      ⟨hV,hsmall,?_⟩,frame_equation e hm⟩⟩
    dsimp only [j]
    rwa [he]
  · exact Set.mem_iUnion.mpr ⟨(D,∅,⟨i,by omega⟩),Or.inl
      ⟨hD,ht,ho,basisRows e,hlarge,frame_equation e hm⟩⟩

theorem mass_hit {w : Vec s.n} {x : s.Ω} {v : Vec s.n}
    (ht : err P.b s.N ≤ P.a) (hv : Trial s x w r K M δ η v)
    (hh : x ∉ P.hit s w P.a (fun _ => {0}))
    (I : Finset (Fin s.n)) (hI : γ*s.N ≤ I.card) : P.a/factor r ≤ ‖TwoPoint.cut I v‖ := by
  by_contra! h
  apply hh
  refine ⟨ht,P.small,v,hv,I,hI,?_,0,mem_singleton_self _,?_⟩
  · rw [card_singleton,Nat.cast_one,div_mul_cancel₀ _ P.ha.ne']
    exact one_le_pow₀ (code_one _)
  rw [sub_zero]
  linarith [norm_nonneg (TwoPoint.cut I v)]
end Plan
end TwoPoint.Uniform.Many
