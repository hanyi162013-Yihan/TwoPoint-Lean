import TwoPoint.DelocalizationCost

/-! A union bound over the coordinate supports at fixed resolution. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint.Sample
variable {B K δ η b : ℝ} (s : Sample B)

def weakSupport (K δ η b : ℝ) (S : Finset (Fin s.n)) : Set s.Ω :=
  {ω | (∀ x, ‖s.normalized ω x‖ ≤ K*‖x‖) ∧
    ∃ (v : Vec s.n) (a : ℝ), ‖v‖ = 1 ∧ |a| ≤ K ∧ s.normalized ω v = a • v ∧
      dispersed v δ η ∧ ‖cut Sᶜ v‖ ≤ b}

theorem weak_support (hK : 0 < K) (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (he : 0 < η) (hb : 0 < b) (hb' : b ≤ 1/2) (hb'' : 3*b ≤ η/2)
    (hn : reserveStart B δ ((6*K+1)*b) ≤ s.N)
    (N : Finset ℝ) (hN : ∀ z : ℝ, |z| ≤ K → ∃ r ∈ N, |z-r| < b) (S : Finset (Fin s.n)) :
    s.μ.real (s.weakSupport K δ η b S) ≤
      (1+2/b)^S.card * (N.card*(exp s.N*
        (diffuseMoment B (reserveMass δ (η/2))*((6*K+1)*b))^(s.n-reserveSize δ s.N))) := by
  classical
  obtain ⟨T,hT,ht⟩ := sparse_net S hb hb'
  let Y := T.filter fun y => dispersed y.val δ (η/2)
  let t := (6*K+1)*b
  let A := fun (y : Sparse S) (r : ℝ) => {ω | ‖s.normalized ω y.val-r • y.val‖ ≤ t}
  have ht' : 0 < t := by unfold t; positivity
  let p := exp s.N*(diffuseMoment B (reserveMass δ (η/2))*t)^(s.n-reserveSize δ s.N)
  have hp : 0 ≤ p := by
    have := diffuseMoment_pos B (reserveMass δ (η/2))
    unfold p; positivity
  have hA : ∀ y ∈ Y, s.μ.real (⋃ r ∈ N, A y r) ≤ N.card*p := by
    intro y hy
    exact finite_event_bound N (A y) (fun r _ => dispersed_probability s hd hd'
      (by positivity : 0 < η/2) ht' hn y.property.1 (mem_filter.mp hy).2 (r • y.val))
  have hsub : s.weakSupport K δ η b S ⊆ ⋃ y ∈ Y, ⋃ r ∈ N, A y r := by
    rintro ω ⟨ho,v,a,hv,ha,heq,hs,hvS⟩
    obtain ⟨y,hy,hvy⟩ := ht v hv hvS
    obtain ⟨r,hr,har⟩ := hN a ha
    exact Set.mem_iUnion₂.mpr ⟨y,mem_filter.mpr ⟨hy,approx_dispersed hs hb'' hvy⟩,
      Set.mem_iUnion₂.mpr ⟨r,hr,approx_eigenvector hK ho ha heq y.property.1 hvy har.le⟩⟩
  have hy : (Y.card:ℝ) ≤ (1+2/b)^S.card :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans hT
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  exact (finite_event_bound Y (fun y => ⋃ r ∈ N, A y r) hA).trans
    (mul_le_mul_of_nonneg_right hy (by positivity))

def weakEvent (K δ η b : ℝ) :=
  ⋃ S ∈ powersetCard (7*s.n/8) (univ : Finset (Fin s.n)), s.weakSupport K δ η b S

theorem weak_event (hK : 0 < K) (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (he : 0 < η) (hb : 0 < b) (hb' : b ≤ 1/2) (hb'' : 3*b ≤ η/2)
    (hn : reserveStart B δ ((6*K+1)*b) ≤ s.N)
    (N : Finset ℝ) (hN : ∀ z : ℝ, |z| ≤ K → ∃ r ∈ N, |z-r| < b)
    (hc : ∀ n j k : ℕ, 8*j ≤ 7*n → 15*n ≤ 16*k →
      (2:ℝ)^n*(1+2/b)^j*exp n*(diffuseMoment B (reserveMass δ (η/2))*((6*K+1)*b))^k ≤
        err 1 n) :
    s.μ.real (s.weakEvent K δ η b) ≤ N.card*err 1 s.N := by
  let j := 7*s.n/8
  let k := s.n-reserveSize δ s.N
  let L := powersetCard j (univ : Finset (Fin s.n))
  let D := diffuseMoment B (reserveMass δ (η/2))
  have hD : 0 < D := diffuseMoment_pos _ _
  let p := (1+2/b)^j * (N.card*(exp s.N*(D*((6*K+1)*b))^k))
  have hp : 0 ≤ p := by unfold p; positivity
  have hA : ∀ S ∈ L, s.μ.real (s.weakSupport K δ η b S) ≤ p := by
    intro S hS
    have h := s.weak_support hK hd hd' he hb hb' hb'' hn N hN S
    rw [(mem_powersetCard.mp hS).2] at h
    exact h
  have hL : (L.card:ℝ) ≤ 2^s.n := by
    unfold L
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_le_two_pow s.n j
  have hk : 15*s.n ≤ 16*k := (reserveSize_bounds s.pos hd hd' (max_le_iff.mp hn).1).2.2
  apply ((finite_event_bound L _ hA).trans (mul_le_mul_of_nonneg_right hL hp)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hc s.n j k (by unfold j; omega) hk)
    (Nat.cast_nonneg N.card))
  exact le_of_eq (by unfold p D Sample.N; ring)
end TwoPoint.Sample
