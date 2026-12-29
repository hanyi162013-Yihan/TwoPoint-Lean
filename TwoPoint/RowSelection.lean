import TwoPoint.DirectionRows

/-! Simultaneous choice of d rows. Each direction only uses the rows
reserved for its nearest net point. In particular the mesh is independent
of the number of net points. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n r d : ℕ} {δ η K M m N : ℝ}

theorem reserve_groups {ι : Type*} (J : Finset ι)
    (hM : 1 ≤ M) (hJ : (J.card:ℝ) ≤ M) (hd : 2*M ≤ d)
    (T : Finset (Fin n)) (hT : d ≤ T.card) (R : ι → Finset (Fin n))
    (hr : ∀ i, d ≤ (R i).card) (hs : ∀ i, R i ⊆ T) :
    ∃ D ⊆ T, D.card = d ∧ ∀ i ∈ J, ∃ S ⊆ D, S ⊆ R i ∧ (d:ℝ)/(2*M) ≤ S.card := by
  let k := ⌊(d:ℝ)/M⌋₊
  have hp : 0 < M := by linarith
  have hu : (k:ℝ) ≤ d/M := Nat.floor_le (by positivity)
  have hk : k ≤ d := by exact_mod_cast hu.trans (div_le_self (by positivity) hM)
  have hl : (d:ℝ)/(2*M) ≤ k := by
    have h₁ : 2 ≤ (d:ℝ)/M := (le_div_iff₀ hp).mpr hd
    rw [show (d:ℝ)/(2*M) = d/M/2 by ring]
    linarith [show (d:ℝ)/M < (k:ℝ)+1 from Nat.lt_floor_add_one _]
  choose S hS hc using fun i => exists_subset_card_eq (hk.trans (hr i))
  have hcard : (J.biUnion S).card ≤ d := by
    apply (card_biUnion_le_card_mul J S k (fun i _ => (hc i).le)).trans
    have hh := (mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg (α := ℝ) k)).trans
      (show M*k ≤ d by linarith [(le_div_iff₀ hp).mp hu])
    exact_mod_cast hh
  have hsub : J.biUnion S ⊆ T := by
    intro j hj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    exact hs i (hS i hi)
  obtain ⟨D,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq hsub hcard hT
  refine ⟨D,h₂,h₃,fun i hi => ⟨S i,?_,hS i,by rw [hc]; exact hl⟩⟩
  exact fun j hj => h₁ (mem_biUnion.mpr ⟨i,hi,hj⟩)

theorem frameRegular_of_unit {X : Fin d → Vec r} (hX : ∀ i, ‖X i‖ ≤ K)
    (h : ∀ v : Vec r, ‖v‖ = 1 → m*N ≤ ∑ i, ⟪X i,v⟫^2) : FrameRegular N K m X := by
  refine ⟨hX,?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hp := (norm_pos_iff.mpr hv)
  have hh := h (‖v‖⁻¹ • v) (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'])
  simp only [real_inner_smul_right,mul_pow,← mul_sum,inv_pow] at hh
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)] at hh
  exact hh

def rowNetCost (K η : ℝ) := (1+2/(η/(4*K)))^2
def rowGain (K η : ℝ) := (η/4)^2/(2*rowNetCost K η)

theorem rowNetCost_one (hK : 0 < K) (hη : 0 < η) : 1 ≤ rowNetCost K η :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem rowGain_pos (hK : 0 < K) (hη : 0 < η) : 0 < rowGain K η := by
  have hh : 0 < rowNetCost K η := by linarith [rowNetCost_one hK hη]
  unfold rowGain
  positivity

theorem choose_rows (hK : 0 < K) (hη : 0 < η) (hr₀ : 0 < r) (hr : r ≤ 2)
    (hd : 2*rowNetCost K η ≤ d) (X : Fin n → Vec r)
    (h : ∀ u : Vec r, ‖u‖ = 1 →
      d ≤ (univ.filter (fun i => ‖X i‖ ≤ K ∧ η/2 ≤ |⟪X i,u⟫|)).card) :
    ∃ D : Finset (Fin n), D.card = d ∧ FrameRegular d K (rowGain K η) (trimRows D X) := by
  let I := {v : Vec r // ‖v‖ = 1}
  let T := univ.filter (fun i => ‖X i‖ ≤ K)
  let R := fun u : I => univ.filter (fun i => ‖X i‖ ≤ K ∧ η/2 ≤ |⟪X i,u.val⟫|)
  have hs (u) : R u ⊆ T :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  have hu (u : I) : d ≤ (R u).card := h u.val u.property
  let u₀ : I := ⟨axis ⟨0,hr₀⟩,by simp [axis,PiLp.norm_single]⟩
  have hT := (hu u₀).trans (card_le_card (hs u₀))
  obtain ⟨J,hJ,hnet⟩ := subset_net (fun u : I => u.val) (show 0 < η/(4*K) by positivity)
    (fun u => u.property.le)
  have hj : (J.card:ℝ) ≤ rowNetCost K η :=
    hJ.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hr)
  obtain ⟨D,hD,hc,hsel⟩ := reserve_groups J (rowNetCost_one hK hη) hj hd T hT R hu hs
  refine ⟨D,hc,frameRegular_of_unit (fun i => (mem_filter.mp (hD (idx_mem D i))).2) ?_⟩
  intro v hv
  obtain ⟨u,hu',hne⟩ := hnet ⟨v,hv⟩
  obtain ⟨S,hSD,hS,hsz⟩ := hsel u hu'
  have hl (i) (hi : i ∈ S) : (η/4)^2 ≤ ⟪X i,v⟫^2 := by
    have hh := (mem_filter.mp (hS hi)).2
    have ht := row_transfer hK hh.1 hh.2 hne
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) ht 2
  unfold trimRows
  rw [idx_sum D (fun i => ⟪X i,v⟫^2)]
  apply le_trans _ ((sum_le_sum hl).trans
    (sum_le_sum_of_subset_of_nonneg hSD (fun _ _ _ => sq_nonneg _)))
  rw [sum_const,nsmul_eq_mul,rowGain]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hsz (sq_nonneg _))
end TwoPoint
