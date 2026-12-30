import TwoPoint.SplitFrame
/-! Row selection (7.4) for any fixed number of columns. The net
depends only on the spread parameters and the rank. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Many
variable {n r d : ℕ} {δ η K p : ℝ}

def rowCutoff (r : ℕ) (δ : ℝ) := √((2*(r:ℝ)+2)/δ)

theorem rowCutoff_pos (r : ℕ) (hδ : 0 < δ) : 0 < rowCutoff r δ := by unfold rowCutoff; positivity

theorem direction_rows (hδ : 0 < δ) (hη : 0 < η) (hn : 0 < n)
    {V : Fin n → Vec r} (hV : IsFrame V) (h : FrameSpread δ η V)
    (u : Vec r) (hu : ‖u‖ = 1) :
    δ*n/2 ≤ ((univ.filter (fun i => ‖√(n:ℝ) • V i‖ ≤ rowCutoff r δ ∧
      η/2 ≤ |⟪√(n:ℝ) • V i,u⟫|)).card:ℝ) := by
  let X := fun i => √(n:ℝ) • V i
  let T := univ.filter (fun i => rowCutoff r δ < ‖X i‖)
  let R := univ.filter (fun i => ‖X i‖ ≤ rowCutoff r δ ∧ η/2 ≤ |⟪X i,u⟫|)
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hE : ∑ i, ‖X i‖^2 = (n:ℝ)*r := by
    simp only [X,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt hN.le,← mul_sum]
    rw [← hV.energy_eq]
    rfl
  have ht : (T.card:ℝ) ≤ δ*n/2 := by
    have ht' : ∑ _i ∈ T, rowCutoff r δ^2 ≤ ∑ i, ‖X i‖^2 :=
      (sum_le_sum (s := T) fun i hi => pow_le_pow_left₀ (rowCutoff_pos r hδ).le
        (mem_filter.mp hi).2.le 2).trans (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
    rw [hE,sum_const,nsmul_eq_mul,rowCutoff,sq_sqrt (by positivity),← mul_div_assoc,
      div_le_iff₀ hδ] at ht'
    by_contra! hsmall
    linarith [mul_lt_mul_of_pos_right hsmall (by positivity : 0 < 2*(r:ℝ)+2),mul_pos hN hδ]
  change δ*n/2 ≤ (R.card:ℝ)
  by_contra! hb
  have hs : ((T ∪ R).card:ℝ) ≤ δ*n := by
    have hh : ((T ∪ R).card:ℝ) ≤ (T.card:ℝ)+R.card := by exact_mod_cast card_union_le T R
    linarith
  have hh := mul_le_mul_of_nonneg_left (h u hu (T ∪ R) hs) hN.le
  rw [mul_sum] at hh
  have h₁ (i) (hi : i ∈ (T ∪ R)ᶜ) : (n:ℝ)*⟪V i,u⟫^2 ≤ (η/2)^2 := by
    have ht' : ‖X i‖ ≤ rowCutoff r δ := le_of_not_gt fun ht' =>
      mem_compl.mp hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ht'⟩))
    have hr' : |⟪X i,u⟫| < η/2 := lt_of_not_ge fun hr' =>
      mem_compl.mp hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ht',hr'⟩))
    have ha := pow_le_pow_left₀ (abs_nonneg _) hr'.le 2
    rw [sq_abs,show X i = √(n:ℝ) • V i by rfl,real_inner_smul_left,mul_pow,sq_sqrt hN.le] at ha
    exact ha
  have h₂ := hh.trans ((sum_le_sum h₁).trans (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  linarith [mul_pos hN (sq_pos_of_pos hη)]

def rowNetCost (r : ℕ) (K η : ℝ) := (1+2/(η/(4*K)))^r
def rowGain (r : ℕ) (K η : ℝ) := (η/4)^2/(2*rowNetCost r K η)

theorem rowNetCost_one (r : ℕ) (hK : 0 < K) (hη : 0 < η) : 1 ≤ rowNetCost r K η :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem rowGain_pos (r : ℕ) (hK : 0 < K) (hη : 0 < η) : 0 < rowGain r K η := by
  have hh : 0 < rowNetCost r K η := by linarith [rowNetCost_one r hK hη]
  unfold rowGain
  positivity

theorem choose_rows (hK : 0 < K) (hη : 0 < η) (hr₀ : 0 < r)
    (hd : 2*rowNetCost r K η ≤ d) (X : Fin n → Vec r)
    (h : ∀ u : Vec r, ‖u‖ = 1 →
      d ≤ (univ.filter (fun i => ‖X i‖ ≤ K ∧ η/2 ≤ |⟪X i,u⟫|)).card) :
    ∃ D : Finset (Fin n), D.card = d ∧ FrameRegular d K (rowGain r K η) (trimRows D X) := by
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
  have hj : (J.card:ℝ) ≤ rowNetCost r K η :=
    hJ
  obtain ⟨D,hD,hc,hsel⟩ := reserve_groups J (rowNetCost_one r hK hη) hj hd T hT R hu hs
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

def blockGain (r : ℕ) (p δ η : ℝ) := rowGain r (rowCutoff r δ) η * (p/2)

theorem blockGain_pos (r : ℕ) (hp : 0 < p) (hδ : 0 < δ) (hη : 0 < η) :
    0 < blockGain r p δ η :=
  mul_pos (rowGain_pos r (rowCutoff_pos r hδ) hη) (half_pos hp)

theorem lemma73 (hδ : 0 < δ) (hη : 0 < η) {d : ℕ} (hd : (d:ℝ) ≤ δ*n/2)
    (hsize : 2*rowNetCost r (rowCutoff r δ) η ≤ d) (hp : p/2*n ≤ d)
    (hn : 0 < n) (hr₀ : 0 < r)
    {V : Fin n → Vec r} (hV : IsFrame V) (h : FrameSpread δ η V) :
    ∃ D : Finset (Fin n), D.card = d ∧
      FrameRegular n (rowCutoff r δ) (blockGain r p δ η) (splitFrame D V).1 := by
  have hh (u : Vec r) (hu : ‖u‖ = 1) := hd.trans (direction_rows hδ hη hn hV h u hu)
  obtain ⟨D,hD,h₁,h₂⟩ := choose_rows (rowCutoff_pos r hδ) hη hr₀ hsize
    (√(n:ℝ) • V) (fun u hu => by
      have := hh u hu
      exact_mod_cast this)
  refine ⟨D,hD,h₁,fun v => le_trans ?_ (h₂ v)⟩
  unfold blockGain
  rw [mul_assoc _ (p/2) (n:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (rowGain_pos r (rowCutoff_pos r hδ) hη).le) (sq_nonneg _)
end TwoPoint.Uniform.Many
