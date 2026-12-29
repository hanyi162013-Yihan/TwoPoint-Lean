import TwoPoint.Transfer

/-! The minimum over adjacent singular values with the paper's empty-set
convention. The endpoint zero includes repeated values at the origin. -/
noncomputable section
open Real Set MeasureTheory Finset
namespace TwoPoint.Paper
variable {B : ℝ} (s : Sample B)

/-- Actual gap, valued in the reals extended by a point at +∞. -/
def gapMin (ω : s.Ω) (J : Set ℝ) : WithTop ℝ := by
  classical
  exact (univ.filter (fun p : s.Index × s.Index =>
    p.1.val+1 = p.2.val ∧ singular s ω p.1 ∈ J ∧ singular s ω p.2 ∈ J)).inf
    (fun p => ↑(singular s ω p.1 - singular s ω p.2))

theorem singular_antitone (ω : s.Ω) : Antitone (singular s ω) :=
  fun i j hij => (s.matrix ω).toEuclideanLin.singularValues_antitone
    (show i.val ≤ j.val from hij)

theorem gapMin_le (ω : s.Ω) (J : Set ℝ) (t : ℝ) : gapMin s ω J ≤ ↑t ↔
    ∃ i j : s.Index, i.val+1 = j.val ∧ singular s ω i ∈ J ∧ singular s ω j ∈ J ∧
      singular s ω i - singular s ω j ≤ t := by
  classical
  rw [gapMin,Finset.inf_le_iff (WithTop.coe_lt_top t)]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,WithTop.coe_le_coe]
  constructor
  · rintro ⟨⟨i,j⟩,⟨h,h₁,h₂⟩,h₃⟩
    exact ⟨i,j,h,h₁,h₂,h₃⟩
  · rintro ⟨i,j,h,h₁,h₂,h₃⟩
    exact ⟨(i,j),⟨h,h₁,h₂⟩,h₃⟩

theorem gapMin_nonneg (ω : s.Ω) (J : Set ℝ) : (0:WithTop ℝ) ≤ gapMin s ω J := by
  classical
  unfold gapMin
  apply Finset.le_inf
  rintro ⟨i,j⟩ h
  have he : i.val+1 = j.val := (Finset.mem_filter.mp h).2.1
  exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr (singular_antitone s ω
    (show i ≤ j from Fin.le_def.mpr (by omega))))

theorem gapMin_eq_zero (ω : s.Ω) {J : Set ℝ} (hJ : OrdConnected J) :
    gapMin s ω J = 0 ↔
      ∃ i j : s.Index, i ≠ j ∧ singular s ω i ∈ J ∧ singular s ω i = singular s ω j := by
  rw [le_antisymm_iff, and_iff_left (gapMin_nonneg s ω J)]
  change gapMin s ω J ≤ ↑(0:ℝ) ↔ _
  rw [gapMin_le]
  constructor
  · rintro ⟨i,j,he,hi,_,hd⟩
    have h : i < j := Fin.val_fin_lt.mp (by omega)
    exact ⟨i,j,h.ne,hi,le_antisymm (sub_nonpos.mp hd) (singular_antitone s ω h.le)⟩
  · rintro ⟨i,j,hij,hi,he⟩
    exact adjacent_pair (singular_antitone s ω) hJ hij hi (he ▸ hi) (by simp [he])

theorem gapEvent_eq_min (J : Set ℝ) (ε : ℝ) :
    gapEvent s J ε = {ω | gapMin s ω J ≤ ↑(ε*s.N^(-3/2 : ℝ))} :=
  Set.ext fun ω => (gapMin_le s ω J _).symm

theorem gapMin_empty (ω : s.Ω) (J : Set ℝ)
    (h : ∀ i j : s.Index, i.val+1 = j.val → singular s ω i ∈ J → singular s ω j ∉ J) :
    gapMin s ω J = ⊤ := by
  by_contra hn
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hn
  obtain ⟨i,j,he,hi,hj,_⟩ := (gapMin_le s ω J a).mp ha.ge
  exact h i j he hi hj

theorem gapMin_measurable_le {J : Set ℝ} (hJ : MeasurableSet J) (t : ℝ) :
    MeasurableSet {ω | gapMin s ω J ≤ ↑t} := by
  have hn : 0 < s.N^(-3/2 : ℝ) := Real.rpow_pos_of_pos s.positive _
  have h := measurable_gapEvent s hJ (t/s.N^(-3/2 : ℝ))
  rw [gapEvent_eq_min,div_mul_cancel₀ _ hn.ne'] at h
  exact h

theorem gapMin_bulk (B : ℝ) {κ a : ℝ} (hκ : 0 < κ) (hk : κ < 2) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (ε : ℝ), 0 ≤ ε →
    s.μ.real {ω | gapMin s ω (Icc (a/√s.N) ((2-κ)*√s.N)) ≤ ↑(ε*s.N^(-3/2 : ℝ))} ≤
      C*ε + C*exp (-c*s.N) := by
  simpa only [gapEvent_eq_min] using corollary15 B hκ hk ha

theorem gapMin_full (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (ε : ℝ), 0 ≤ ε →
    s.μ.real {ω | gapMin s ω (Ici 0) ≤ ↑(ε*s.N^(-3/2 : ℝ))} ≤
      C*s.N^(18/5 : ℝ)*ε^(4/285 : ℝ) + C*exp (-c*s.N) := by
  simpa only [gapEvent_eq_min] using corollary15_full B

end TwoPoint.Paper
