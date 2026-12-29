import TwoPoint.Reduction

/-! Original spectral coordinates of §1. The ordered singular values in
the gap event below are Mathlib's singular values of the actual matrix.
All constants are chosen before the sample, centers and radii. -/
noncomputable section
open MeasureTheory Real Set Filter
namespace TwoPoint.Paper
variable {B : ℝ} (s : Sample B)

def eigen (ω : s.Ω) := (s.hermitian ω).eigenvalues

def singular (ω : s.Ω) (i : s.Index) :=
  (s.matrix ω).toEuclideanLin.singularValues i

def atShift (a t : ℝ) : Set s.Ω :=
  {ω | ∃ i, √s.N * |eigen s ω i-a| ≤ t}

def gapEvent (J : Set ℝ) (ε : ℝ) : Set s.Ω :=
  {ω | ∃ i j : s.Index, i.val+1 = j.val ∧ singular s ω i ∈ J ∧
    singular s ω j ∈ J ∧ singular s ω i - singular s ω j ≤ ε*s.N^(-3/2 : ℝ)}

def relation (K Δ a D ε : ℝ) : Set s.Ω :=
  {ω | ∃ i j, |eigen s ω i| ≤ K*√s.N ∧ |eigen s ω j| ≤ K*√s.N ∧
    Δ/√s.N ≤ |eigen s ω i-eigen s ω j| ∧
    |eigen s ω i + a*eigen s ω j-D| ≤ ε*s.N^(-3/2 : ℝ)}

theorem atShift_eq (a t : ℝ) : atShift s a t = s.hit (√s.N*a) t := by
  ext ω
  simp only [atShift,Sample.hit,mem_ofPred_eq,Sample.eig,← mul_sub,abs_mul,
    abs_of_nonneg (sqrt_nonneg _),eigen]

theorem center {a K : ℝ} (ha : |a| ≤ K*√s.N) : |√s.N*a| ≤ K*s.N := by
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left ha (sqrt_nonneg _)).trans
  rw [mul_left_comm,Real.mul_self_sqrt s.positive.le]

theorem scale_radius (ε : ℝ) : √s.N * (ε*s.N^(-3/2 : ℝ)) = ε / s.N := by
  rw [mul_left_comm, sqrt_eq_rpow, ← Real.rpow_add s.positive, show
    (1:ℝ)/2 + -3/2 = -1 by norm_num,Real.rpow_neg s.positive.le,rpow_one,div_eq_mul_inv]

theorem gapEvent_eq (J J' : Set ℝ) (hJ : OrdConnected J')
    (h : ∀ x, x ∈ J ↔ √s.N*x ∈ J') (ε : ℝ) :
    gapEvent s J ε = s.gap J' ε := by
  ext ω
  rw [gap_iff_consecutive s ω hJ]
  have hs := Real.sqrt_pos.mpr s.positive
  have hle : ∀ x y : ℝ, x-y ≤ ε*s.N^(-3/2 : ℝ) ↔ √s.N*x-√s.N*y ≤ ε / s.N := by
    intro x y
    rw [← mul_le_mul_iff_right₀ hs,scale_radius,mul_sub]
  simp only [gapEvent,mem_ofPred_eq,h,hle,Sample.sv,singular]

theorem bulk_gap_eq (K a ε : ℝ) :
    gapEvent s (Icc (a/√s.N) (K*√s.N)) ε = s.gap (Icc a (K*s.N)) ε := by
  apply gapEvent_eq s _ _ inferInstance
  intro x
  have hs := Real.sqrt_pos.mpr s.positive
  rw [mem_Icc,mem_Icc,div_le_iff₀ hs,mul_comm x,← mul_le_mul_iff_right₀ hs (b := x),
    mul_left_comm (√s.N) K,Real.mul_self_sqrt s.positive.le]

theorem relation_subset (K Δ a D ε : ℝ) :
    relation s K Δ a D ε ⊆ s.affine (K*s.N) Δ a (√s.N*D) ε := by
  rintro ω ⟨i,j,hi,hj,hd,he⟩
  have hs := Real.sqrt_pos.mpr s.positive
  refine ⟨i,j,center s hi,center s hj,?_,?_⟩
  · unfold Sample.eig
    rw [← mul_sub,abs_mul,abs_of_pos hs,mul_comm]
    exact (div_le_iff₀ hs).mp hd
  · unfold Sample.eig
    rw [mul_left_comm a,← mul_add,← mul_sub,abs_mul,abs_of_pos hs,← scale_radius]
    exact mul_le_mul_of_nonneg_left he hs.le

theorem meso_scale {σ Δ a b : ℝ} (hσ : 0 ≤ σ) (hΔ : 0 < Δ)
    (h : Δ*s.N^(σ-1/2 : ℝ) ≤ |a-b|) : Δ ≤ |√s.N*a-√s.N*b| := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm]
  rw [Real.rpow_sub s.positive,← sqrt_eq_rpow,← mul_div_assoc] at h
  exact (le_mul_of_one_le_right hΔ.le (Real.one_le_rpow s.one hσ)).trans
    ((div_le_iff₀ (Real.sqrt_pos.mpr s.positive)).mp h)

theorem remainder {c C : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℝ in atTop, ∀ σ : ℝ, σ ≤ 1 →
      C * err c n ≤ 2 * err (c/2) (n^(σ/2)) := by
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop (1:ℝ),
    absorb 1 (show c/2 < c by linarith)] with n hn hn' he
  rw [Real.rpow_one] at he
  intro σ hσ
  have hp : n^(σ/2) ≤ n := by
    simpa only [rpow_one] using Real.rpow_le_rpow_of_exponent_le hn'
      (show σ/2 ≤ 1 by linarith)
  apply ((mul_le_mul_of_nonneg_right hn (err_pos _ _).le).trans he).trans
  have h : err (c/2) n ≤ err (c/2) (n^(σ/2)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp (by linarith))
  exact h.trans (le_mul_of_one_le_left (err_pos _ _).le (by norm_num))

variable {K Δ A : ℝ} {k l : ℕ}

def oneEstimate (B K : ℝ) (k : ℕ) := Bound B fun s p x =>
  ∃ a t : ℝ, |a| ≤ K*√s.N ∧ 0 ≤ t ∧ p = s.μ.real (atShift s a t) ∧ x = s.N^k*t

def pairEstimate (B K : ℝ) (k l : ℕ) := Bound B fun s p x =>
  ∃ a b t u : ℝ, |a| ≤ K*√s.N ∧ |b| ≤ K*√s.N ∧ a ≠ b ∧ 0 ≤ t ∧ 0 ≤ u ∧
    p = s.μ.real (atShift s a t ∩ atShift s b u) ∧
    x = s.N^k * (min 1 (√s.N*|a-b|))⁻¹^l * t * u

def mesoscopic (B K Δ : ℝ) := Bound B fun s p x =>
  ∃ σ a b t u : ℝ, 0 < σ ∧ σ ≤ 1 ∧ |a| ≤ K*√s.N ∧ |b| ≤ K*√s.N ∧
    Δ*s.N^(σ-1/2 : ℝ) ≤ |a-b| ∧ 0 ≤ t ∧ 0 ≤ u ∧
    p = s.μ.real (atShift s a t ∩ atShift s b u) ∧ x = t*u

def bulkGaps (B K a : ℝ) := Bound B fun s p ε =>
  0 ≤ ε ∧ p = s.μ.real (gapEvent s (Icc (a/√s.N) (K*√s.N)) ε)

def fullGaps (B : ℝ) := Bound B fun s p x =>
  ∃ ε : ℝ, 0 ≤ ε ∧ p = s.μ.real (gapEvent s univ ε) ∧
    x = s.N^(18/5 : ℝ)*ε^(4/285 : ℝ)

def affineEstimate (B K Δ A : ℝ) := Bound B fun s p ε =>
  ∃ a D : ℝ, |a| ≤ A ∧ 0 ≤ ε ∧ p = s.μ.real (relation s K Δ a D ε)

theorem oneEstimate_of (H : One B K k) : oneEstimate B K k := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ _ ⟨a,t,ha,ht,rfl,rfl⟩
  rw [atShift_eq]
  exact h s _ _ ⟨_,_,center s ha,ht,rfl,rfl⟩

theorem pairEstimate_of (H : ProductBound B K k l) : pairEstimate B K k l := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ _ ⟨a,b,t,u,ha,hb,hab,ht,hu,rfl,rfl⟩
  rw [atShift_eq,atShift_eq]
  apply h
  exact ⟨_,_,_,_,center s ha,center s hb,fun he =>
    hab (mul_left_cancel₀ (Real.sqrt_pos.mpr s.positive).ne' he),ht,hu,rfl,by
      rw [sep,← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]⟩

theorem mesoscopic_of (hd : 0 < Δ) (H : Separated B K Δ) : mesoscopic B K Δ := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ _ ⟨σ,a,b,t,u,hσ,_,ha,hb,hsep,ht,hu,rfl,rfl⟩
  rw [atShift_eq,atShift_eq]
  exact h s _ _ ⟨_,_,_,_,center s ha,center s hb,meso_scale s hσ.le hd hsep,ht,hu,rfl,rfl⟩

theorem stretched_exponential (H : mesoscopic B K Δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℝ in atTop, ∀ s : Sample B, s.N = n →
    ∀ σ a b t u : ℝ, 0 < σ → σ ≤ 1 → |a| ≤ K*√s.N → |b| ≤ K*√s.N →
    Δ*s.N^(σ-1/2 : ℝ) ≤ |a-b| → 0 ≤ t → 0 ≤ u →
    s.μ.real (atShift s a t ∩ atShift s b u) ≤ C*(t*u) + 2*err d (n^(σ/2)) := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c/2,by positivity,?_⟩
  filter_upwards [remainder (C := C) hc] with n hn
  rintro s rfl σ a b t u hσ hs ha hb hd ht hu
  have H := h s _ _ ⟨σ,a,b,t,u,hσ,hs,ha,hb,hd,ht,hu,rfl,rfl⟩
  rw [mul_add] at H
  exact H.trans (add_le_add le_rfl (hn σ hs))

theorem bulkGaps_of {a : ℝ} (H : BulkGap B K a) : bulkGaps B K a := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ ε ⟨hε,rfl⟩
  rw [bulk_gap_eq]
  exact h s _ _ ⟨hε,rfl⟩

theorem fullGaps_of (H : FullGap B) : fullGaps B := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ _ ⟨ε,hε,rfl,rfl⟩
  rw [gapEvent_eq s univ univ inferInstance (fun _ => iff_of_true trivial trivial)]
  exact h s _ _ ⟨ε,hε,rfl,rfl⟩

theorem affineEstimate_of (H : AffineBound B K Δ A) : affineEstimate B K Δ A := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ ε ⟨a,D,ha,hε,rfl⟩
  exact (measureReal_mono (relation_subset s K Δ a D ε) (measure_ne_top _ _)).trans
    (h s _ _ ⟨a,_,ha,hε,rfl⟩)

theorem moving_lower_endpoint {a : ℝ} (ha : 0 < a) (H : bulkGaps B K a) :
    Bound B fun s p ε => ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ 0 ≤ ε ∧
      p = s.μ.real (gapEvent s (Icc (a*s.N^(σ-1/2 : ℝ)) (K*√s.N)) ε) := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ ε ⟨σ,hσ,_,hε,rfl⟩
  apply le_trans _ (h s _ ε ⟨hε,rfl⟩)
  have hlo : a/√s.N ≤ a*s.N^(σ-1/2 : ℝ) := by
    rw [Real.rpow_sub s.positive,← sqrt_eq_rpow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right ha.le (Real.one_le_rpow s.one hσ.le)) (sqrt_nonneg _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨i,j,hij,hi,hj,hd⟩
  exact ⟨i,j,hij,⟨hlo.trans hi.1,hi.2⟩,⟨hlo.trans hj.1,hj.2⟩,hd⟩

structure Statements (B : ℝ) : Prop where
  oneBulk : ∀ κ : ℝ, 0 < κ → κ < 2 → oneEstimate B (2-κ) 0
  oneBounded : ∀ K : ℝ, 0 < K → oneEstimate B K 38
  twoBulk : ∀ κ : ℝ, 0 < κ → κ < 2 → pairEstimate B (2-κ) 0 36
  separated : ∀ κ Δ : ℝ, 0 < κ → κ < 2 → 0 < Δ → mesoscopic B (2-κ) Δ
  twoBounded : ∀ K : ℝ, 0 < K → pairEstimate B K 74 74
  gaps : ∀ κ a : ℝ, 0 < κ → κ < 2 → 0 < a → bulkGaps B (2-κ) a
  full : fullGaps B
  simple : Simplicity B
  affine : ∀ κ Δ A : ℝ, 0 < κ → κ < 2 → 0 < Δ → 0 ≤ A → affineEstimate B (2-κ) Δ A

theorem of_results (H : Results B) : Statements B := by
  obtain ⟨⟨O,O'⟩,T,S,T',⟨G,F,R⟩,A'⟩ := H
  exact ⟨fun κ h h' => oneEstimate_of (O κ h h'),fun K h => oneEstimate_of (O' K h),
    fun κ h h' => pairEstimate_of (T κ h h'),fun κ d h h' hd =>
    mesoscopic_of hd (S κ d h h' hd),fun K h => pairEstimate_of (T' K h),
    fun κ a h h' ha => bulkGaps_of (G κ a h h' ha),fullGaps_of F,R,
    fun κ d a h h' hd ha => affineEstimate_of (A' κ d a h h' hd ha)⟩

theorem from_columns (H : ColumnInputs B) : Statements B := of_results (TwoPoint.from_columns H)
end TwoPoint.Paper
