import TwoPoint.RegularGram
import TwoPoint.ArithmeticProof

/-! A single global exclusion for near-pole configurations, including
exact poles. In the minor event use the minor eigenvector itself as
the trial vector. This avoids selecting a measurable eigenbasis. -/
noncomputable section
open MeasureTheory Real Finset Set
namespace TwoPoint.Uniform
variable {B b K r h z : ℝ} (s : Sample B)

theorem pole_free (k : Fin s.n) (hk : 0 < (keep k).card) (ω : s.Ω) (i : Fin s.n)
    (hb : 0 < b) (he : eligible s.N b (s.basis ω i k))
    (hK : |s.ev ω i| ≤ K*√s.N) (hi : |s.eig ω i-z| ≤ r) (hr : r ≤ h)
    (hw : ω ∉ s.rowEvent k hk (K*√s.N) (√s.N/b) (2*h/√s.N)) :
    away (s.blockSample hk) (s.deletion k ω).1 s.N z h := by
  let m := s.blockSample hk
  let W : m.Ω := (s.deletion k ω).1
  let u := s.basis ω i
  have hn := sqrt_pos.mpr s.positive
  have hq : 0 < |u k| := (div_pos hb hn).trans_le he.1
  have hq' := abs_pos.mp hq
  have ht : |u k|⁻¹ ≤ √s.N/b := by
    rw [← inv_div]
    exact (inv_le_inv₀ hq (div_pos hb hn)).mpr he.1
  intro j
  by_contra! hj
  have hd : |m.ev W j-s.ev ω i| ≤ 2*h/√s.N := by
    rw [le_div_iff₀ hn,mul_comm,← abs_of_pos hn,← abs_mul,mul_sub,abs_sub_comm]
    exact (abs_sub_le _ z _).trans ((add_le_add hi hj.le).trans (by linarith))
  apply hw
  have hu : ‖cut (keep k) u‖ ≤ 1 :=
    (cut_le _ _).trans ((s.basis ω).norm_eq_one i).le
  have hv := (m.basis W).norm_eq_one j
  let p : Vec m.n := cut (keep k) u
  let X : Vec m.n := WithLp.toLp 2 (s.deletion k ω).2
  refine ⟨s.ev ω i,(u k)⁻¹ • p,m.basis W j,hK,?_,?_,hv.ge,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv]
    exact (mul_le_of_le_one_right (by positivity) hu).trans ht
  · rw [hv]
    exact le_add_of_nonneg_right (by positivity)
  · change ‖m.op W (m.basis W j)-s.ev ω i • m.basis W j‖ ≤ _
    rw [m.op_basis,← sub_smul,norm_smul,Real.norm_eq_abs,hv,mul_one]
    exact hd
  change m.op W ((u k)⁻¹ • p) + X = s.ev ω i • ((u k)⁻¹ • p)
  have hEq : m.op W p + u k • X = s.ev ω i • p := s.deleted_basis k hk ω i
  have heq := congrArg (fun v => (u k)⁻¹ • v) hEq
  rw [smul_add,inv_smul_smul₀ hq',smul_comm] at heq
  rw [map_smul]
  exact heq

def poleSet (K b h : ℝ) : Set s.Ω :=
  {ω | ∃ (k : Fin s.n) (hk : 0 < (keep k).card),
    ω ∈ s.rowEvent k hk (K*√s.N) (√s.N/b) (2*h/√s.N)}

theorem pole_cost (B : ℝ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (K b h : ℝ),
    2 ≤ s.N → 0 < b → 0 ≤ h →
    s.μ.real (poleSet s K b h) ≤ C*s.N^2*(2*h/b+err (c/2) s.N) := by
  obtain ⟨C,c,hC,hc,H⟩ := minor_bound (theorem31 B _ (by unfold threshold; positivity))
  refine ⟨C,c,hC,hc,?_⟩
  intro s K b h hn hb hh
  have hp := s.positive
  have hCp : 0 < C := by linarith
  have hk : ∀ k : Fin s.n, 0 < (keep k).card := by
    intro k
    have : 2 ≤ s.n := by exact_mod_cast hn
    rw [keep_card]
    omega
  let T := fun k => s.rowEvent k (hk k) (K*√s.N) (√s.N/b) (2*h/√s.N)
  have hs : poleSet s K b h ⊆ ⋃ k ∈ Finset.univ, T k := by
    rintro ω ⟨k,_,hω⟩
    exact Set.mem_iUnion₂.mpr ⟨k,mem_univ k,hω⟩
  have h₁ (k) : s.μ.real (T k) ≤ C*(s.N*(2*h/b+err (c/2) s.N)) := by
    let m := s.blockSample (hk k)
    have hm : m.N = s.N-1 := by
      change ((keep k).card:ℝ) = _
      rw [keep_card,Nat.cast_sub s.pos,Nat.cast_one]
    apply (preimage_prob (s.deletion_law k (hk k)) _ (measure_ne_top _ _)).trans
    apply (H m _ _ _ (by positivity) (by positivity)).trans
    rw [hm,show 2*h/√s.N*(√s.N/b) = 2*h/b by field_simp]
    have h₂ : err c (s.N-1) ≤ err (c/2) s.N := exp_le_exp.mpr (by nlinarith)
    have := err_pos c (s.N-1)
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (add_le_add le_rfl h₂)
      (by positivity) hp.le) hCp.le
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (sum_le_sum fun k _ => h₁ k).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  unfold Sample.N
  exact le_of_eq (by ring)
end TwoPoint.Uniform
