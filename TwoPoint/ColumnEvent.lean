import TwoPoint.DistanceBorel

/-! A Borel event for the pair of tests on a common deleted coordinate.
Here N is the dimension of the original matrix and s is the minor. -/
noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace TwoPoint.Sample
variable {B b N l δ : ℝ} (s : Sample B)

abbrev Data := s.Ω × ℝ × Col s.n
abbrev dataLaw := s.μ.prod (s.law.μ.prod (s.law.cols s.n))

def columnCheck (N b l δ : ℝ) : Set s.Data :=
  {w | ∃ (u : Vec s.n) (t η : ℝ), ‖u‖ ≤ 1 ∧ |t| ≤ 1 ∧ b/√N ≤ |t| ∧ |η-l| ≤ δ/√N ∧
    s.op w.1 u + t • column w.2.2 = η • u ∧
    ⟪column w.2.2,u⟫ + w.2.1*t = η*t}

theorem columnCheck_measurable (N b l δ : ℝ) : MeasurableSet (s.columnCheck N b l δ) := by
  let X := s.Data × Vec s.n × ℝ × ℝ
  let S := {z : X | ‖z.2.1‖ ≤ 1 ∧ |z.2.2.1| ≤ 1 ∧ b/√N ≤ |z.2.2.1| ∧ |z.2.2.2-l| ≤ δ/√N ∧
    s.op z.1.1 z.2.1 + z.2.2.1 • column z.1.2.2 = z.2.2.2 • z.2.1 ∧
    ⟪column z.1.2.2,z.2.1⟫ + z.1.2.1*z.2.2.1 = z.2.2.2*z.2.2.1}
  have he : s.columnCheck N b l δ = Prod.fst '' S := by
    ext w
    constructor
    · rintro ⟨u,t,η,h⟩
      exact ⟨(w,u,t,η),h,rfl⟩
    · rintro ⟨⟨w,u,t,η⟩,h,rfl⟩
      exact ⟨u,t,η,h⟩
  have hS : IsClosed S := by
    have hw : Continuous (fun z : X => z.1.1) := continuous_fst.comp continuous_fst
    have hx : Continuous (fun z : X => column z.1.2.2) :=
      column_continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
    have ha : Continuous (fun z : X => z.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_fst)
    have hu : Continuous (fun z : X => z.2.1) := continuous_fst.comp continuous_snd
    have ht : Continuous (fun z : X => z.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hη : Continuous (fun z : X => z.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    exact (isClosed_le hu.norm continuous_const).inter
      ((isClosed_le ht.abs continuous_const).inter ((isClosed_le continuous_const ht.abs).inter
      ((isClosed_le (hη.sub continuous_const).abs continuous_const).inter
      ((isClosed_eq ((s.continuous_op_apply hw hu).add (ht.smul hx)) (hη.smul hu)).inter
      (isClosed_eq ((hx.inner (𝕜 := ℝ) hu).add (ha.mul ht)) (hη.mul ht))))))
  rw [he]
  exact measurable_projection hS.isLocallyClosed continuous_fst

theorem deleted_check (k : Fin s.n) (hk : 0 < (keep k).card) (ω : s.Ω) (i : Fin s.n)
    (hi : |s.eig ω i-√s.N*l| ≤ δ) (hk' : b/√s.N ≤ |s.basis ω i k|) :
    s.deletedData k ω ∈ (s.blockSample hk).columnCheck s.N b l δ := by
  let u := s.basis ω i
  have hu : ‖u‖ = 1 := (s.basis ω).norm_eq_one _
  have hc : |u k| ≤ 1 := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le u k).trans hu.le
  have hn := Real.sqrt_pos.mpr s.positive
  have hη : |s.ev ω i-l| ≤ δ/√s.N := by
    rw [le_div_iff₀ hn,mul_comm,← abs_of_pos hn,← abs_mul,mul_sub]
    exact hi
  exact ⟨cut (keep k) u,u k,s.ev ω i,(cut_le _ _).trans hu.le,hc,hk',hη,
    s.deleted_basis k hk ω i,s.deleted_bottom k ω i⟩

theorem check_quadratic (hb : 0 < b) (hN : 0 < N) {ω : s.Ω} {a : ℝ} {x : Col s.n}
    (ha : s.offSpectrum ω (√s.N*l)) (h : (ω,a,x) ∈ s.columnCheck N b l δ) :
    x ∈ s.quadraticEvent ω l b δ a := by
  obtain ⟨u,t,η,hu,ht,hk,hη,h₁,h₂⟩ := h
  have hh := quadratic_test (T := (s.matrix ω).toEuclideanLin) (s.op_symmetric ω) h₁ h₂
    (s.resolvent_physical ω ha (column x)) (by positivity) hu ht hb
    (sqrt_pos.mpr hN) hk hη
  rw [real_inner_comm (column x)] at hh
  exact hh

theorem check_linear (hb : 0 < b) (hN : 0 < N) {ω : s.Ω} {a : ℝ} {x : Col s.n}
    (h : (ω,a,x) ∈ s.columnCheck N b l δ) (i : Fin s.n) :
    |rowForm (s.basis ω i) x| ≤ (δ+√N/√s.N*|s.eig ω i-√s.N*l|)/b := by
  obtain ⟨u,t,η,hu,_,hk,hη,h₁,_⟩ := h
  have hn := Real.sqrt_pos.mpr hN
  have hm := Real.sqrt_pos.mpr s.positive
  have hrow : rowForm (s.basis ω i) x = ⟪s.basis ω i,column x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change _ = x ⬝ᵥ star (s.basis ω i).ofLp
    simp [rowForm,dotProduct,mul_comm]
  rw [hrow]
  apply (linear_test (T := (s.matrix ω).toEuclideanLin) (s.op_symmetric ω) h₁ (s.op_basis ω i)
    hu ((s.basis ω).norm_eq_one _) hb hn hk).trans
  have hd : |s.eig ω i-√s.N*l| = √s.N*|l-s.ev ω i| := by
    rw [eig,← mul_sub,abs_mul,abs_of_pos hm,abs_sub_comm l]
  rw [hd]
  apply (mul_le_mul_of_nonneg_left ((abs_sub_le η l (s.ev ω i)).trans (add_le_add hη le_rfl))
    (by positivity : 0 ≤ √N/b)).trans
  exact le_of_eq (by field_simp)
end TwoPoint.Sample
