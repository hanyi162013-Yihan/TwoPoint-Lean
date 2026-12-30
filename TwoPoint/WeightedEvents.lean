import TwoPoint.WeightedLocal
/-! Finite unions in §8. Probabilities use outer measure, so no measurable
selection of a frame is required. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint.Uniform.Many
variable {n r : ℕ} {B δ η K M γ a b t L W : ℝ}
variable {l h c R Q F : ℝ} {I : Finset (Fin n)} {d : Fin n → ℝ} {v : Vec n}
variable {p : ℝ} (P : Plan r B δ η K M (p/2)) (s : Sample B)

def scales (w : Vec s.n) (d : Fin s.n → ℝ) (l L h : ℝ) :=
  ⋃ q : Fin (⌊exp (P.b*s.N)⌋₊+1),
    P.hit s w (mesh r l/q.val) (points d L (p/2) (q.val*h))

theorem scales_bound (hP : P.Ready s) (hr : 0 < r)
    {w : Vec s.n} (hw : ‖w‖ = 1) (d : Fin s.n → ℝ) (l L h : ℝ) :
    s.μ.real (scales P s w d l L h) ≤ 2*Plan.cost r M*err 10 s.N := by
  have hm := P.hM
  have ht : 0 < Plan.cost r M := by unfold Plan.cost; positivity
  apply (measureReal_iUnion_fintype_le _).trans
  apply (sum_le_sum (s := univ) fun q _ => P.hit_bound s _ hP hw hr _).trans
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  have he : (⌊exp (P.b*s.N)⌋₊:ℝ)+1 ≤ 2*exp s.N := by
    have h := exp_le_exp.mpr (show P.b*s.N ≤ s.N from mul_le_of_le_one_left s.positive.le P.hb₁)
    linarith [Nat.floor_le (exp_pos (P.b*s.N)).le,one_le_exp s.positive.le]
  apply (mul_le_mul_of_nonneg_right he (mul_pos ht (err_pos _ _)).le).trans
  rw [err,err,mul_mul_mul_comm,← exp_add,show s.N + -11*s.N = -10*s.N by ring]

theorem scales_avoid (hp : 0 < p) (hl : 0 < l) (hL : 0 < L)
    {w : Vec s.n} {x : s.Ω} {v : Vec s.n} {d : Fin s.n → ℝ}
    {I : Finset (Fin s.n)} (hI : p*s.N ≤ I.card) (hd : ∀ i ∈ I, l ≤ d i ∧ d i ≤ L)
    (hf : Fine r l L (p/2) P.a (localScale p L) h) (hh : 1 ≤ h*√s.N)
    (hv : Trial s x w r K M δ η v) (hs : x ∉ scales P s w d l L h)
    (hR : localScale p L*√s.N ≤ R) (hr : R ≤ exp (P.b*s.N)) :
    h^2*s.N ≤ latticeCost I d (R • v) := by
  have hc := localScale_pos hp hL
  by_contra! hsmall
  have he : √(latticeCost I d (R • v)) ≤ h*√s.N := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith,?_⟩
    rw [mul_pow,sq_sqrt s.positive.le]
    exact hsmall.le
  obtain ⟨q,hq,hq',ht,ht',hQ,hr'⟩ := hf.choose hl hc (n := s.n) s.positive hh hR hr
  apply hs
  have hi : p/2*s.N ≤ I.card := by linarith [mul_pos hp s.positive]
  refine Set.mem_iUnion.mpr ⟨q,ht,ht',v,hv,I,hi,
    hf.count hl hL (half_pos hp) P.ha hc I d hq hq',?_⟩
  have hh' : 1 ≤ (q.val:ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (show 0 < q.val by exact_mod_cast hq)
  exact to_points hl hL (half_pos hp) hd hi hv.2.1 hf.1 s.positive hh' hQ hr' he r

end TwoPoint.Uniform.Many
