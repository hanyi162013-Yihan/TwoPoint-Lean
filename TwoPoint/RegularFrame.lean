import TwoPoint.ReturnNet
import TwoPoint.DualBudget

/-! The three frequency regions of Lemma 12.3. Regularity is tested on
unscaled rows. The lower bound parameter m is a squared singular value. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {d r : ℕ} {B N K m a τ δ t b : ℝ} {G : Fin d → Vec r}

def FrameRegular (N K m : ℝ) (G : Fin d → Vec r) :=
  (∀ i, ‖G i‖ ≤ K) ∧ (∀ v : Vec r, m*N*‖v‖^2 ≤ ∑ i, ⟪G i,v⟫^2)

theorem frameRegular_closed (N K m : ℝ) :
    IsClosed {G : Fin d → Vec r | FrameRegular N K m G} := by
  unfold FrameRegular
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
    (isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))

def scaleFrame (N : ℝ) (G : Fin d → Vec r) := fun i => (√N)⁻¹ • G i
def freqScale (z : ℝ × ℝ) := |z.1-z.2| * fourierUnit
def baseRate (B m : ℝ) := jointRate B*m*(fourierUnit/2)^2

theorem baseRate_pos (B : ℝ) (hm : 0 < m) : 0 < baseRate B m := by
  have := jointRate_pos B
  have := fourierUnit_pos
  unfold baseRate
  positivity

theorem freqScale_bounds {z : ℝ × ℝ} (hz : z ∈ dilationSet B) :
    fourierUnit/2 ≤ freqScale z ∧ freqScale z ≤ 2*upperScale B*fourierUnit := by
  unfold freqScale
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hz.1 fourierUnit_pos.le],
    mul_le_mul_of_nonneg_right hz.2 fourierUnit_pos.le⟩

theorem torSq_freq (G : Fin d → Vec r) (z : ℝ × ℝ) (g : Vec r) (N t : ℝ) :
    torSq (dilate z (dualRow (scaleFrame N G) t g)) =
      returnLoss ((freqScale z/(t*√N)) • g) G := by
  unfold returnLoss
  congr 1
  funext i
  simp only [dilate,dualRow,scaleFrame,real_inner_smul_right,freqScale]
  rw [real_inner_comm g (G i)]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem FrameRegular.near (hG : FrameRegular N K m G) (hK : 0 < K) (hm : 0 < m)
    (hN : 0 < N) (ht : 0 < t) {z : ℝ × ℝ} (hz : z ∈ dilationSet B) (g : Vec r)
    (hg : ‖(freqScale z/(t*√N)) • g‖ ≤ 1/(2*K)) :
    baseRate B m/t^2*‖g‖^2 ≤ jointRate B*returnLoss ((freqScale z/(t*√N)) • g) G := by
  let v := (freqScale z/(t*√N)) • g
  have he (i : Fin d) : tor ⟪G i,v⟫^2 = ⟪G i,v⟫^2 := by
    rw [tor_small,sq_abs]
    apply (abs_real_inner_le_norm _ _).trans
    apply (mul_le_mul (hG.1 i) hg (norm_nonneg _) hK.le).trans
    exact le_of_eq (by field_simp)
  change _ ≤ jointRate B * (∑ i, tor ⟪G i,v⟫^2)
  simp_rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hG.2 v) (jointRate_pos B).le)
  unfold baseRate v
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow (freqScale z),mul_pow,sq_sqrt hN.le]
  have hu := fourierUnit_pos
  have hc := jointRate_pos B
  have hz' := pow_le_pow_left₀ (by positivity) (freqScale_bounds hz).1 2
  apply le_trans (b := jointRate B * m * (freqScale z)^2/t^2*‖g‖^2)
  · gcongr
  · exact le_of_eq (by field_simp)

theorem freqScale_tail (hN : 64 ≤ N) (hb : b ≤ 1/2)
    (ht : err b N ≤ t) (hn : 2*upperScale B*fourierUnit ≤ N/4)
    {z : ℝ × ℝ} (hz : z ∈ dilationSet B) (g : Vec r)
    (hg : exp N < ‖(freqScale z/(t*√N)) • g‖) : N ≤ ‖g‖^2/4 := by
  have hp : 0 < N := by linarith
  have h₁ := freqScale_bounds hz
  have h₂ : 0 < freqScale z := (half_pos fourierUnit_pos).trans_le h₁.1
  have h₃ := (err_pos _ _).trans_le ht
  rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,lt_div_iff₀
    (by positivity)] at hg
  have he : 1 ≤ √N := Real.one_le_sqrt.mpr (by linarith)
  by_contra! h
  have h₄ : ‖g‖ ≤ N/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  have h₅ : N/4 ≤ exp (N/4) := by linarith [add_one_le_exp (N/4)]
  have hu := mul_le_mul (h₁.2.trans (hn.trans h₅)) (h₄.trans h₅)
    (norm_nonneg _) (exp_pos _).le
  have hl := mul_le_mul_of_nonneg_left (ht.trans
    (le_mul_of_one_le_right h₃.le he)) (exp_pos N).le
  rw [err,← exp_add] at hl
  rw [← exp_add] at hu
  exact (exp_le_exp.mpr (show N/4+N/4 ≤ N + -b*N by nlinarith)).not_gt
    (lt_of_le_of_lt hl (hg.trans_le hu))
end TwoPoint
