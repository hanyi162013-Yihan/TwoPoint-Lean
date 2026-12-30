import TwoPoint.KrylovStage
/-! One fresh block per degree. The loss from each intersection
squares the probability and does not depend on the dimension. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.Uniform
variable {B a t N : ℝ} {k l q : ℕ} {m : Sample B}
  {P : Operator m.n → Prop} {v : Vec m.n} {p : ℕ → Vec m.n}
  {U J : Finset (Fin m.n)}

def stageCost (a N : ℝ) (k : ℕ) := 16*err (2^k*a) N

theorem stage_pos (a N : ℝ) (k : ℕ) : 0 < stageCost a N k :=
  mul_pos (by norm_num) (err_pos _ _)

theorem cost_next : (stageCost a N k)^2/16 = stageCost a N (k+1) := by
  unfold stageCost err
  rw [mul_pow,sq (exp _),← exp_add,show -(2^k*a)*N + -(2^k*a)*N = -(2^(k+1)*a)*N by ring]
  ring

theorem Stage.iterate (s : Stage m P v p k U J (stageCost a m.N k) t)
    (ht : 0 < t) (hl : 0 < l) (ha : 0 < a) (hk : k ≤ q)
    (hu : U.card+(q-k)*l ≤ m.n) (hb : 2^q*a*m.N ≤ blockRate B*l) :
    ∃ L I, Nonempty (Stage m P v p q L I (stageCost a m.N q)
      (gain B m.N l ^ (q-k)*t)) := by
  generalize hj : q-k = j at *
  induction j generalizing k U J t with
  | zero =>
    have he : k = q := by omega
    subst k
    rw [pow_zero,one_mul]
    exact ⟨U,J,⟨s⟩⟩
  | succ j ih =>
    rw [Nat.succ_mul] at hu
    obtain ⟨I,hI,hc⟩ := exists_subset_card_eq (s := Uᶜ) (n := l)
      (by rw [card_compl,Fintype.card_fin]; omega)
    have hd : Disjoint I U := disjoint_left.mpr fun _ hi => mem_compl.mp (hI hi)
    have hd' : err (blockRate B) I.card ≤ (stageCost a m.N k)^2/16 := by
      rw [cost_next,hc]
      apply le_trans _ (le_mul_of_one_le_left (err_pos _ _).le (by norm_num : (1:ℝ) ≤ 16))
      apply exp_le_exp.mpr
      rw [neg_mul,neg_mul,neg_le_neg_iff]
      have hm := m.positive
      exact le_trans (by gcongr; norm_num; omega) hb
    obtain ⟨s'⟩ := s.advance hd (stage_pos _ _ _) ht hd'
    rw [cost_next,hc] at s'
    have hg : 0 < gain B m.N l :=
      mul_pos (blockRate_pos B) (sqrt_pos.mpr (div_pos (by exact_mod_cast hl) m.positive))
    rw [pow_succ,mul_assoc]
    apply ih s' (mul_pos hg ht) (by omega)
    · omega
    rw [card_union_of_disjoint hd,hc]; omega

theorem monic_continuous (m : Sample B) (v : Vec m.n) (p : ℕ → Vec m.n) (q : ℕ) :
    Continuous (fun x => monic v p q (m.normalized x)) := by
  induction q with
  | zero => exact continuous_const
  | succ q ih =>
    exact ((m.continuous_op_apply continuous_id ih).const_smul (√m.N)⁻¹).add continuous_const
end TwoPoint.Uniform
