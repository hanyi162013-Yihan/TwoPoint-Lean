import TwoPoint.ColumnEvent

/-! The row averaging inequality (2.3) with the actual minor law.
A single location is obtained by repeating its constraints. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.Sample
variable {B : ℝ} (s m : Sample B)

theorem sample_eq (hn : s.n = m.n) (hl : s.law = m.law) : s = m := by
  cases s
  cases m
  simp_all

def commonCheck (N b l r δ ε : ℝ) := s.columnCheck N b l δ ∩ s.columnCheck N b r ε
theorem commonCheck_measurable (N b l r δ ε : ℝ) :
    MeasurableSet (s.commonCheck N b l r δ ε) :=
  (s.columnCheck_measurable _ _ _ _).inter (s.columnCheck_measurable _ _ _ _)

theorem basis_eigen (ω : s.Ω) (i : Fin s.n) :
    s.normalized ω (s.basis ω i) = ((√s.N)⁻¹*s.ev ω i) • s.basis ω i := by
  change (√s.N)⁻¹ • s.op ω (s.basis ω i) = _
  rw [s.op_basis,smul_smul]

theorem pair_deletion (hn : m.n+1 = s.n) (hl : m.law = s.law) (b l r δ ε : ℝ) :
    s.μ.real (s.pair (√s.N*l) (√s.N*r) δ ε) ≤
      s.μ.real {ω | ¬ Delocalized (s.normalized ω) b} +
      4/3*m.dataLaw.real (m.commonCheck s.N b l r δ ε) := by
  have hk : ∀ k : Fin s.n, 0 < (keep k).card := by
    intro k
    rw [keep_card,← hn,Nat.add_sub_cancel]
    exact m.pos
  let R := fun k => s.deletedData k ⁻¹'
    (s.blockSample (hk k)).commonCheck s.N b l r δ ε
  have hm : ∀ k, MeasurableSet (R k) := fun k =>
    ((s.blockSample (hk k)).commonCheck_measurable _ _ _ _ _ _).preimage
      (s.deletedData_law k (hk k)).measurable
  have hR : ∀ k, s.μ.real (R k) ≤ m.dataLaw.real (m.commonCheck s.N b l r δ ε) := by
    intro k
    have he : s.blockSample (hk k) = m := by
      refine sample_eq (s.blockSample (hk k)) m ?_ hl.symm
      change (keep k).card = m.n
      rw [keep_card,← hn,Nat.add_sub_cancel]
    apply (preimage_prob (s.deletedData_law k (hk k)) _ (measure_ne_top _ _)).trans
    change (s.blockSample (hk k)).dataLaw.real ((s.blockSample (hk k)).commonCheck _ _ _ _ _ _) ≤ _
    rw [he]
  apply (average_rows s.μ s.pos (E := {ω | ¬ Delocalized (s.normalized ω) b})
    R hm (by norm_num : (0:ℝ) < 3/4) hR ?_).trans
  · exact le_of_eq (by ring)
  · rintro ω ⟨⟨i,hi⟩,⟨j,hj⟩⟩ he
    have hd : Delocalized (s.normalized ω) b := not_not.mp he
    have hi' := hd _ ((s.basis ω).norm_eq_one i) _ (s.basis_eigen ω i)
    have hj' := hd _ ((s.basis ω).norm_eq_one j) _ (s.basis_eigen ω j)
    let S := fun u : Fin s.n => univ.filter (fun k => b/√s.N ≤ |s.basis ω u k|)
    have hs : 3*s.n ≤ 4*(S i ∩ S j).card := common_rows _ _ hi' hj'
    have hs' : 3*s.N ≤ 4*((S i ∩ S j).card:ℝ) := by exact_mod_cast hs
    refine ⟨S i ∩ S j,by unfold N at *; linarith,?_⟩
    intro k hk'
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hk'
    exact ⟨s.deleted_check k (hk k) ω i hi (mem_filter.mp h₁).2,
      s.deleted_check k (hk k) ω j hj (mem_filter.mp h₂).2⟩

theorem single_deletion (hn : m.n+1 = s.n) (hl : m.law = s.law) (b l δ : ℝ) :
    s.μ.real (s.hit (√s.N*l) δ) ≤
      s.μ.real {ω | ¬ Delocalized (s.normalized ω) b} +
      4/3*m.dataLaw.real (m.columnCheck s.N b l δ) := by
  simpa only [pair,commonCheck,Set.inter_self] using s.pair_deletion m hn hl b l l δ δ
end TwoPoint.Sample
