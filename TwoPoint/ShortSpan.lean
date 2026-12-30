import TwoPoint.SwapDecay
import TwoPoint.Exchange
/-! The solution spans in (2.1). Absorb the linear-combination
coefficient into each generator, allowing zero summands. -/
noncomputable section
open MeasureTheory Real Finset Filter Set
namespace TwoPoint.Uniform
variable {n q r : ℕ} {K b c : ℝ} {H : Operator n} {w u v : Vec n}

def Summand (H : Operator n) (w : Vec n) (K : ℝ) (u : Vec n) :=
  ∃ a t : ℝ, |a| ≤ K ∧ H u = a • u+t • w

def generated (H : Operator n) (w : Vec n) (K : ℝ) (q : ℕ) : Set (Vec n) :=
  {u | ∃ f : Fin q → Vec n, (∀ i, Summand H w K (f i)) ∧ ∑ i, f i = u}

theorem Summand.smul (h : Summand H w K u) (s : ℝ) : Summand H w K (s • u) := by
  obtain ⟨a,t,ha,he⟩ := h
  exact ⟨a,s*t,ha,by rw [map_smul,he,smul_add,smul_comm s a,smul_smul s t]⟩

theorem Summand.solution (h : Summand H w K u) (hu : u ≠ 0) :
    Solution H w (‖u‖⁻¹ • u) K := by
  obtain ⟨a,t,ha,he⟩ := h.smul ‖u‖⁻¹
  exact ⟨unitDirection_norm hu,a,t,ha,he⟩

theorem Summand.single (h : Summand H w K u) : u ∈ generated H w K 1 :=
  ⟨fun _ => u,fun _ => h,by simp⟩

theorem short_zero (hK : 0 ≤ K) (q : ℕ) : (0 : Vec n) ∈ generated H w K q :=
  ⟨fun _ => 0,fun _ => ⟨0,0,by simpa using hK,by simp⟩,by simp⟩

theorem short_add (hu : u ∈ generated H w K q) (hv : v ∈ generated H w K r) :
    u+v ∈ generated H w K (q+r) := by
  obtain ⟨f,hf,rfl⟩ := hu
  obtain ⟨g,hg,rfl⟩ := hv
  refine ⟨Fin.append f g,?_,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hf j
    · simpa using hg j
  simp [Fin.sum_univ_add]

theorem short_mono (hK : 0 ≤ K) (h : q ≤ r) : generated H w K q ⊆ generated H w K r := by
  intro u hu
  simpa [Nat.add_sub_of_le h] using short_add hu (short_zero hK (r-q))

theorem short_smul (hu : u ∈ generated H w K q) (s : ℝ) : s • u ∈ generated H w K q := by
  obtain ⟨f,hf,rfl⟩ := hu
  exact ⟨_,fun i => (hf i).smul s,by rw [smul_sum]⟩

def Restrictions (H : Operator n) (w : Vec n) (K : ℝ) (q : ℕ) (I : Finset (Fin n))
    (d : Fin n → ℝ) (b c : ℝ) :=
  ∀ u ∈ generated H w K q, ‖u‖ ≤ exp (b*n) →
    c*min (‖u‖^2) n ≤ latticeCost I d u

theorem cost_continuous (I : Finset (Fin n)) :
    Continuous (fun p : (Fin n → ℝ) × Vec n => latticeCost I p.1 p.2) := by
  unfold latticeCost
  exact continuous_finsetSum _ (fun _ _ => (tor_lipschitz.continuous.comp
    (by fun_prop)).pow 2)

theorem Restrictions.limit {I : Finset (Fin n)} {d : Fin n → ℝ}
    (h : Restrictions H w K q I d b c) (hu : u ∈ closure (generated H w K q))
    (ht : ‖u‖ < exp (b*n)) :
    c*min (‖u‖^2) n ≤ latticeCost I d u := by
  let S := {v : Vec n | exp (b*n) ≤ ‖v‖} ∪
    {v : Vec n | c*min (‖v‖^2) n ≤ latticeCost I d v}
  have hS : IsClosed S := (isClosed_le continuous_const continuous_norm).union
    (isClosed_le (by fun_prop) ((cost_continuous I).comp (continuous_const.prodMk continuous_id)))
  have hs : generated H w K q ⊆ S :=
    fun v hv => (le_total (exp (b*n)) ‖v‖).imp_right (h v hv)
  exact (closure_minimal hs hS hu).resolve_left (not_le.mpr ht)
end TwoPoint.Uniform
