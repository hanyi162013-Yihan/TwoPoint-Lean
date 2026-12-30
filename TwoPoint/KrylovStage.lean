import TwoPoint.BlockPropagation
/-! A stage of the finite-difference argument. The corner condition
tracks the original event. The lower bound tracks the leading term. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.Uniform
variable {B : ℝ} (m : Sample B)

structure Stage (P : Operator m.n → Prop) (v : Vec m.n) (p : ℕ → Vec m.n)
    (k : ℕ) (U J : Finset (Fin m.n)) (r t : ℝ) where
  E : Set m.Ω
  D : m.Ω → List (Operator m.n)
  u : m.Ω → Vec J.card
  subset : J ⊆ U
  measurable : MeasurableSet E
  mass : r < m.μ.real E
  continuous : Continuous u
  fixed : ∀ x y, Agree m U x y → D x = D y
  size : ∀ x, (D x).length = k
  support : ∀ x L, Disjoint L U → untouched (D x) L
  vertices : ∀ x ∈ E, corners P (D x) (m.normalized x)
  value : ∀ x, cut J (mixDiff (D x) (monic v p k) (m.normalized x)) = u x
  lower : ∀ x ∈ E, t ≤ ‖u x‖

variable {m} {P : Operator m.n → Prop} {v : Vec m.n} {p : ℕ → Vec m.n}
  {k : ℕ} {U I J : Finset (Fin m.n)} {r t : ℝ}

theorem initial_stage (p : ℕ → Vec m.n) (hE : MeasurableSet {x | P (m.normalized x)})
    (he : r < m.μ.real {x | P (m.normalized x)}) (ht : t ≤ ‖cut J v‖) :
    Nonempty (Stage m P v p 0 J J r t) :=
  ⟨⟨_,fun _ => [],fun _ => cut J v,Subset.rfl,hE,he,continuous_const,fun _ _ _ => rfl,
    fun _ => rfl,fun _ _ _ _ h => by simp at h,fun _ h => h,fun _ => rfl,fun _ _ => ht⟩⟩

def gain (B N : ℝ) (l : ℕ) := blockRate B*√((l:ℝ)/N)

def Stage.failure (s : Stage m P v p k U J r t) (I : Finset (Fin m.n)) :=
  {z : m.Ω × m.Ω | ‖propagate m I J z.1 z.2 (s.u z.1)‖ ≤
    gain B m.N I.card*‖s.u z.1‖}

theorem Stage.failure_measurable (s : Stage m P v p k U J r t) (I : Finset (Fin m.n)) :
    MeasurableSet (s.failure I) :=
  measurableSet_le (propagate_continuous m I J s.continuous).norm.measurable
    (measurable_const.mul (s.continuous.norm.measurable.comp measurable_fst))

def Stage.nextEvent (s : Stage m P v p k U J r t) (I : Finset (Fin m.n)) (y : m.Ω) :=
  {x | x ∈ s.E ∧ refresh m I J (x,y) ∈ s.E ∧ (x,y) ∉ s.failure I}

theorem Stage.next_measurable (s : Stage m P v p k U J r t) (I : Finset (Fin m.n)) (y : m.Ω) :
    MeasurableSet (s.nextEvent I y) := by
  have hf : Measurable (fun x : m.Ω => (x,y)) := measurable_id.prodMk measurable_const
  exact s.measurable.inter ((s.measurable.preimage ((refresh_law m I J).measurable.comp
    hf)).inter ((s.failure_measurable I).preimage hf).compl)

theorem Stage.next_exists (s : Stage m P v p k U J r t) (hi : Disjoint I U)
    (hr : 0 < r) (ht : 0 < t) (hb : err (blockRate B) I.card ≤ r^2/16) :
    ∃ y, r^2/16 < m.μ.real (s.nextEvent I y) := by
  apply choose_refresh (refresh_law m I J) (refresh_twice m I J) s.measurable hr s.mass
    (s.failure_measurable I)
  intro x hx
  exact (propagate_tail m I J (Disjoint.mono_right s.subset hi) x
    (norm_pos_iff.mp (ht.trans_le (s.lower x hx)))).trans hb

def Stage.nextD (s : Stage m P v p k U J r t) (I : Finset (Fin m.n)) (y x : m.Ω) :=
  increment m I J x y :: s.D x

theorem Stage.next_fixed (s : Stage m P v p k U J r t) (I : Finset (Fin m.n)) (y : m.Ω) :
    ∀ x z, Agree m (I ∪ U) x z → s.nextD I y x = s.nextD I y z := by
    intro x z hz
    have hu : Agree m U x z := fun i h j hj => hz i (mem_union_right _ h) j (mem_union_right _ hj)
    unfold nextD
    rw [s.fixed x z hu,increment_agree m I J y s.subset hz]

theorem Stage.next_support (s : Stage m P v p k U J r t) (I : Finset (Fin m.n)) (y : m.Ω) :
    ∀ x L, Disjoint L (I ∪ U) → untouched (s.nextD I y x) L := by
    intro x L hL T hT w
    obtain ⟨h₁,h₂⟩ := disjoint_union_right.mp hL
    rcases List.mem_cons.mp hT with rfl|h
    · exact increment_cut m I J h₁ (Disjoint.mono_right s.subset h₂) x y w
    exact s.support x L h₂ T h w

theorem Stage.next_vertices (s : Stage m P v p k U J r t) (hi : Disjoint I U) (y : m.Ω) :
    ∀ x ∈ s.nextEvent I y, corners P (s.nextD I y x) (m.normalized x) := by
    intro x hx
    unfold nextD
    apply corners_cons _ (s.vertices x hx.1)
    rw [increment,add_comm,sub_add_cancel,s.fixed x _ (agree_refresh m I J hi.symm x y)]
    exact s.vertices _ hx.2.1

theorem Stage.next_value (s : Stage m P v p k U J r t) (hi : Disjoint I U) (y : m.Ω) :
    ∀ x, cut I (mixDiff (s.nextD I y x) (monic v p (k+1)) (m.normalized x)) =
      propagate m I J x y (s.u x) := by
    have hd := Disjoint.mono_right s.subset hi
    intro x
    unfold nextD
    rw [last_difference (s.support x I hi) (s.size x),propagate_eq m I J hd,s.value]

theorem Stage.next_lower (s : Stage m P v p k U J r t) (I : Finset (Fin m.n)) (y : m.Ω) :
    ∀ x ∈ s.nextEvent I y, gain B m.N I.card*t ≤ ‖propagate m I J x y (s.u x)‖ := by
  intro x hx
  have h : gain B m.N I.card*‖s.u x‖ < ‖propagate m I J x y (s.u x)‖ := lt_of_not_ge hx.2.2
  exact (mul_le_mul_of_nonneg_left (s.lower x hx.1)
    (mul_nonneg (blockRate_pos B).le (sqrt_nonneg _))).trans h.le

theorem Stage.next_cont (s : Stage m P v p k U J r t) (I : Finset (Fin m.n)) (y : m.Ω) :
    Continuous (fun x => propagate m I J x y (s.u x)) := by
  have hf : Continuous (fun x : m.Ω => (x,y)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using (propagate_continuous m I J s.continuous).comp hf

theorem Stage.next_size (s : Stage m P v p k U J r t) (I : Finset (Fin m.n)) (y : m.Ω) :
    ∀ x, (s.nextD I y x).length = k+1 :=
  fun x => congrArg Nat.succ (s.size x)

theorem Stage.advance (s : Stage m P v p k U J r t) (hi : Disjoint I U)
    (hr : 0 < r) (ht : 0 < t) (hb : err (blockRate B) I.card ≤ r^2/16) :
    Nonempty (Stage m P v p (k+1) (I ∪ U) I (r^2/16) (gain B m.N I.card*t)) := by
  obtain ⟨y,hy⟩ := s.next_exists hi hr ht hb
  exact ⟨⟨s.nextEvent I y,s.nextD I y,fun x => propagate m I J x y (s.u x),Finset.subset_union_left,
    s.next_measurable I y,hy,s.next_cont I y,
    s.next_fixed I y,s.next_size I y,s.next_support I y,s.next_vertices hi y,s.next_value hi y,
    s.next_lower I y⟩⟩

theorem Stage.contradiction {R : ℝ}
    (s : Stage m (fun H => ‖monic v p k H‖ ≤ R) v p k U J r t)
    (hr : 0 < r) (ht : 2^k*R < t) : False := by
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero
    (show m.μ s.E ≠ 0 from fun he => by have := hr.trans s.mass; simp [Measure.real,he] at this)
  have h := corners_bound (s.vertices x hx)
  rw [s.size] at h
  have hl := s.lower x hx
  rw [← s.value] at hl
  exact ht.not_ge (hl.trans ((cut_le _ _).trans h))
end TwoPoint.Uniform
