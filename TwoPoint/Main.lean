import TwoPoint.Intervals
import TwoPoint.Full

/-! Main implications, with all remaining inputs visible in the type.
No field of Inputs is an axiom or an instance. -/
noncomputable section
namespace TwoPoint

/-- K is the positive normalized endpoint, equal to 2-κ in the bulk.
r records the deterministic cost n^r before the separation factor. -/
def Window (r : ℕ) (K : ℝ) := 0 < K ∧ ((r = 0 ∧ K < 2) ∨ r = 1)

/-- The inputs still required for an unconditional Wigner theorem. -/
structure Inputs (B : ℝ) : Prop where
  norm : ∃ K : ℝ, 0 < K ∧ NormBound B K
  like : LikeBound B
  bulkSeed : ∀ K : ℝ, 0 < K → K < 2 → Rate (single B K 0) (8/15) 2
  boundedSeed : ∀ K : ℝ, 0 < K → StartOne B K
  equalRadii : ∀ K : ℝ, 0 < K → StartTwo B K
  singleStep : ∀ r K K', Window r K → Window r K' → K < K' →
    Transfer (single B K' r) (single B K r)
  doubleStep : ∀ r K K', Window r K → Window r K' → K < K' →
    Transfer (double B K' r) (double B K r)

variable {B K : ℝ} {r : ℕ}

theorem margins (h : Window r K) :
    ∃ f : ℕ → ℝ, f 6 = K ∧ (∀ i ≤ 6, Window r (f i)) ∧
      ∀ i < 6, f (i+1) < f i := by
  obtain ⟨hK,hcase⟩ := h
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ (r = 0 → K+6*δ < 2) := by
    rcases hcase with ⟨_,hk⟩|hr
    · exact ⟨(2-K)/12,by linarith,by intro; linarith⟩
    · exact ⟨1,zero_lt_one,by omega⟩
  refine ⟨fun i => K+(6-(i:ℝ))*δ,by norm_num,?_,?_⟩
  · intro i hi
    have hi' : (i:ℝ) ≤ 6 := by exact_mod_cast hi
    constructor
    · nlinarith
    · rcases hcase with ⟨hr,_⟩|hr
      · exact Or.inl ⟨hr,by nlinarith [hδ' hr, Nat.cast_nonneg (α := ℝ) i]⟩
      · exact Or.inr hr
  · intro i _
    push_cast
    linarith

theorem bootstrap {F : ℝ → Family B} {a : ℝ} {k : ℕ}
    (win : Window r K) (valid : ∀ x, Valid (F x))
    (step : ∀ x y, Window r x → Window r y → x < y → Transfer (F y) (F x))
    (ha : 0 < a) (ha' : gain (gain (gain (gain (gain (gain a))))) = 1)
    (seed : ∀ x, Window r x → Rate (F x) a k) : Rate (F K) 1 (k+36) := by
  obtain ⟨f,hf,hwin,hlt⟩ := margins win
  rw [← hf]
  exact iterate_six (fun i => F (f i)) (fun _ _ => valid _)
    (fun i hi => step _ _ (hwin _ hi) (hwin _ hi.le) (hlt _ hi)) ha ha' (seed _ (hwin 0 (by decide)))

theorem one_point (I : Inputs B) (win : Window r K) : One B K (r*38) := by
  apply single_linear
  refine bootstrap (F := fun x => single B x r) (k := 2) win
    (fun _ => single_valid) (I.singleStep r) (by norm_num : (0:ℝ) < 8/15) one_six ?_
  rintro x ⟨hx,⟨rfl,hx'⟩|rfl⟩
  · exact I.bulkSeed x hx hx'
  · exact bounded_start (I.boundedSeed x hx)

theorem two_point (I : Inputs B) (win : Window r K) :
    ProductBound B K (r*(r*38+36)) (r*38+36) := by
  apply double_linear
  refine bootstrap (F := fun x => double B x r) win (fun _ => double_valid)
    (I.doubleStep r) (by norm_num : (0:ℝ) < 1/2) pair_six ?_
  intro x hx
  apply double_start
  have hr : r*(r*38) = r*38 := by rcases hx.2 with ⟨rfl,_⟩|rfl <;> decide
  rw [hr]
  exact one_point I hx

theorem proposition11 (I : Inputs B) : Proposition11 B :=
  ⟨fun κ hκ hk => one_point I (r := 0) ⟨by linarith,Or.inl ⟨rfl,by linarith⟩⟩,
   fun _K hK => one_point I (r := 1) ⟨hK,Or.inr rfl⟩⟩

theorem theorem12 (I : Inputs B) : Theorem12 B :=
  fun κ hκ hk => two_point I (r := 0) ⟨by linarith,Or.inl ⟨rfl,by linarith⟩⟩

theorem theorem14 (I : Inputs B) : Theorem14 B :=
  fun _K hK => two_point I (r := 1) ⟨hK,Or.inr rfl⟩

def Results (B : ℝ) := Proposition11 B ∧ Theorem12 B ∧ Corollary13 B ∧
  Theorem14 B ∧ Corollary15 B ∧ Corollary16 B

theorem from_inputs (I : Inputs B) : Results B := by
  obtain ⟨K,hK,N⟩ := I.norm
  have T := theorem12 I
  have S := corollary13 T
  exact ⟨proposition11 I, T, S, theorem14 I,
    corollary15 T hK.le N I.like (I.boundedSeed K hK) (I.equalRadii K hK),
    corollary16 S⟩

end TwoPoint
