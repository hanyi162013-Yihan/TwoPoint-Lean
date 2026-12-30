import TwoPoint.Monic
import TwoPoint.Resampling
import TwoPoint.Exposed
/-! A perturbation supported on one rectangular pair of blocks. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.Uniform
variable {B : ℝ} {n : ℕ}

def cross (I J : Finset (Fin n)) (p : Fin n × Fin n) :=
  (p.1 ∈ I ∧ p.2 ∈ J) ∨ (p.2 ∈ I ∧ p.1 ∈ J)

theorem cross_order (I J : Finset (Fin n)) (i j : Fin n) :
    cross I J (min i j,max i j) ↔ cross I J (i,j) := by
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h]
  exact or_comm

open scoped Classical
variable (m : Sample B) (I J : Finset (Fin m.n))

def refresh (p : m.Ω × m.Ω) : m.Ω :=
  fun ij => if cross I J ij then p.2 ij else p.1 ij

theorem refresh_twice (x y z : m.Ω) :
    refresh m I J (refresh m I J (x,y),z) = refresh m I J (x,z) := by
  ext ij
  unfold refresh
  split <;> simp_all

theorem refresh_law : MeasurePreserving (refresh m I J) (m.μ.prod m.μ) m.μ := by
  let f := fun ij (z : ℝ × ℝ) => if cross I J ij then z.2 else z.1
  have hf (ij) : MeasurePreserving (f ij) m.law.copies m.law.μ := by
    by_cases h : cross I J ij
    · simpa [f,h] using (measurePreserving_snd (μ := m.law.μ) (ν := m.law.μ))
    simpa [f,h] using (measurePreserving_fst (μ := m.law.μ) (ν := m.law.μ))
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m.n × Fin m.n)
    (fun _ => m.law.μ) (fun _ => m.law.μ)).symm
  exact (measurePreserving_pi _ _ hf).comp he

def increment (x y : m.Ω) := m.normalized (refresh m I J (x,y)) - m.normalized x

theorem increment_apply (x y : m.Ω) (v : Vec m.n) (i : Fin m.n) :
    increment m I J x y v i =
      (√m.N)⁻¹ * ∑ j, (if cross I J (i,j) then m.matrix y i j-m.matrix x i j else 0)*v j := by
  change (√m.N)⁻¹*(∑ j, m.matrix (refresh m I J (x,y)) i j*v j) -
    (√m.N)⁻¹*(∑ j, m.matrix x i j*v j) = _
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  change (if cross I J (min i j,max i j) then m.matrix y i j else m.matrix x i j)*v j - _ = _
  simp only [cross_order]
  split <;> ring

theorem increment_cut {L : Finset (Fin m.n)} (hi : Disjoint L I) (hj : Disjoint L J)
    (x y : m.Ω) (v : Vec m.n) :
    cut L (increment m I J x y v) = 0 := by
  ext i
  rw [cut_apply,increment_apply]
  have h₁ := disjoint_left.mp hi (idx_mem L i)
  have h₂ := disjoint_left.mp hj (idx_mem L i)
  simp [cross,h₁,h₂]

def rectangle (x : m.Ω) (i : Fin I.card) (j : Fin J.card) :=
  m.matrix x (idx I i) (idx J j)

theorem rectangle_law (h : Disjoint I J) :
    MeasurePreserving (rectangle m I J) m.μ (rows m.law (Fin I.card) (Fin J.card)) := by
  let e : Fin I.card × Fin J.card → Fin m.n × Fin m.n := fun p =>
    (min (idx I p.1) (idx J p.2),max (idx I p.1) (idx J p.2))
  have he : Function.Injective e := by
    let a : Fin I.card → I := fun i => ⟨idx I i,idx_mem _ _⟩
    let b : Fin J.card → ↥Iᶜ := fun i =>
      ⟨idx J i,mem_compl.mpr (disjoint_left.mp h.symm (idx_mem J i))⟩
    intro p q hp
    have h' : (a p.1,b p.2) = (a q.1,b q.2) := cross_injective I hp
    exact Prod.ext ((idx I).injective (congrArg (fun z => z.1.val) h'))
      ((idx J).injective (congrArg (fun z => z.2.val) h'))
  exact (row_curry m.law).comp (iid_coordinates m.law ⟨e,he⟩)

theorem continuous_rect : Continuous (rectangle m I J) := by
  change Continuous (fun x : m.Ω => fun i j =>
    x (min (idx I i) (idx J j),max (idx I i) (idx J j)))
  fun_prop
end TwoPoint.Uniform
