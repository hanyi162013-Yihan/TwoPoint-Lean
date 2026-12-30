import TwoPoint.HornerBounds
import TwoPoint.Incompressible
/-! A finite net for both coefficient strings. The leading vector may
also move a fixed distance. This allows a subsequent net on sparse supports. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint.Uniform
variable {B C D η : ℝ} {n k : ℕ}

def CoeffBound (k : ℕ) (D : ℝ) (f : ℕ → ℝ) := ∀ i < k, |f i| ≤ D

theorem sequence_net (k : ℕ) (D : ℝ) (hη : 0 < η) :
    ∃ N : Finset (ℕ → ℝ), ∀ f, CoeffBound k D f → ∃ g ∈ N, ∀ i < k, |f i-g i| ≤ η := by
  classical
  obtain ⟨S,hS⟩ := scalar_net D hη
  let extend := fun g : Fin k → S => fun i : ℕ => if h : i < k then (g ⟨i,h⟩).val else 0
  refine ⟨univ.image extend,?_⟩
  intro f hf
  have hh (i : Fin k) : ∃ a : S, |f i-a.val| ≤ η := by
    obtain ⟨a,ha,h⟩ := hS (f i) (hf i i.isLt)
    exact ⟨⟨a,ha⟩,h.le⟩
  choose g hg using hh
  refine ⟨extend g,mem_image.mpr ⟨g,mem_univ _,rfl⟩,fun i hi => ?_⟩
  simpa [extend,hi] using hg ⟨i,hi⟩

def testPoly (H : Operator n) (k : ℕ) (v w : Vec n) (f g : ℕ → ℝ) :=
  power H v k + low H v f k + low H w g k

theorem vector_move {v u w : Vec n} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hD : 0 < D) (he : 0 < η) (hv : ‖v-u‖ ≤ 3*η) {a b s t : ℝ}
    (ha : |a| ≤ D) (hs : |a-s| ≤ η) (ht : |b-t| ≤ η) :
    ‖a • v+b • w-(s • u+t • w)‖ ≤ (3*D+3)*η := by
  rw [show a • v+b • w-(s • u+t • w) = a • (v-u)+(a-s) • u+(b-t) • w by module]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    hu,hw,mul_one,mul_one]
  linarith [mul_le_mul ha hv (norm_nonneg _) hD.le]

def badPoly (m : Sample B) (k : ℕ) (C D η : ℝ) (w u : Vec m.n) : Set m.Ω :=
  {x | (∀ y, ‖m.normalized x y‖ ≤ C*‖y‖) ∧
    ∃ v f g, ‖v-u‖ ≤ 3*η ∧ CoeffBound k D f ∧ CoeffBound k D g ∧
      ‖testPoly (m.normalized x) k v w f g‖ ≤ η}

theorem bad_poly_tail (B : ℝ) (k : ℕ) (hC : 0 < C) (hD : 0 < D) :
    ∃ η A a : ℝ, 0 < η ∧ 0 ≤ A ∧ 0 < a ∧
    ∀ᶠ N : ℝ in atTop, ∀ m : Sample B, m.N = N → ∀ w u : Vec m.n, ‖w‖ = 1 → ‖u‖ = 1 →
      m.μ.real (badPoly m k C D η w u) ≤ A*err a N := by
  classical
  obtain ⟨ρ,a,hr,ha,hh⟩ := monic_tail B k
  let η := ρ/(1+(C+1)^k*(3*D+3))
  have he : 0 < η := by unfold η; positivity
  obtain ⟨S,hS⟩ := sequence_net k D he
  let L := S ×ˢ S
  refine ⟨η,L.card*16,a,he,by positivity,ha,?_⟩
  filter_upwards [hh] with N hN
  rintro m rfl w u hw hu
  let F := fun z : (ℕ → ℝ) × (ℕ → ℝ) =>
    {x | ‖monic u (fun i => z.1 i • u+z.2 i • w) k (m.normalized x)‖ ≤ ρ}
  rw [mul_assoc]
  apply le_trans _ (finite_event_bound L F (fun z _ => hN m rfl u hu _))
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨hH,v,f,g,hv,hf,hg,h⟩
  obtain ⟨s,hs,hs'⟩ := hS f hf
  obtain ⟨t,ht,ht'⟩ := hS g hg
  refine Set.mem_iUnion₂.mpr ⟨(s,t),mem_product.mpr ⟨hs,ht⟩,?_⟩
  have hp := monic_move (k := k) (p := fun i => f i • v+g i • w)
    (q := fun i => s i • u+t i • w) hC
    (by positivity : 0 ≤ (3*D+3)*η) hH (hv.trans (by nlinarith))
    (fun i hi => vector_move hu hw hD he hv (hf i hi) (hs' i hi) (ht' i hi))
  rw [horner] at hp
  have heq : η+(C+1)^k*((3*D+3)*η) = ρ := by
    rw [← mul_assoc,← one_add_mul]
    exact mul_div_cancel₀ _ (by positivity)
  exact (norm_le_norm_add_norm_sub (testPoly (m.normalized x) k v w f g) _).trans ((add_le_add h hp).trans_eq heq)
end TwoPoint.Uniform
