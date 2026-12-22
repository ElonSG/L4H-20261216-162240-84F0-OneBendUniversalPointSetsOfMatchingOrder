import CanonicalUniversal
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.Norm

namespace MonotoneBook

open Set Function
open scoped unitInterval
open Papers.arxiv_2410_12083

/-- The five conditions are the definition of `SimpleGraph.IsPlanarDrawing`
in PaperLib/Topology/JordanCurve/PlanarGraph/Basic.lean at 73c76b4. The local
name avoids importing the unported PaperLib dependency closure. -/
def PathDrawing {V : Type} (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)) : Prop :=
  Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u,v) ≠ s(u',v') → Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1)

def PathPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → Path (ν u) (ν v)), PathDrawing G ν γ

noncomputable def toComplex (x : Pt45) : ℂ := ⟨x 0,x 1⟩

theorem toComplex_injective : Function.Injective toComplex := by
  intro a b h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem complex_segment (a b : Pt45) (t : unitInterval) :
    Path.segment (toComplex a) (toComplex b) t = toComplex (Path.segment a b t) := by
  change AffineMap.lineMap (toComplex a) (toComplex b) (t : ℝ) =
    toComplex (AffineMap.lineMap a b (t : ℝ))
  apply Complex.ext <;>
    simp [AffineMap.lineMap_apply_module, toComplex, PiLp.add_apply, PiLp.smul_apply]

/-- A strict straight-line drawing gives the exact five conditions of the
published complex-path planarity definition. -/
theorem path_planar_of_straight {n : ℕ} {G : SimpleGraph (Fin n)} (h : planar45 G) : PathPlanar G := by
  obtain ⟨p,hp⟩ := h
  let ν := toComplex ∘ p
  let γ : ∀ ⦃u v : Fin n⦄, G.Adj u v → Path (ν u) (ν v) := fun {u v} _ => Path.segment (ν u) (ν v)
  have hinj : Injective ν := toComplex_injective.comp hp.1.1
  have hpath {u v : Fin n} (hG : G.Adj u v) : Injective (Path.segment (p u) (p v)) :=
    Path.segment_injective_of_ne (fun e => hG.ne (hp.1.1 e))
  have hno {u v : Fin n} (hG : G.Adj u v) (w : Fin n) : ν w ∉ γ hG '' Ioo (0 : unitInterval) 1 := by
    rintro ⟨t,ht,he⟩
    have hback : Path.segment (p u) (p v) t = p w := by
      apply toComplex_injective
      rw [← complex_segment]
      exact he
    have hm : p w ∈ segment ℝ (p u) (p v) := by
      rw [← Path.range_segment]
      exact ⟨t,hback⟩
    rcases hp.2 u v hG w hm with rfl|rfl
    · have hzero : t = 0 := hpath hG (by simpa using hback)
      exact (ne_of_gt ht.1) hzero
    · have hone : t = 1 := hpath hG (by simpa using hback)
      exact (ne_of_lt ht.2) hone
  refine ⟨ν,γ,hinj,?_,?_,@hno,?_⟩
  · intro u v huv
    exact Path.segment_injective_of_ne (fun e => huv.ne (hinj e))
  · intro u v huv
    simp [γ,Path.range_segment,segment_symm]
  · intro u v x y huv hxy hne
    apply Set.disjoint_left.2
    intro z hz hz'
    obtain ⟨t,ht,he⟩ := hz
    obtain ⟨s,hs,he'⟩ := hz'
    have hback : Path.segment (p u) (p v) t = Path.segment (p x) (p y) s := by
      apply toComplex_injective
      rw [← complex_segment,← complex_segment]
      exact he.trans he'.symm
    have hleft : Path.segment (p u) (p v) t ∈ segment ℝ (p u) (p v) := by
      rw [← Path.range_segment]; exact ⟨t,rfl⟩
    have hright : Path.segment (p u) (p v) t ∈ segment ℝ (p x) (p y) := by
      rw [hback,← Path.range_segment]; exact ⟨s,rfl⟩
    obtain ⟨w,hw,hwe⟩ := hp.1.2 u v x y huv hxy hne ⟨hleft,hright⟩
    apply hno huv w
    refine ⟨t,ht,?_⟩
    change Path.segment (toComplex (p u)) (toComplex (p v)) t = toComplex (p w)
    rw [complex_segment,← hwe]

/-- This input is precisely the existence-of-canonical-ordering theorem for
finite topological planar graphs, with the five-condition predicate expanded. -/
def TopologicalCanonicalInput : Prop :=
  ∀ n (G : SimpleGraph (Fin n)), 3 ≤ n → PathPlanar G →
    ∃ T : SimpleGraph (Fin n), G ≤ T ∧ Nonempty (CanonicalOrdering T)

theorem universal_of_topological_canonical (h : TopologicalCanonicalInput) : wishpool_target_prop := by
  apply universal_of_canonical_input
  intro n G hn hG
  exact h n G hn (path_planar_of_straight hG)

#print axioms path_planar_of_straight
#print axioms universal_of_topological_canonical

end MonotoneBook
