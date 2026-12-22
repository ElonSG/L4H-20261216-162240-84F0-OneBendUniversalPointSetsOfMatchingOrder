import BookCanonical

namespace MonotoneBook

open OneBendLines
open Papers.arxiv_2410_12083

private def zeroSchedule (G : SimpleGraph (Fin 1)) : Schedule G where
  nonempty := by decide
  contour := fun _ => [0]
  initial := rfl
  step := by intro k hk; omega

private def twoSchedule (G : SimpleGraph (Fin 2)) : Schedule G where
  nonempty := by decide
  contour := fun k => if k = 0 then [0] else [0,1]
  initial := rfl
  step := by
    intro k hk
    have h0 : k = 0 := by omega
    subst k
    refine ⟨[],[],[],0,by simp,by simp,?_⟩
    intro w hw _
    exact Or.inl (Fin.ext (by omega))

theorem marked_small {n : ℕ} (G : SimpleGraph (Fin n)) (hn : n < 3) :
    ∃ p m, MarkedLayout G p m := by
  have hc : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · let p : Fin 0 → ℕ := Fin.val
    let m : Sym2 (Fin 0) → ℕ := fun _ => 0
    refine ⟨p,m,⟨Fin.val_injective,?_,?_,?_,?_⟩⟩ <;> intro i <;> exact Fin.elim0 i
  · exact marked_of_schedule G (zeroSchedule G)
  · exact marked_of_schedule G (twoSchedule G)

/-- It remains to obtain a canonical ordering of some spanning supergraph
from the target's definition of straight-line planarity. -/
def CanonicalInput : Prop :=
  ∀ n (G : SimpleGraph (Fin n)), 3 ≤ n → planar45 G →
    ∃ T : SimpleGraph (Fin n), G ≤ T ∧ Nonempty (CanonicalOrdering T)

theorem universal_of_canonical_input (h : CanonicalInput) : wishpool_target_prop := by
  apply universal_of_integer_layouts
  intro n G hG
  by_cases hn : 3 ≤ n
  · obtain ⟨T,hGT,⟨C⟩⟩ := h n G hn hG
    obtain ⟨p,m,hm⟩ := marked_canonical T C
    exact ⟨p,m,marked_subgraph hGT hm⟩
  · exact marked_small G (by omega)

/-- The concrete four-vertex canonical contour schedule tests a step where
an old contour vertex is discarded, rather than just appending at an end. -/
def K4Schedule : Schedule (⊤ : SimpleGraph (Fin 4)) where
  nonempty := by decide
  contour k := if k = 0 then [0] else if k = 1 then [0,1] else if k = 2 then [0,2,1] else [0,3,1]
  initial := rfl
  step := by
    intro k hk
    have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hc with rfl|rfl|rfl
    · refine ⟨[],[],[],0,by decide,rfl,?_⟩
      intro w hw _
      exact Or.inl (Fin.ext (by omega))
    · refine ⟨[],[],[1],0,by decide,rfl,?_⟩
      intro w hw _
      fin_cases w <;> simp at hw ⊢
    · refine ⟨[],[2],[1],0,by decide,rfl,?_⟩
      intro w hw _
      fin_cases w <;> simp at hw ⊢

theorem marked_K4 : ∃ p m, MarkedLayout (⊤ : SimpleGraph (Fin 4)) p m :=
  marked_of_schedule _ K4Schedule

#print axioms marked_small
#print axioms universal_of_canonical_input
#print axioms marked_K4

end MonotoneBook
