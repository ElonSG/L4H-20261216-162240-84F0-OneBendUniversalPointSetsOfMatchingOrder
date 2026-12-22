import LayoutStretch
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Sym2

namespace OneBendLines

open Finset

/-- The remaining combinatorial assertion is existence of the marked
two-page layout. Finiteness supplies a single spacing for each order. -/
theorem universal_of_integer_layouts
    (h : ∀ n (G : SimpleGraph (Fin n)), planar45 G →
      ∃ p : Fin n → ℕ, ∃ mark : Sym2 (Fin n) → ℕ, MarkedLayout G p mark) :
    wishpool_target_prop := by
  intro n
  classical
  let LayoutGraph := {G : SimpleGraph (Fin n) // planar45 G}
  let : Fintype LayoutGraph := Fintype.ofFinite LayoutGraph
  let : Fintype (Sym2 (Fin n)) := Fintype.ofFinite _
  let p (g : LayoutGraph) := Classical.choose (h n g.val g.property)
  let mark (g : LayoutGraph) := Classical.choose (Classical.choose_spec (h n g.val g.property))
  have good (g : LayoutGraph) : MarkedLayout g.val (p g) (mark g) :=
    Classical.choose_spec (Classical.choose_spec (h n g.val g.property))
  let bound (g : LayoutGraph) :=
    (univ : Finset (Fin n)).sup (p g) + (univ : Finset (Sym2 (Fin n))).sup (mark g)+2
  let M := (univ : Finset LayoutGraph).sup bound+1
  apply universal_from_marked_layouts n M (by dsimp [M]; omega)
  intro G hG
  let g : LayoutGraph := ⟨G,hG⟩
  have hB : bound g ≤ (univ : Finset LayoutGraph).sup bound :=
    le_sup (mem_univ g)
  apply stretch_layout G (p g) (mark g) (good g) (by dsimp [M]; omega)
  · intro i
    have hi : p g i ≤ (univ : Finset (Fin n)).sup (p g) := le_sup (mem_univ i)
    change (univ : Finset (Fin n)).sup (p g) + (univ : Finset (Sym2 (Fin n))).sup (mark g)+2 ≤
      (univ : Finset LayoutGraph).sup bound at hB
    change _ + 1 < (univ : Finset LayoutGraph).sup bound + 1
    omega
  · intro i j _
    have hi : mark g s(i,j) ≤ (univ : Finset (Sym2 (Fin n))).sup (mark g) :=
      le_sup (mem_univ _)
    change (univ : Finset (Fin n)).sup (p g) + (univ : Finset (Sym2 (Fin n))).sup (mark g)+2 ≤
      (univ : Finset LayoutGraph).sup bound at hB
    change _ + 1 < (univ : Finset LayoutGraph).sup bound + 1
    omega

#print axioms universal_of_integer_layouts

end OneBendLines
