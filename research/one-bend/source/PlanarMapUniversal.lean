import CanonicalNear
import CanonicalUniversal
import PaperLib.Combinatorics.PlanarIncidence.StraightLineEuler

namespace MonotoneBook

open SimpleGraph
open Papers.arxiv_2410_12083
open OneBendLines

/-- A finite two-connected graph with a spherical rotation map has a
marked layout in the model of the frozen one-bend target. -/
theorem marked_of_planarMap {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 3 ≤ n) (h2 : G.IsVertexConnected 2) (M : PlanarMap G)
    (d_out : G.Dart) : ∃ p m, MarkedLayout G p m := by
  obtain ⟨T, MT, d_outT, hGT, hT2, _, _, _, htri⟩ :=
    exists_nearTriangulation h2 M d_out
  obtain ⟨k, hk3, hper, _, hc_inj, _, hsame⟩ :=
    MT.exists_faceCycle_enum hT2 d_outT
  obtain ⟨C, _, _⟩ :=
    exists_canonicalOrdering_of_nearTriangulation n (by simp) hn hT2
      MT d_outT htri k hk3 hper hc_inj hsame
  obtain ⟨p,m,hm⟩ := marked_canonical T C
  exact ⟨p,m,marked_subgraph hGT hm⟩

#print axioms exists_canonicalOrdering_of_nearTriangulation
#print axioms SimpleGraph.isPlanarMap_geomCCWRotationScheme
#print axioms marked_of_planarMap

end MonotoneBook
