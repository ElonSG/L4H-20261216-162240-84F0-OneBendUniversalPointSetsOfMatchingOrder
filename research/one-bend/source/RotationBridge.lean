import MaximalMap
import TopologicalBridge
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace MonotoneBook

open SimpleGraph Equiv Equiv.Perm
open Set Function OneBendLines
open scoped unitInterval

/-- The open segment is the path restricted to the open unit interval. -/
private theorem path_open (a b : ℂ) :
    openSegment ℝ a b = Path.segment a b '' Ioo (0 : unitInterval) 1 := by
  rw [openSegment_eq_image_lineMap]
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,⟨ht.1.le,ht.2.le⟩⟩,ht,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(t : ℝ),ht,rfl⟩

theorem straight_complex {n : ℕ} {G : SimpleGraph (Fin n)} (h : planar45 G) :
    ∃ pos : Fin n → ℂ, G.IsStraightLinePlanarDrawing pos := by
  obtain ⟨p,hp⟩ := h
  let ν := toComplex ∘ p
  have hinj : Injective ν := toComplex_injective.comp hp.1.1
  have hpath {u v : Fin n} (hG : G.Adj u v) : Injective (Path.segment (p u) (p v)) :=
    Path.segment_injective_of_ne (fun e => hG.ne (hp.1.1 e))
  have hno {u v : Fin n} (hG : G.Adj u v) (w : Fin n) :
      ν w ∉ Path.segment (ν u) (ν v) '' Ioo (0 : unitInterval) 1 := by
    rintro ⟨t,ht,he⟩
    have hback : Path.segment (p u) (p v) t = p w := by
      apply toComplex_injective
      rw [← complex_segment]
      exact he
    have hm : p w ∈ segment ℝ (p u) (p v) := by
      rw [← Path.range_segment]
      exact ⟨t,hback⟩
    rcases hp.2 u v hG w hm with rfl|rfl
    · have hz : t = 0 := hpath hG (by simpa using hback)
      exact (ne_of_gt ht.1) hz
    · have hz : t = 1 := hpath hG (by simpa using hback)
      exact (ne_of_lt ht.2) hz
  refine ⟨ν,hinj,?_,?_⟩
  · intro u v huv w
    rw [path_open]
    exact hno huv w
  · intro u v x y huv hxy hne
    rw [path_open,path_open]
    apply Set.disjoint_left.2
    intro z hz hz'
    obtain ⟨t,ht,he⟩ := hz
    obtain ⟨s,hs,he'⟩ := hz'
    have hback : Path.segment (p u) (p v) t = Path.segment (p x) (p y) s := by
      apply toComplex_injective
      rw [← complex_segment,← complex_segment]
      exact he.trans he'.symm
    have hleft : Path.segment (p u) (p v) t ∈ segment ℝ (p u) (p v) := by
      rw [← Path.range_segment]
      exact ⟨t,rfl⟩
    have hright : Path.segment (p u) (p v) t ∈ segment ℝ (p x) (p y) := by
      rw [hback,← Path.range_segment]
      exact ⟨s,rfl⟩
    obtain ⟨w,hw,hwe⟩ := hp.1.2 u v x y huv hxy hne ⟨hleft,hright⟩
    apply hno huv w
    refine ⟨t,ht,?_⟩
    change Path.segment (toComplex (p u)) (toComplex (p v)) t = toComplex (p w)
    rw [complex_segment,← hwe]

private theorem rotation_count {n : ℕ} {G : SimpleGraph (Fin n)}
    (R : G.RotationScheme) (hnoiso : ∀ v, ∃ w, G.Adj v w) :
    TauCeti.orbitCount R.rot = n := by
  classical
  have hfst_zpow : ∀ (k : ℤ) (d : G.Dart), ((R.rot ^ k) d).fst = d.fst := by
    intro k
    refine Int.induction_on k (fun d ↦ by simp) ?_ ?_
    · intro n ih d
      rw [zpow_add_one, Perm.mul_apply, ih, R.fst_rot]
    · intro n ih d
      rw [zpow_sub_one, Perm.mul_apply, ih]
      simp
  let φ : Quotient (SameCycle.setoid R.rot) → Fin n :=
    Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ ⟨k,hk⟩ ↦ by
      rw [← hk,hfst_zpow]
  have hinj : Function.Injective φ := by
    intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | _ d₁ =>
    induction q₂ using Quotient.inductionOn with | _ d₂ =>
    exact Quotient.sound (R.sameCycle_of_fst_eq h)
  have hsurj : Function.Surjective φ := by
    intro v
    obtain ⟨w,hvw⟩ := hnoiso v
    exact ⟨Quotient.mk _ ⟨(v,w),hvw⟩,rfl⟩
  rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ ⟨hinj,hsurj⟩)]
  simp

/-- Identify the Euler formula of the geometric rotation model with the
dart Euler formula used by the canonical-ordering theorem. The two libraries
define their involutions and orbit counts independently. -/
theorem planarmap_of_rotation {n : ℕ} {G : SimpleGraph (Fin n)}
    (R : G.RotationScheme) (hR : IsPlanarMap R)
    (hc : G.Connected) (hn : 2 ≤ n) : Nonempty (PlanarMap G) := by
  classical
  have hnoiso : ∀ v, ∃ w, G.Adj v w := by
    intro v
    obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) v
    obtain ⟨p,_,_⟩ := hc.exists_path_of_dist v w
    exact ⟨p.snd,p.adj_snd (Walk.not_nil_of_ne hw.symm)⟩
  have hc1 : compCount G = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨hc.preconnected.subsingleton_connectedComponent, Nonempty.map G.connectedComponentMk hc.nonempty⟩
  have hi0 : isoCount G = 0 := by
    let _ : IsEmpty {v : Fin n // ∀ w, ¬ G.Adj v w} :=
      ⟨fun ⟨v,hv⟩ => (hnoiso v).elim fun w hw => hv w hw⟩
    exact Nat.card_of_isEmpty
  have hrot := rotation_count R hnoiso
  have hcard : Nat.card G.Dart = 2 * Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges, G.card_edgeSet]
  have he2 := G.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
  have hE : TauCeti.orbitCount G.dartSymmPerm = Nat.card G.edgeSet := by omega
  have hface : R.facePerm = R.rot * G.dartSymmPerm := rfl
  rw [isPlanarMap_iff, RotationScheme.eulerChar, RotationScheme.faceCount, hi0,add_zero,hc1] at hR
  change (Nat.card (Fin n) : ℤ) - (Nat.card G.edgeSet : ℤ) +
    (TauCeti.orbitCount R.facePerm : ℤ) = 2 * (1 : ℤ) at hR
  rw [hface,Nat.card_fin] at hR
  refine ⟨⟨R.rot,R.fst_rot,fun d e h => R.sameCycle_of_fst_eq h,?_⟩⟩
  rw [TauCeti.orbitCount_mul_comm G.dartSymmPerm R.rot, hrot, hE,hcard]
  omega

theorem marked_connected_straight {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : G.Connected) (h : planar45 G) : ∃ p m, MarkedLayout G p m := by
  by_cases hn : n < 3
  · exact marked_small G hn
  obtain ⟨pos,hpos⟩ := straight_complex h
  let R := geomCCWRotationScheme G pos hpos
  obtain ⟨M⟩ := planarmap_of_rotation R (isPlanarMap_geomCCWRotationScheme G pos hpos) hc (by omega)
  exact marked_of_connected_map G (by omega) hc M

#print axioms straight_complex
#print axioms planarmap_of_rotation
#print axioms marked_connected_straight

end MonotoneBook
