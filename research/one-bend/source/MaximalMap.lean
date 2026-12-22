import PlanarMapUniversal

namespace MonotoneBook

open SimpleGraph Equiv Equiv.Perm
open OneBendLines

private theorem maximal_step {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (hmax : ∀ T, G ≤ T → Nonempty (PlanarMap T) → T ≤ G)
    (d : G.Dart) : d.snd = (M.rot d).snd ∨ G.Adj d.snd (M.rot d).snd := by
  by_cases hne : d.snd = (M.rot d).snd
  · exact Or.inl hne
  right
  by_contra hnadj
  let a := d.symm
  let b := M.facePerm (M.facePerm a)
  have ha : a.fst = d.snd := rfl
  have hb : b.fst = (M.rot d).snd := by
    rw [show b.fst = (M.facePerm a).snd from M.facePerm_fst _]
    simp only [a, PlanarMap.facePerm_def, Perm.mul_apply, dartSymmPerm_apply, Dart.symm_symm]
  have hface : M.SameFace a b := ⟨2, by simp [b,pow_two]⟩
  have hne' : a.fst ≠ b.fst := by rw [ha,hb]; exact hne
  have hn' : ¬ G.Adj a.fst b.fst := by rw [ha,hb]; exact hnadj
  let T := addEdgeGraph G a.fst b.fst
  have hle : T ≤ G := hmax T (le_addEdgeGraph _ _ _) ⟨M.addChord hface hne' hn'⟩
  exact hn' (hle (addEdgeGraph_adj_of_ne G hne'))

private def away {V : Type*} {G : SimpleGraph V} (w : V) (d : G.Dart)
    (hd : d.fst = w) : ↥({w}ᶜ : Set V) :=
  ⟨d.snd, by simp [← hd]⟩

/-- All neighbours of a vertex lie in one component after deleting it in
a chord-maximal planar map. Rotation transitivity and chord addition suffice. -/
private theorem neighbours_linked {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (hmax : ∀ T, G ≤ T → Nonempty (PlanarMap T) → T ≤ G)
    (w : V) (d e : G.Dart) (hd : d.fst = w) (he : e.fst = w) :
    (G.induce ({w}ᶜ : Set V)).Reachable (away w d hd) (away w e he) := by
  have hstep (a : G.Dart) (ha : a.fst = w) :
      (G.induce ({w}ᶜ : Set V)).Reachable (away w a ha)
        (away w (M.rot a) ((M.rot_fst a).trans ha)) := by
    rcases maximal_step M hmax a with h|h
    · have eq : away w a ha = away w (M.rot a) ((M.rot_fst a).trans ha) := Subtype.ext h
      rw [eq]
    · exact Adj.reachable h
  have htail (k : ℕ) : ((M.rot ^ k) d).fst = w := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ', Perm.mul_apply, M.rot_fst]; exact ih
  have hpow (k : ℕ) : (G.induce ({w}ᶜ : Set V)).Reachable (away w d hd)
      (away w ((M.rot ^ k) d) (htail k)) := by
    induction k with
    | zero => simp only [pow_zero, Perm.one_apply]; exact Reachable.rfl
    | succ k ih =>
      have h := ih.trans (hstep ((M.rot ^ k) d) (htail k))
      simpa only [pow_succ', Perm.mul_apply] using h
  let _ : Finite G.Dart := M.finite_dart
  obtain ⟨k,hk⟩ := (M.sameCycle_of_fst_eq d e (hd.trans he.symm)).exists_nat_pow_eq
  exact hk ▸ hpow k

private theorem exists_neighbour_path {V : Type*} {G : SimpleGraph V}
    (hc : G.Connected) (w : V) (x : ↥({w}ᶜ : Set V)) :
    ∃ (d : G.Dart) (hd : d.fst = w),
      (G.induce ({w}ᶜ : Set V)).Reachable (away w d hd) x := by
  obtain ⟨p,hp,_⟩ := hc.exists_path_of_dist w x.val
  have hx : x.val ≠ w := x.property
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne hx.symm
  have hfirst := p.adj_snd hnil
  let d : G.Dart := ⟨(w,p.snd),hfirst⟩
  have hp' : (Walk.cons hfirst p.tail).IsPath := by rwa [p.cons_tail_eq hnil]
  have hnot := (Walk.cons_isPath_iff hfirst p.tail).mp hp' |>.2
  refine ⟨d,rfl,?_⟩
  have hmem : ∀ u ∈ p.tail.support, u ∈ ({w}ᶜ : Set V) := by
    intro u hu
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
    intro e
    exact hnot (e ▸ hu)
  exact ⟨p.tail.induce _ hmem⟩

theorem maximal_planarMap_two_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hc : G.Connected)
    (M : PlanarMap G) (hmax : ∀ T, G ≤ T → Nonempty (PlanarMap T) → T ≤ G) :
    G.IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff_card]
  refine ⟨by simpa using hn,?_⟩
  intro w
  have hne : Nonempty ↥({w}ᶜ : Set (Fin n)) := by
    obtain ⟨v,hv⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) w
    exact ⟨⟨v,by simpa using hv⟩⟩
  let _ := hne
  apply Connected.mk
  intro x y
  obtain ⟨d,hd,hxd⟩ := exists_neighbour_path hc w x
  obtain ⟨e,he,hye⟩ := exists_neighbour_path hc w y
  exact hxd.symm.trans ((neighbours_linked M hmax w d e hd he).trans hye)

/-- A connected graph on at least three vertices with a planar map has
a marked layout. Enlarge the map to a maximal planar supergraph, then
apply the verified two-connected near-triangulation construction. -/
theorem marked_of_connected_map {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 3 ≤ n) (hc : G.Connected) (M : PlanarMap G) :
    ∃ p m, MarkedLayout G p m := by
  classical
  let S := {T : SimpleGraph (Fin n) | G ≤ T ∧ Nonempty (PlanarMap T)}
  obtain ⟨T,hmax⟩ := (Set.toFinite S).exists_maximal ⟨G,le_rfl,⟨M⟩⟩
  obtain ⟨hGT,⟨MT⟩⟩ := hmax.1
  have hcT : T.Connected := hc.mono hGT
  have hm : ∀ U, T ≤ U → Nonempty (PlanarMap U) → U ≤ T := by
    intro U hTU hU
    exact hmax.2 (show U ∈ S from ⟨hGT.trans hTU,hU⟩) hTU
  have h2 := maximal_planarMap_two_connected hn hcT MT hm
  have hnon : Nonempty T.Dart := by
    let w : Fin n := ⟨0,by omega⟩
    let v : Fin n := ⟨1,by omega⟩
    have hv : v ∈ ({w}ᶜ : Set (Fin n)) := by simp [v,w,Fin.ext_iff]
    obtain ⟨d,_,_⟩ := exists_neighbour_path hcT w ⟨v,hv⟩
    exact ⟨d⟩
  obtain ⟨d⟩ := hnon
  obtain ⟨p,m,hp⟩ := marked_of_planarMap T hn h2 MT d
  exact ⟨p,m,marked_subgraph hGT hp⟩

#print axioms maximal_planarMap_two_connected
#print axioms marked_of_connected_map

end MonotoneBook
