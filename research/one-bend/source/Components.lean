import BlockLayout

namespace MonotoneBook

open SimpleGraph OneBendLines Set

/-- Restrict a strict straight-line drawing along an injective vertex map. -/
theorem planar_comap {n m : ℕ} {G : SimpleGraph (Fin n)} (h : planar45 G)
    (f : Fin m → Fin n) (hf : Function.Injective f) : planar45 (G.comap f) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p ∘ f,⟨hp.1.1.comp hf,?_⟩,?_⟩
  · intro i j u v hij huv hne z hz
    change G.Adj (f i) (f j) at hij
    change G.Adj (f u) (f v) at huv
    have hne' : s(f i,f j) ≠ s(f u,f v) := by
      intro he
      apply hne
      rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hf h1,hf h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hf h1,hf h2⟩)
    obtain ⟨w,hw,hwz⟩ := hp.1.2 (f i) (f j) (f u) (f v) hij huv hne' hz
    simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw.1 with he|he
    · refine ⟨i,⟨by simp,?_⟩,?_⟩
      · rcases hw.2 with h|h
        · simp [hf (he.symm.trans h)]
        · simp [hf (he.symm.trans h)]
      · exact congrArg p he.symm |>.trans hwz
    · refine ⟨j,⟨by simp,?_⟩,?_⟩
      · rcases hw.2 with h|h
        · simp [hf (he.symm.trans h)]
        · simp [hf (he.symm.trans h)]
      · exact congrArg p he.symm |>.trans hwz
  · intro i j hij v hv
    rcases hp.2 (f i) (f j) hij (f v) hv with h|h
    · exact Or.inl (hf h)
    · exact Or.inr (hf h)

/-- Label the components and their vertices by finite ordinals, obtain the
connected marked layouts, and extend their rank functions to the full graph
using an arbitrary coordinate for vertices outside the relevant component. -/
theorem marked_all_straight {n : ℕ} (G : SimpleGraph (Fin n)) (hG : planar45 G) :
    ∃ p m, MarkedLayout G p m := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let k := Fintype.card G.ConnectedComponent
  let E : G.ConnectedComponent ≃ Fin k := Fintype.equivFin _
  let block (v : Fin n) := E (G.connectedComponentMk v)
  let C (c : Fin k) : G.ConnectedComponent := E.symm c
  let size (c : Fin k) := Fintype.card (C c)
  let e (c : Fin k) : Fin (size c) ≃ C c := (Fintype.equivFin (C c)).symm
  let embed (c : Fin k) (i : Fin (size c)) : Fin n := (e c i).val
  have hemb (c : Fin k) : Function.Injective (embed c) :=
    Subtype.val_injective.comp (e c).injective
  let H (c : Fin k) := G.comap (embed c)
  have hconn (c : Fin k) : (H c).Connected := by
    let I : H c ≃g (C c).toSimpleGraph :=
      { toEquiv := e c, map_rel_iff' := Iff.rfl }
    exact I.connected_iff.mpr (C c).connected_toSimpleGraph
  have hplanar (c : Fin k) : planar45 (H c) := planar_comap hG (embed c) (hemb c)
  have hlocal (c : Fin k) := marked_connected_straight (hconn c) (hplanar c)
  let P (c : Fin k) := Classical.choose (hlocal c)
  let M (c : Fin k) := Classical.choose (Classical.choose_spec (hlocal c))
  have good (c : Fin k) : MarkedLayout (H c) (P c) (M c) :=
    Classical.choose_spec (Classical.choose_spec (hlocal c))
  have mem_iff (c : Fin k) (v : Fin n) : v ∈ (C c).supp ↔ block v = c := by
    rw [ConnectedComponent.mem_supp_iff]
    change G.connectedComponentMk v = E.symm c ↔ E (G.connectedComponentMk v) = c
    exact Equiv.eq_symm_apply E
  let coord (c : Fin k) (v : Fin n) : Fin (size c) :=
    if hv : v ∈ (C c).supp then (e c).symm ⟨v,hv⟩ else (e c).symm ⟨(C c).out,(C c).out_eq⟩
  have back (c : Fin k) (v : Fin n) (hv : block v = c) : embed c (coord c v) = v := by
    simp only [embed,coord,dite_eq_left ((mem_iff c v).mpr hv),Equiv.apply_symm_apply]
  have hsame (i j : Fin n) (h : G.Adj i j) : block i = block j :=
    congrArg E (ConnectedComponent.sound h.reachable)
  have hAdj (c : Fin k) {i j : Fin n} (hi : block i = c) (hj : block j = c)
      (h : G.Adj i j) : (H c).Adj (coord c i) (coord c j) := by
    change G.Adj (embed c (coord c i)) (embed c (coord c j))
    rwa [back c i hi,back c j hj]
  have hSym (c : Fin k) {i j u v : Fin n} (hi : block i = c) (hj : block j = c)
      (hu : block u = c) (hv : block v = c) (h : s(i,j) ≠ s(u,v)) :
      s(coord c i,coord c j) ≠ s(coord c u,coord c v) := by
    intro he
    apply h
    have he' := congrArg (Sym2.map (embed c)) he
    simpa only [Sym2.map_mk,back c i hi,back c j hj,back c u hu,back c v hv] using he'
  let p (c : Fin k) (v : Fin n) := P c (coord c v)
  let m (c : Fin k) (a : Sym2 (Fin n)) := M c (Sym2.map (coord c) a)
  let L : BlockLayout G block := {
    vertex := p
    mark := m
    sameBlock := hsame
    inj := by
      intro c i hi j hj he
      have he' := (good c).1 he
      have h := congrArg (embed c) he'
      rwa [back c i hi,back c j hj] at h
    between := by
      intro i j h
      have ha := hAdj (block i) rfl (hsame i j h).symm h
      exact (good (block i)).2.1 _ _ ha
    vertex_ne_mark := by
      intro i j h v hv
      have ha := hAdj (block i) rfl (hsame i j h).symm h
      exact (good (block i)).2.2.1 _ _ ha _
    marks_ne := by
      intro i j u v hij huv heq hne
      have hi : block i = block i := rfl
      have hj := (hsame i j hij).symm
      have hu := heq.symm
      have hv := (hsame u v huv).symm.trans hu
      exact (good (block i)).2.2.2.1 _ _ _ _ (hAdj _ hi hj hij) (hAdj _ hu hv huv)
        (hSym _ hi hj hu hv hne)
    pages := by
      intro i j u v hij huv heq hne ho
      have hi : block i = block i := rfl
      have hj := (hsame i j hij).symm
      have hu := heq.symm
      have hv := (hsame u v huv).symm.trans hu
      exact (good (block i)).2.2.2.2 _ _ _ _ (hAdj _ hi hj hij) (hAdj _ hu hv huv)
        (hSym _ hi hj hu hv hne) ho }
  exact marked_of_blocks G block L

theorem exact_universal : wishpool_target_prop := universal_of_integer_layouts
  (fun _ G h => marked_all_straight G h)

#print axioms planar_comap
#print axioms marked_all_straight
#print axioms exact_universal

end MonotoneBook
