import BendTrace

namespace OneBendLines

open Set

noncomputable def bendX (a d b : ℝ) : ℝ := (a*d+b^2+4*d*b)/(a+5*d)

theorem bendX_valid (a d b : ℝ)
    (had : a ≤ 16*d) (hdb : d/2 < b) (hb : b < 0) :
    d < bendX a d b ∧ bendX a d b < d/2 ∧
      upper a d (bendX a d b) = lower d b (bendX a d b) := by
  obtain ⟨z,hz₁,hz₂,he⟩ := bend_between a d b had hdb hb
  have hd : d < 0 := by linarith
  have ha : a < 0 := by linarith
  have hs : a+5*d ≠ 0 := by linarith
  have heq : (a+5*d)*z = a*d+b^2+4*d*b := by
    unfold upper lower at he
    nlinarith only [he]
  have hz : bendX a d b = z := by
    unfold bendX
    rw [div_eq_iff hs]
    linarith only [heq]
  rw [hz]
  exact ⟨hz₁,hz₂,he⟩

noncomputable def graphSites {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Pt45 :=
  xy (x i) ((x i)^2)

noncomputable def edgeBends {n : ℕ} (x : Fin n → ℝ)
    (mark : Sym2 (Fin n) → ℝ) : Sym2 (Fin n) → Pt45 :=
  Sym2.lift ⟨fun i j =>
    let a := min (x i) (x j)
    let b := max (x i) (x j)
    let d := mark s(i,j)
    let z := bendX a d b
    xy z (upper a d z), fun i j => by
      simp [min_comm,max_comm,Sym2.eq_swap]⟩

private theorem edgeBends_value {n : ℕ} (x : Fin n → ℝ)
    (mark : Sym2 (Fin n) → ℝ) (i j : Fin n) :
    edgeBends x mark s(i,j) =
      let a := min (x i) (x j)
      let b := max (x i) (x j)
      let d := mark s(i,j)
      let z := bendX a d b
      xy z (upper a d z) := rfl

private theorem path_is_trace {n : ℕ} (x : Fin n → ℝ)
    (mark : Sym2 (Fin n) → ℝ) (i j : Fin n) :
    path45 (graphSites x) (edgeBends x mark) i j =
      bendTrace (min (x i) (x j)) (mark s(i,j)) (max (x i) (x j))
        (bendX (min (x i) (x j)) (mark s(i,j)) (max (x i) (x j))) := by
  unfold path45
  rw [edgeBends_value]
  by_cases hij : x i ≤ x j
  · simp only [min_eq_left hij,max_eq_right hij]
    rfl
  · have hji : x j ≤ x i := le_of_not_ge hij
    simp only [min_eq_right hji,max_eq_left hji]
    unfold bendTrace graphSites
    rw [segment_symm ℝ (xy (x i) (x i^2)), segment_symm ℝ _ (xy (x j) (x j^2)),
      union_comm]

/-- The one-bend drawing follows from distinct separated numeric spine
marks and the two nonalternating page orders. -/
theorem graph_one_bend {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    (mark : Sym2 (Fin n) → ℝ) (hinj : Function.Injective x)
    (negative : ∀ i, x i < 0)
    (spacing : ∀ i j, G.Adj i j →
      min (x i) (x j) ≤ 16*mark s(i,j) ∧ mark s(i,j)/2 < max (x i) (x j))
    (vertices_avoid : ∀ i j, G.Adj i j →
      ∀ k, x k < mark s(i,j) ∨ mark s(i,j)/2 < x k)
    (mark_inj : ∀ i j u v, G.Adj i j → G.Adj u v → s(i,j) ≠ s(u,v) →
      mark s(i,j) ≠ mark s(u,v))
    (pageOrder : ∀ i j u v, G.Adj i j → G.Adj u v → s(i,j) ≠ s(u,v) →
      mark s(i,j) < mark s(u,v) →
      mark s(i,j)/2 < mark s(u,v) ∧
      (min (x u) (x v) ≤ min (x i) (x j) ∨ mark s(i,j)/2 < min (x u) (x v)) ∧
      (max (x u) (x v) ≤ max (x i) (x j) ∨ max (x i) (x j) < mark s(u,v))) :
    oneBend45 G (graphSites x) (edgeBends x mark) := by
  have bends (i j : Fin n) (hij : G.Adj i j) :
      let a := min (x i) (x j)
      let b := max (x i) (x j)
      let d := mark s(i,j)
      let z := bendX a d b
      a < d ∧ d < z ∧ z < d/2 ∧ z < b ∧ b < 0 ∧
        upper a d z = lower d b z := by
    dsimp
    have hb : max (x i) (x j) < 0 := max_lt (negative i) (negative j)
    have hs := spacing i j hij
    have hd : mark s(i,j) < 0 := by linarith only [hs.2,hb]
    obtain ⟨h1,h2,h3⟩ := bendX_valid _ _ _ hs.1 hs.2 hb
    exact ⟨by linarith only [hs.1,hd],h1,h2,h2.trans hs.2,hb,h3⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i j h
    apply hinj
    have he := congrArg (fun p : Pt45 => p 0) h
    exact he
  · intro i j hij
    have hh := bends i j hij
    rw [edgeBends_value]
    dsimp
    by_cases h : x i ≤ x j
    · simp only [min_eq_left h,max_eq_right h] at hh ⊢
      exact trace_segments_inter _ _ _ _ (hh.1.trans hh.2.1).le hh.2.2.2.1.le hh.2.2.2.2.2
    · have h' : x j ≤ x i := le_of_not_ge h
      simp only [min_eq_right h',max_eq_left h'] at hh ⊢
      unfold graphSites
      rw [segment_symm ℝ (xy (x i) (x i^2)),segment_symm ℝ _ (xy (x j) (x j^2)),inter_comm]
      exact trace_segments_inter _ _ _ _ (hh.1.trans hh.2.1).le hh.2.2.2.1.le hh.2.2.2.2.2
  · intro i j hij k hk
    have hh := bends i j hij
    rw [path_is_trace] at hk
    have hr := trace_graph _ _ _ _ (hh.1.trans hh.2.1).le hh.2.2.2.1.le hh.2.2.2.2.2 hk
    change min (x i) (x j) ≤ x k ∧ x k ≤ max (x i) (x j) ∧ _ at hr
    by_contra! hne
    have hl : min (x i) (x j) < x k := by
      by_contra! hc
      have he := le_antisymm hr.1 hc
      rcases min_choice (x i) (x j) with h | h
      · exact hne.1 (hinj (he.symm.trans h))
      · exact hne.2 (hinj (he.symm.trans h))
    have hu : x k < max (x i) (x j) := by
      by_contra! hc
      have he := le_antisymm hr.2.1 hc
      rcases max_choice (x i) (x j) with h | h
      · exact hne.1 (hinj (he.trans h))
      · exact hne.2 (hinj (he.trans h))
    exact no_interior_parabola_vertex _ _ _ _ _ hl hu hh.2.1 hh.2.2.1 hh.2.2.2.2.1
      (vertices_avoid i j hij k) hh.2.2.2.2.2 (hh.1.trans hh.2.1).le hh.2.2.2.1.le hk
  · intro i j u v hij huv hne
    have h1 := bends i j hij
    have h2 := bends u v huv
    have hsplit (i j : Fin n) :
        ({xy (min (x i) (x j)) ((min (x i) (x j))^2),
           xy (max (x i) (x j)) ((max (x i) (x j))^2)} : Set Pt45) =
          graphSites x '' {i,j} := by
      rw [image_insert_eq,image_singleton]
      rcases le_total (x i) (x j) with h | h
      · simp [min_eq_left h,max_eq_right h,graphSites]
      · simp [min_eq_right h,max_eq_left h,graphSites,pair_comm]
    have inj : Function.Injective (graphSites x) := by
      intro a b he
      exact hinj (congrArg (fun p : Pt45 => p 0) he)
    rw [image_inter inj]
    rcases lt_or_gt_of_ne (mark_inj i j u v hij huv hne) with h | h
    · have hh := pageOrder i j u v hij huv hne h
      rw [path_is_trace,path_is_trace,← hsplit i j,← hsplit u v]
      exact trace_intersection_subset _ _ _ _ _ _ _ _ h1.1 h1.2.2.1 h1.2.2.2.2.1
        h2.1 h2.2.1 h2.2.2.1 (h1.1.trans h1.2.1).le h1.2.2.2.1
        (h2.1.trans h2.2.1).le h2.2.2.2.1 hh.1 hh.2.1 hh.2.2
        h1.2.2.2.2.2 h2.2.2.2.2.2
    · have hh := pageOrder u v i j huv hij hne.symm h
      rw [path_is_trace,path_is_trace,inter_comm,← hsplit i j,← hsplit u v,
        inter_comm ({xy (min (x i) (x j)) ((min (x i) (x j))^2),
           xy (max (x i) (x j)) ((max (x i) (x j))^2)} : Set Pt45)]
      exact trace_intersection_subset _ _ _ _ _ _ _ _ h2.1 h2.2.2.1 h2.2.2.2.2.1
        h1.1 h1.2.1 h1.2.2.1 (h2.1.trans h2.2.1).le h2.2.2.2.1
        (h1.1.trans h1.2.1).le h1.2.2.2.1 hh.1 hh.2.1 hh.2.2
        h2.2.2.2.2.2 h1.2.2.2.2.2

#print axioms graph_one_bend

end OneBendLines
