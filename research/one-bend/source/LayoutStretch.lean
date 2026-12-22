import RankSpacing

namespace OneBendLines

/-- Stretch a marked layout to a fixed rank spacing without changing any
orders among its vertices or edge marks. -/
theorem stretch_layout {n M : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin n → ℕ) (mark : Sym2 (Fin n) → ℕ) (h : MarkedLayout G p mark)
    (hM : 0 < M)
    (boundV : ∀ i, p i+1 < M)
    (boundE : ∀ i j, G.Adj i j → mark s(i,j)+1 < M) :
    ∃ rank : Equiv.Perm (Fin n), ∃ marks : Sym2 (Fin n) → ℕ,
      MarkedLayout G (fun i => (rank i).val*M) marks := by
  obtain ⟨hinj,hbetween,hvertices,hmarks,hpages⟩ := h
  let f := packedPosition p M
  let good (t : ℕ) : Prop := t+1 < M ∧ ∃ i, p i ≤ t
  have gv (i : Fin n) : good (p i) := ⟨boundV i,i,le_rfl⟩
  have ge (i j : Fin n) (hij : G.Adj i j) : good (mark s(i,j)) := by
    refine ⟨boundE i j hij,?_⟩
    have hm := (hbetween i j hij).1
    rcases min_choice (p i) (p j) with h | h
    · exact ⟨i,by omega⟩
    · exact ⟨j,by omega⟩
  have strict {t u : ℕ} (ht : good t) (hu : good u) (hlt : t < u) : f t < f u :=
    packedPosition_strict p M t u hM hlt ht.1 ht.2 hu.2
  have mono {t u : ℕ} (ht : good t) (hu : good u) (hle : t ≤ u) : f t ≤ f u := by
    rcases lt_or_eq_of_le hle with h | rfl
    · exact (strict ht hu h).le
    · rfl
  have injective {t u : ℕ} (ht : good t) (hu : good u) (heq : f t = f u) : t = u := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact (strict ht hu h).ne heq
    · exact (strict hu ht h).ne heq.symm
  have orderBack {t u : ℕ} (ht : good t) (hu : good u) (hlt : f t < f u) : t < u := by
    by_contra! h
    exact (not_lt_of_ge (mono hu ht h)) hlt
  have gmin (i j : Fin n) : good (min (p i) (p j)) := by
    rcases min_choice (p i) (p j) with h | h
    · rw [h]; exact gv i
    · rw [h]; exact gv j
  have gmax (i j : Fin n) : good (max (p i) (p j)) := by
    rcases max_choice (p i) (p j) with h | h
    · rw [h]; exact gv i
    · rw [h]; exact gv j
  have fmin (i j : Fin n) : min (f (p i)) (f (p j)) = f (min (p i) (p j)) := by
    rcases le_total (p i) (p j) with h | h
    · rw [min_eq_left h,min_eq_left (mono (gv i) (gv j) h)]
    · rw [min_eq_right h,min_eq_right (mono (gv j) (gv i) h)]
  have fmax (i j : Fin n) : max (f (p i)) (f (p j)) = f (max (p i) (p j)) := by
    rcases le_total (p i) (p j) with h | h
    · rw [max_eq_right h,max_eq_right (mono (gv i) (gv j) h)]
    · rw [max_eq_left h,max_eq_left (mono (gv j) (gv i) h)]
  have layout : MarkedLayout G (f ∘ p) (f ∘ mark) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i j he
      exact hinj (injective (gv i) (gv j) he)
    · intro i j hij
      simp only [Function.comp_apply,fmin,fmax]
      exact ⟨strict (gmin i j) (ge i j hij) (hbetween i j hij).1,
        strict (ge i j hij) (gmax i j) (hbetween i j hij).2⟩
    · intro i j hij k he
      exact hvertices i j hij k (injective (gv k) (ge i j hij) he)
    · intro i j u v hij huv hne he
      exact hmarks i j u v hij huv hne (injective (ge i j hij) (ge u v huv) he)
    · intro i j u v hij huv hne hlt
      have ho := orderBack (ge i j hij) (ge u v huv) hlt
      obtain ⟨hU,hL⟩ := hpages i j u v hij huv hne ho
      simp only [Function.comp_apply,fmin,fmax]
      constructor
      · rcases hU with h | h
        · exact Or.inl (mono (gmin u v) (gmin i j) h)
        · exact Or.inr (strict (ge i j hij) (gmin u v) h)
      · rcases hL with h | h
        · exact Or.inl (mono (gmax u v) (gmax i j) h)
        · exact Or.inr (strict (gmax i j) (ge u v huv) h)
  refine ⟨rankPerm p hinj,f ∘ mark,?_⟩
  have he : (fun i => (rankPerm p hinj i).val*M) = f ∘ p := by
    funext i
    rw [rankPerm_val]
    exact (packedPosition_vertex p M i).symm
  rw [he]
  exact layout

#print axioms stretch_layout

end OneBendLines
