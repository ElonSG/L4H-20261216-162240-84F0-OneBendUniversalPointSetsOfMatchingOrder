import IntegerLayout
import BookIntervals

namespace MonotoneBook

open OneBendLines

def arcOf {n : ℕ} (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ) (i j : Fin n) : Arc :=
  ⟨min (p i) (p j), m s(i,j), max (p i) (p j)⟩

theorem arcOf_swap {n : ℕ} (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ) (i j : Fin n) :
    arcOf p m j i = arcOf p m i j := by
  simp [arcOf,min_comm,max_comm,Sym2.eq_swap]

private theorem proper_of_layout {n : ℕ} {G : SimpleGraph (Fin n)}
    {p : Fin n → ℕ} {m : Sym2 (Fin n) → ℕ} (h : MarkedLayout G p m)
    {i j : Fin n} (ha : G.Adj i j) : Proper (arcOf p m i j) := h.2.1 i j ha

private theorem compatible_of_layout {n : ℕ} {G : SimpleGraph (Fin n)}
    {p : Fin n → ℕ} {m : Sym2 (Fin n) → ℕ} (h : MarkedLayout G p m)
    {i j u w : Fin n} (ha : G.Adj i j) (hb : G.Adj u w) (hne : s(i,j) ≠ s(u,w)) :
    Compatible (arcOf p m i j) (arcOf p m u w) := by
  exact ⟨h.2.2.2.1 i j u w ha hb hne, h.2.2.2.2 i j u w ha hb hne,
    h.2.2.2.2 u w i j hb ha hne.symm⟩

def VisibleAt {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℕ)
    (m : Sym2 (Fin n) → ℕ) (x : Fin n) : Prop :=
  ∀ i j, G.Adj i j → Visible (arcOf p m i j) (p x)

def insertPos {n : ℕ} (p : Fin n → ℕ) (v pivot : Fin n) (gap : ℕ) (i : Fin n) : ℕ :=
  if i = v then p pivot + 2 else shift (p pivot) gap (p i)

def newMark (u gap x : ℕ) : ℕ := if x = u then u+1 else u+gap-x

def insertMark {n : ℕ} (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ)
    (v pivot : Fin n) (gap : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun i j => if i = v then newMark (p pivot) gap (p j)
    else if j = v then newMark (p pivot) gap (p i)
    else shift (p pivot) gap (m s(i,j)), by
      intro i j
      by_cases hi : i = v <;> by_cases hj : j = v
      · subst i; subst j; rfl
      · simp [hi,hj]
      · simp [hi,hj]
      · simp [hi,hj,Sym2.eq_swap]⟩

private theorem insert_mark_value {n : ℕ} (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ)
    (v pivot : Fin n) (gap : ℕ) (i j : Fin n) :
    insertMark p m v pivot gap s(i,j) =
      if i = v then newMark (p pivot) gap (p j)
      else if j = v then newMark (p pivot) gap (p i)
      else shift (p pivot) gap (m s(i,j)) := rfl

def newArc (u gap x : ℕ) : Arc :=
  if x = u then firstArc u else outgoing u gap x

private theorem shift_min (u g a b : ℕ) :
    min (shift u g a) (shift u g b) = shift u g (min a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left ((shift_mono u g).monotone h),min_eq_left h]
  · rw [min_eq_right ((shift_mono u g).monotone h),min_eq_right h]

private theorem shift_max (u g a b : ℕ) :
    max (shift u g a) (shift u g b) = shift u g (max a b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right ((shift_mono u g).monotone h),max_eq_right h]
  · rw [max_eq_left ((shift_mono u g).monotone h),max_eq_left h]

theorem insert_old_arc {n : ℕ} (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ)
    (v pivot : Fin n) (gap : ℕ) {i j : Fin n} (hi : i ≠ v) (hj : j ≠ v) :
    arcOf (insertPos p v pivot gap) (insertMark p m v pivot gap) i j =
      shiftArc (p pivot) gap (arcOf p m i j) := by
  simp [arcOf,insertPos,insert_mark_value,hi,hj,shiftArc,shift_min,shift_max]

theorem insert_new_arc {n : ℕ} (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ)
    (v pivot : Fin n) (gap : ℕ) {w : Fin n} (hw : w ≠ v)
    (hle : p pivot ≤ p w) (hg : 2 < gap) :
    arcOf (insertPos p v pivot gap) (insertMark p m v pivot gap) v w =
      newArc (p pivot) gap (p w) := by
  by_cases he : p w = p pivot
  · simp [arcOf,insertPos,insert_mark_value,hw,newArc,newMark,he,shift,firstArc]
  · have hlt : p pivot < p w := lt_of_le_of_ne hle (Ne.symm he)
    have hle' : p pivot+2 ≤ p w+gap := by omega
    simp [arcOf,insertPos,insert_mark_value,hw,newArc,newMark,he,shift,
      Nat.not_le.mpr hlt,outgoing,min_eq_left hle',max_eq_right hle']

private theorem insert_pos_injective {n : ℕ} {p : Fin n → ℕ} (hp : Function.Injective p)
    (v pivot : Fin n) (gap : ℕ) (hg : 2 < gap) :
    Function.Injective (insertPos p v pivot gap) := by
  intro i j hij
  by_cases hi : i = v <;> by_cases hj : j = v
  · exact hi.trans hj.symm
  · simp [insertPos,hi,hj,shift] at hij
    split_ifs at hij <;> omega
  · simp [insertPos,hi,hj,shift] at hij
    split_ifs at hij <;> omega
  · simp only [insertPos,hi,hj,ite_false] at hij
    exact hp ((shift_mono _ _).injective hij)

private theorem new_proper {u gap x : ℕ} (hx : u ≤ x) (hg : x+2 < gap) :
    Proper (newArc u gap x) := by
  unfold newArc
  split_ifs with he
  · exact first_proper u
  · exact outgoing_proper (lt_of_le_of_ne hx (Ne.symm he)) hg

private theorem old_new_compatible {a : Arc} {u gap x : ℕ}
    (ha : Proper a) (hu : Visible a u) (hv : Visible a x)
    (hm₁ : a.mark ≠ u) (hm₂ : a.mark ≠ x) (hx : u ≤ x) (hg : x+2 < gap) :
    Compatible (shiftArc u gap a) (newArc u gap x) := by
  unfold newArc
  split_ifs with he
  · apply old_first_compatible ha hu hm₁
    omega
  · exact old_outgoing_compatible ha hu hv hm₁ hm₂ (lt_of_le_of_ne hx (Ne.symm he)) hg

private theorem new_new_compatible {u gap x y : ℕ} (hx : x+2 < gap) (hy : y+2 < gap)
    (hne : x ≠ y) : Compatible (newArc u gap x) (newArc u gap y) := by
  unfold newArc
  split_ifs with ex ey ey
  · exact False.elim (hne (ex.trans ey.symm))
  · exact first_outgoing_compatible hy
  · exact compatible_symm (first_outgoing_compatible hx)
  · exact outgoing_compatible hx hy hne

private theorem shift_not_new {u gap x : ℕ} (hg : 2 < gap) :
    shift u gap x ≠ u+2 := by
  unfold shift
  split_ifs <;> omega

private theorem new_mark_in_gap {u gap x : ℕ} (hg : x+2 < gap) :
    u < (newArc u gap x).mark ∧ (newArc u gap x).mark ≤ u+gap := by
  unfold newArc firstArc outgoing
  split_ifs <;> dsimp <;> omega

private theorem new_mark_not_vertex {u gap x w : ℕ} (hg : x+2 < gap) :
    shift u gap w ≠ (newArc u gap x).mark := by
  obtain ⟨h₁,h₂⟩ := new_mark_in_gap (u := u) hg
  unfold shift
  split_ifs <;> omega

private theorem new_mark_not_new_vertex {u gap x : ℕ} (hg : x+2 < gap) :
    u+2 ≠ (newArc u gap x).mark := by
  unfold newArc firstArc outgoing
  split_ifs <;> dsimp <;> omega

private theorem classify_inserted_arc {n : ℕ} (G H : SimpleGraph (Fin n))
    (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ) (v pivot : Fin n) (gap : ℕ)
    (hg : 2 < gap) (hold : ∀ i j, H.Adj i j → i ≠ v → j ≠ v → G.Adj i j)
    (hneighbors : ∀ w, H.Adj v w → p pivot ≤ p w) :
    ∀ i j, H.Adj i j →
      (G.Adj i j ∧ i ≠ v ∧ j ≠ v ∧
        arcOf (insertPos p v pivot gap) (insertMark p m v pivot gap) i j = shiftArc (p pivot) gap (arcOf p m i j)) ∨
      ∃ w, H.Adj v w ∧ s(i,j) = s(v,w) ∧
        arcOf (insertPos p v pivot gap) (insertMark p m v pivot gap) i j = newArc (p pivot) gap (p w) := by
  intro i j ha
  by_cases hi : i = v
  · subst i
    exact Or.inr ⟨j,ha,rfl,insert_new_arc p m v pivot gap ha.ne.symm (hneighbors j ha) hg⟩
  · by_cases hj : j = v
    · subst j
      refine Or.inr ⟨i,ha.symm,Sym2.eq_swap,?_⟩
      rw [arcOf_swap]
      exact insert_new_arc p m v pivot gap hi (hneighbors i ha.symm) hg
    · exact Or.inl ⟨hold i j ha hi hj,hi,hj,insert_old_arc p m v pivot gap hi hj⟩

/-- The graph update adds only edges incident to a previously isolated vertex. The new
neighbors are visible before insertion, and the pivot is their leftmost site. -/
theorem insert_marked_layout {n : ℕ} (G H : SimpleGraph (Fin n))
    (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ) (h : MarkedLayout G p m)
    (v pivot : Fin n) (gap : ℕ) (hgap : ∀ i, p i+2 < gap)
    (hold : ∀ i j, H.Adj i j → i ≠ v → j ≠ v → G.Adj i j)
    (hneighbor : ∀ w, H.Adj v w → p pivot ≤ p w ∧ VisibleAt G p m w)
    (hvisible : VisibleAt G p m pivot) :
    MarkedLayout H (insertPos p v pivot gap) (insertMark p m v pivot gap) := by
  let p' := insertPos p v pivot gap
  let m' := insertMark p m v pivot gap
  have hg : 2 < gap := by have := hgap pivot; omega
  have hclass := classify_inserted_arc G H p m v pivot gap hg hold
    (fun w hw => (hneighbor w hw).1)
  have hproper : ∀ i j, H.Adj i j → Proper (arcOf p' m' i j) := by
    intro i j ha
    rcases hclass i j ha with ⟨ho,hi,hj,he⟩ | ⟨w,hw,he,he'⟩
    · rw [he]
      exact shift_proper (proper_of_layout h ho) _ _
    · rw [he']
      exact new_proper (hneighbor w hw).1 (hgap w)
  have hno : ∀ i j, H.Adj i j → ∀ k, p' k ≠ (arcOf p' m' i j).mark := by
    intro i j ha k
    rcases hclass i j ha with ⟨ho,hi,hj,he⟩ | ⟨w,hw,he,he'⟩
    · rw [he]
      by_cases hk : k = v
      · simp only [p',insertPos,hk,ite_true,shiftArc,arcOf]
        exact (shift_not_new (x := m s(i,j)) hg).symm
      · simp only [p',insertPos,hk,ite_false,shiftArc,arcOf]
        exact fun hEq => h.2.2.1 i j ho k ((shift_mono _ _).injective hEq)
    · rw [he']
      by_cases hk : k = v
      · simp only [p',insertPos,hk,ite_true]
        exact new_mark_not_new_vertex (hgap w)
      · simp only [p',insertPos,hk,ite_false]
        exact new_mark_not_vertex (hgap w)
  have hcompat : ∀ i j a b, H.Adj i j → H.Adj a b → s(i,j) ≠ s(a,b) →
      Compatible (arcOf p' m' i j) (arcOf p' m' a b) := by
    intro i j a b hij hab hne
    rcases hclass i j hij with ⟨ho,hi,hj,he⟩ | ⟨w,hw,hew,he⟩ <;>
      rcases hclass a b hab with ⟨ho',ha,hb,he'⟩ | ⟨z,hz,hez,he'⟩ <;> rw [he,he']
    · exact shift_compatible (compatible_of_layout h ho ho' hne) _ _
    · exact old_new_compatible (proper_of_layout h ho) (hvisible i j ho)
        ((hneighbor z hz).2 i j ho) (h.2.2.1 i j ho pivot).symm
        (h.2.2.1 i j ho z).symm (hneighbor z hz).1 (hgap z)
    · exact compatible_symm (old_new_compatible (proper_of_layout h ho') (hvisible a b ho')
        ((hneighbor w hw).2 a b ho') (h.2.2.1 a b ho' pivot).symm
        (h.2.2.1 a b ho' w).symm (hneighbor w hw).1 (hgap w))
    · apply new_new_compatible (hgap w) (hgap z)
      intro heq
      have hzw : w = z := h.1 heq
      subst z
      exact hne (hew.trans hez.symm)
  exact ⟨insert_pos_injective h.1 v pivot gap hg,hproper,hno,
      fun i j a b hij hab hne => (hcompat i j a b hij hab hne).1,
      fun i j a b hij hab hne hl => (hcompat i j a b hij hab hne).2.1 hl⟩

/-- The new outer-contour vertex is visible to the upper page. Old contour
vertices outside the interval spanned by the new neighbors remain visible. -/
theorem insertion_preserves_visibility {n : ℕ} (G H : SimpleGraph (Fin n))
    (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ) (h : MarkedLayout G p m)
    (v pivot : Fin n) (gap : ℕ) (hgap : ∀ i, p i+2 < gap)
    (hold : ∀ i j, H.Adj i j → i ≠ v → j ≠ v → G.Adj i j)
    (hneighbor : ∀ w, H.Adj v w → p pivot ≤ p w)
    (hvisible : VisibleAt G p m pivot) :
    VisibleAt H (insertPos p v pivot gap) (insertMark p m v pivot gap) v ∧
      ∀ w, w ≠ v → VisibleAt G p m w →
        (∀ x, H.Adj v x → p w ≤ p pivot ∨ p x ≤ p w) →
        VisibleAt H (insertPos p v pivot gap) (insertMark p m v pivot gap) w := by
  have hg : 2 < gap := by have := hgap pivot; omega
  have hclass := classify_inserted_arc G H p m v pivot gap hg hold hneighbor
  constructor
  · intro i j hij
    rcases hclass i j hij with ⟨ho,hi,hj,he⟩ | ⟨x,hx,he,he'⟩
    · rw [he]
      simp only [insertPos,ite_true]
      exact new_visible_old (hvisible i j ho) (h.2.2.1 i j ho pivot).symm hg
    · rw [he']
      simp only [insertPos,ite_true]
      unfold newArc
      split_ifs
      · exact new_visible_first _
      · exact new_visible_outgoing (hgap x)
  · intro w hw hprev houtside i j hij
    rcases hclass i j hij with ⟨ho,hi,hj,he⟩ | ⟨x,hx,he,he'⟩
    · rw [he]
      simp only [insertPos,hw,ite_false]
      exact shift_visible (hprev i j ho) _ _
    · rw [he']
      simp only [insertPos,hw,ite_false]
      unfold newArc
      split_ifs
      · exact survivor_visible_first
      · exact survivor_visible_outgoing (hgap x) (houtside x hx)

#print axioms insertion_preserves_visibility

#print axioms insert_marked_layout

end MonotoneBook
