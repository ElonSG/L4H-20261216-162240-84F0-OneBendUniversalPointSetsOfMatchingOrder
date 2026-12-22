import BookGraph
import LayoutUniversal

namespace MonotoneBook

open OneBendLines

def prefixGraph {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := T.Adj i j ∧ i.val ≤ k ∧ j.val ≤ k
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨by
    intro i h
    exact h.1.ne rfl⟩

structure ContourState {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) (contour : List (Fin n)) where
  p : Fin n → ℕ
  marks : Sym2 (Fin n) → ℕ
  layout : MarkedLayout (prefixGraph T k) p marks
  active : ∀ x ∈ contour, x.val ≤ k
  ordered : contour.Pairwise (fun a b => p a < p b)
  visible : ∀ x ∈ contour, VisibleAt (prefixGraph T k) p marks x

private theorem prefix_zero_no_edges {n : ℕ} (T : SimpleGraph (Fin n)) (i j : Fin n) :
    ¬ (prefixGraph T 0).Adj i j := by
  rintro ⟨ha,hi,hj⟩
  exact ha.ne (Fin.ext (by omega))

def initialState {n : ℕ} (T : SimpleGraph (Fin n)) (hn : 0 < n) :
    ContourState T 0 [⟨0,hn⟩] := by
  let p : Fin n → ℕ := Fin.val
  let m : Sym2 (Fin n) → ℕ := fun _ => 0
  have hno := prefix_zero_no_edges T
  refine ⟨p,m,⟨Fin.val_injective,?_,?_,?_,?_⟩,?_,List.pairwise_singleton _ _,?_⟩
  · intro i j h
    exact (hno i j h).elim
  · intro i j h
    exact (hno i j h).elim
  · intro i j a b h
    exact (hno i j h).elim
  · intro i j a b h
    exact (hno i j h).elim
  · intro x hx
    simp only [List.mem_singleton] at hx
    simp [hx]
  · intro x hx i j h
    exact (hno i j h).elim

private theorem last_le {n : ℕ} {p : Fin n → ℕ} {L : List (Fin n)} {a w : Fin n}
    (h : (L ++ [a]).Pairwise (fun x y => p x < p y)) (hw : w ∈ L ++ [a]) :
    p w ≤ p a := by
  rcases List.mem_append.mp hw with hw|hw
  · exact ((List.pairwise_append.mp h).2.2 w hw a (by simp)).le
  · simp only [List.mem_singleton] at hw
    rw [hw]

private theorem head_le {n : ℕ} {p : Fin n → ℕ} {R : List (Fin n)} {x w : Fin n}
    (h : R.Pairwise (fun a b => p a < p b)) (hx : x ∈ R.take 1) (hw : w ∈ R) :
    p x ≤ p w := by
  cases R with
  | nil => simp at hx
  | cons y ys =>
    simp only [List.take_succ_cons,List.take_zero,List.mem_singleton] at hx
    subst x
    rcases List.mem_cons.mp hw with he|hm
    · simp [he]
    · exact ((List.pairwise_cons.mp h).1 w hm).le

private theorem prefix_step_old {n k : ℕ} (T : SimpleGraph (Fin n)) (hk : k+1 < n)
    (i j : Fin n) (ha : (prefixGraph T (k+1)).Adj i j)
    (hi : i ≠ ⟨k+1,hk⟩) (hj : j ≠ ⟨k+1,hk⟩) : (prefixGraph T k).Adj i j := by
  have hi' : i.val ≠ k+1 := fun e => hi (Fin.ext e)
  have hj' : j.val ≠ k+1 := fun e => hj (Fin.ext e)
  exact ⟨ha.1,by have := ha.2.1; omega,by have := ha.2.2; omega⟩

/-- Inserting the next vertex in the contour, discarding an open interval of
old contour vertices. Every new neighbor is the pivot, a discarded vertex,
or the first surviving vertex to the right. -/
def contourStep {n : ℕ} (T : SimpleGraph (Fin n)) {k : ℕ} (hk : k+1 < n)
    (L D R : List (Fin n)) (pivot : Fin n)
    (st : ContourState T k ((L ++ [pivot]) ++ (D ++ R)))
    (hn : ∀ w : Fin n, w.val ≤ k → T.Adj ⟨k+1,hk⟩ w →
      w = pivot ∨ w ∈ D ∨ w ∈ R.take 1) :
    ContourState T (k+1) ((L ++ [pivot]) ++ (⟨k+1,hk⟩ :: R)) := by
  classical
  let v : Fin n := ⟨k+1,hk⟩
  let l := L ++ [pivot]
  let g := prefixGraph T k
  let g' := prefixGraph T (k+1)
  let gap := (Finset.univ : Finset (Fin n)).sup st.p + 3
  let p' := insertPos st.p v pivot gap
  let m' := insertMark st.p st.marks v pivot gap
  have hgap (i : Fin n) : st.p i+2 < gap := by
    dsimp [gap]
    have := Finset.le_sup (f := st.p) (Finset.mem_univ i)
    omega
  have hpivot : pivot ∈ l := by simp [l]
  obtain ⟨hl,hrest,hcross⟩ := List.pairwise_append.mp st.ordered
  obtain ⟨hd,hr,hDR⟩ := List.pairwise_append.mp hrest
  have memleft {w : Fin n} (hw : w ∈ l) : w ∈ l ++ (D ++ R) := List.mem_append_left _ hw
  have memrest {w : Fin n} (hw : w ∈ D ++ R) : w ∈ l ++ (D ++ R) := List.mem_append_right _ hw
  have memright {w : Fin n} (hw : w ∈ R) : w ∈ l ++ (D ++ R) := memrest (List.mem_append_right _ hw)
  have memdrop {w : Fin n} (hw : w ∈ D) : w ∈ l ++ (D ++ R) := memrest (List.mem_append_left _ hw)
  have oldNe {w : Fin n} (hw : w ∈ l ++ (D ++ R)) : w ≠ v := by
    intro he
    have := st.active w hw
    rw [he] at this
    dsimp [v] at this
    omega
  have hold : ∀ i j, g'.Adj i j → i ≠ v → j ≠ v → g.Adj i j := prefix_step_old T hk
  have classify {w : Fin n} (h : g'.Adj v w) : w = pivot ∨ w ∈ D ∨ w ∈ R.take 1 := by
    have hneq : w.val ≠ k+1 := fun e => h.1.ne (Fin.ext e.symm)
    have hle : w.val ≤ k := by have := h.2.2; omega
    exact hn w hle h.1
  have hneighbors : ∀ w, g'.Adj v w → st.p pivot ≤ st.p w ∧ VisibleAt g st.p st.marks w := by
    intro w hw
    rcases classify hw with he|hd'|hr'
    · subst w
      exact ⟨le_rfl,st.visible pivot (memleft hpivot)⟩
    · exact ⟨(hcross pivot hpivot w (List.mem_append_left _ hd')).le, st.visible w (memdrop hd')⟩
    · have hm := List.mem_of_mem_take hr'
      exact ⟨(hcross pivot hpivot w (List.mem_append_right _ hm)).le,st.visible w (memright hm)⟩
  have hvpivot := st.visible pivot (memleft hpivot)
  have hlayout := insert_marked_layout g g' st.p st.marks st.layout v pivot gap hgap hold hneighbors hvpivot
  obtain ⟨hvnew,hvold⟩ := insertion_preserves_visibility g g' st.p st.marks st.layout v pivot gap hgap hold
    (fun w hw => (hneighbors w hw).1) hvpivot
  have hleftpos : ∀ w ∈ l, st.p w ≤ st.p pivot := fun w hw => last_le hl hw
  have hrightpos : ∀ w ∈ R, st.p pivot < st.p w :=
    fun w hw => hcross pivot hpivot w (List.mem_append_right _ hw)
  have oldPos {w : Fin n} (hw : w ∈ l ++ (D ++ R)) :
      p' w = shift (st.p pivot) gap (st.p w) := by simp [p',insertPos,oldNe hw]
  have left_new (w : Fin n) (hw : w ∈ l) : p' w < p' v := by
    rw [oldPos (memleft hw)]
    simp [p',insertPos,shift,hleftpos w hw]
    have := hleftpos w hw
    omega
  have new_right (w : Fin n) (hw : w ∈ R) : p' v < p' w := by
    rw [oldPos (memright hw)]
    simp [p',insertPos,shift,Nat.not_le.mpr (hrightpos w hw)]
    have := hrightpos w hw
    omega
  refine ⟨p',m',hlayout,?_,?_,?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hL|hrest'
    · exact Nat.le_succ_of_le (st.active w (memleft hL))
    · rcases List.mem_cons.mp hrest' with rfl|hR
      · exact le_rfl
      · exact Nat.le_succ_of_le (st.active w (memright hR))
  · apply List.pairwise_append.mpr
    refine ⟨?_,?_,?_⟩
    · apply hl.imp_of_mem
      intro a b ha hb hab
      rw [oldPos (memleft ha),oldPos (memleft hb)]
      exact shift_mono _ _ hab
    · apply List.pairwise_cons.mpr
      refine ⟨new_right,?_⟩
      apply hr.imp_of_mem
      intro a b ha hb hab
      rw [oldPos (memright ha),oldPos (memright hb)]
      exact shift_mono _ _ hab
    · intro a ha b hb
      rcases List.mem_cons.mp hb with rfl|hb'
      · exact left_new a ha
      · rw [oldPos (memleft ha),oldPos (memright hb')]
        exact shift_mono _ _ (hcross a ha b (List.mem_append_right _ hb'))
  · intro w hw
    rcases List.mem_append.mp hw with hL|hrest'
    · exact hvold w (oldNe (memleft hL)) (st.visible w (memleft hL))
        (fun _ _ => Or.inl (hleftpos w hL))
    · rcases List.mem_cons.mp hrest' with rfl|hR
      · exact hvnew
      · refine hvold w (oldNe (memright hR)) (st.visible w (memright hR)) ?_
        intro x hx
        right
        rcases classify hx with rfl|hD'|hR'
        · exact (hrightpos w hR).le
        · exact (hDR x hD' w hR).le
        · exact head_le hr hR' hR

/-- An abstract canonical contour schedule, in the order of the Fin labels.
A step preserves the left prefix and right suffix of the old contour. -/
structure Schedule {n : ℕ} (T : SimpleGraph (Fin n)) where
  nonempty : 0 < n
  contour : ℕ → List (Fin n)
  initial : contour 0 = [⟨0,nonempty⟩]
  step : ∀ k (hk : k+1 < n), ∃ (L D R : List (Fin n)) (a : Fin n),
    contour k = (L ++ [a]) ++ (D ++ R) ∧
    contour (k+1) = (L ++ [a]) ++ (⟨k+1,hk⟩ :: R) ∧
    ∀ w : Fin n, w.val ≤ k → T.Adj ⟨k+1,hk⟩ w →
      w = a ∨ w ∈ D ∨ w ∈ R.take 1

theorem marked_of_schedule {n : ℕ} (T : SimpleGraph (Fin n)) (S : Schedule T) :
    ∃ p m, MarkedLayout T p m := by
  have hstate : ∀ k, k < n → Nonempty (ContourState T k (S.contour k)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [S.initial]
      exact ⟨initialState T S.nonempty⟩
    | succ k ih =>
      intro hk
      obtain ⟨st⟩ := ih (by omega)
      obtain ⟨L,D,R,a,hbefore,hafter,hadj⟩ := S.step k hk
      rw [hbefore] at st
      rw [hafter]
      exact ⟨contourStep T hk L D R a st hadj⟩
  obtain ⟨st⟩ := hstate (n-1) (by have := S.nonempty; omega)
  have hfull : prefixGraph T (n-1) = T := by
    ext i j
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h,by have := i.isLt; omega,by have := j.isLt; omega⟩
  have hh := st.layout
  rw [hfull] at hh
  exact ⟨st.p,st.marks,hh⟩

#print axioms marked_of_schedule

end MonotoneBook
