import BookSchedule
import ShiftAlgorithm

namespace MonotoneBook

open OneBendLines
open Papers.arxiv_2410_12083

def relabelGraph {n m : ℕ} (T : SimpleGraph (Fin n)) (e : Fin m ≃ Fin n) :
    SimpleGraph (Fin m) where
  Adj i j := T.Adj (e i) (e j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

private theorem some_mem {α : Type} {l : List α} {i : ℕ} {a : α}
    (h : l[i]? = some a) : a ∈ l := by
  by_cases hi : i < l.length
  · rw [List.getElem?_eq_getElem hi] at h
    have he := Option.some.inj h
    exact he ▸ List.getElem_mem hi
  · have hn : l[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hi)
    rw [hn] at h
    contradiction

/-- The contiguous contour-neighbor data of the cited canonical-ordering
formalization gives a schedule for our monotone two-page insertion theorem. -/
def scheduleOfCanonical {n : ℕ} {T : SimpleGraph (Fin n)} (C : CanonicalOrdering T) :
    Schedule (relabelGraph T C.equiv) where
  nonempty := by have := C.hn; omega
  contour k := if k = 0 then [⟨0,by have := C.hn; omega⟩]
    else if k = 1 then [⟨0,by have := C.hn; omega⟩,⟨1,by have := C.hn; omega⟩]
    else C.contour k
  initial := by simp
  step := by
    intro k hk
    have hn := C.hn
    let z : Fin C.n := ⟨0,by omega⟩
    let o : Fin C.n := ⟨1,by omega⟩
    by_cases h0 : k = 0
    · subst k
      refine ⟨[],[],[],z,?_,?_,?_⟩
      · simp [z]
      · simp [z]
      · intro w hw hadj
        exact Or.inl (Fin.ext (by dsimp [z]; omega))
    · by_cases h1 : k = 1
      · subst k
        refine ⟨[],[],[o],z,?_,?_,?_⟩
        · simp [z,o]
        · simp [z,o,C.contour_two]
        · intro w hw hadj
          by_cases he : w.val = 0
          · exact Or.inl (Fin.ext he)
          · right; right
            have he' : w = o := Fin.ext (by dsimp [o]; omega)
            simp [he']
      · have hk2 : 2 ≤ k := by omega
        let cs := C.contour k
        let lo := C.p (k+1)
        let hi := C.q (k+1)
        obtain ⟨hlohi,hhi⟩ := C.pq_bounds k hk2 hk
        have hl : lo < cs.length := by dsimp [lo,hi,cs] at *; omega
        let a : Fin C.n := cs[lo]
        let L := cs.take lo
        let D := (cs.drop (lo+1)).take (hi-(lo+1))
        let R := cs.drop hi
        have htake : cs.take (lo+1) = L ++ [a] := List.take_succ_eq_append_getElem hl
        have hdrop : (cs.drop (lo+1)).drop (hi-(lo+1)) = R := by
          dsimp [R]
          rw [List.drop_drop, Nat.add_sub_of_le (by dsimp [lo,hi]; omega)]
        have hrest : cs.drop (lo+1) = D ++ R := by
          rw [← hdrop]
          exact (List.take_append_drop _ _).symm
        refine ⟨L,D,R,a,?_,?_,?_⟩
        · simp only [h0,h1,ite_false]
          change cs = (L ++ [a]) ++ (D ++ R)
          rw [← htake,← hrest,List.take_append_drop]
        · have h2 : k+1 ≠ 0 := by omega
          have h3 : k+1 ≠ 1 := by omega
          simp only [h2,h3,ite_false]
          rw [C.contour_succ k hk2 hk]
          change cs.take (lo+1) ++ [⟨k+1,hk⟩] ++ R = _
          rw [htake]
          simp [List.append_assoc]
        · intro w hw hadj
          have hn' : w.val < k+1 := by omega
          have hadj' : T.Adj (C.equiv ⟨k+1,hk⟩) (C.equiv w) := hadj
          obtain ⟨j,hj₁,hj₂,hj⟩ := (C.adj_iff_mem_slice (k+1) (by omega) hk w hn').mp hadj'
          have hkj : k+1-1 = k := by omega
          rw [hkj] at hj
          change cs[j]? = some w at hj
          have hj₁' : lo ≤ j := hj₁
          have hj₂' : j ≤ hi := hj₂
          by_cases hp : j = lo
          · subst j
            rw [List.getElem?_eq_getElem hl] at hj
            exact Or.inl (Option.some.inj hj).symm
          · by_cases hq : j = hi
            · subst j
              right; right
              have he : (R.take 1)[0]? = some w := by
                dsimp [R]
                rw [List.getElem?_take, ite_eq_left (by decide : 0 < 1), List.getElem?_drop, Nat.add_zero]
                exact hj
              exact some_mem he
            · right; left
              have hpos : lo+1 ≤ j := by omega
              have hinner : j-(lo+1) < hi-(lo+1) := by omega
              have he : D[j-(lo+1)]? = some w := by
                dsimp [D]
                rw [List.getElem?_take,ite_eq_left hinner,List.getElem?_drop,Nat.add_sub_of_le hpos]
                exact hj
              exact some_mem he

private theorem map_equiv_sym2_injective {n m : ℕ} (e : Fin n ≃ Fin m) :
    Function.Injective (Sym2.map e) := by
  have hinv : Function.LeftInverse (Sym2.map e.symm) (Sym2.map e) := by
    intro s
    induction s using Sym2.ind with
    | h a b => simp [Sym2.map_mk]
  exact hinv.injective

theorem marked_relabel {n m : ℕ} (T : SimpleGraph (Fin n)) (e : Fin m ≃ Fin n)
    (p : Fin m → ℕ) (marks : Sym2 (Fin m) → ℕ) (h : MarkedLayout (relabelGraph T e) p marks) :
    MarkedLayout T (p ∘ e.symm) (marks ∘ Sym2.map e.symm) := by
  have ha (i j : Fin n) (hij : T.Adj i j) : (relabelGraph T e).Adj (e.symm i) (e.symm j) := by
    simpa [relabelGraph] using hij
  have hne (i j u v : Fin n) (hneq : s(i,j) ≠ s(u,v)) :
      s(e.symm i,e.symm j) ≠ s(e.symm u,e.symm v) := by
    intro hh
    apply hneq
    apply map_equiv_sym2_injective e.symm
    simpa [Sym2.map_mk] using hh
  refine ⟨h.1.comp e.symm.injective,?_,?_,?_,?_⟩
  · intro i j hij
    simpa only [Function.comp_apply,Sym2.map_mk] using h.2.1 (e.symm i) (e.symm j) (ha i j hij)
  · intro i j hij k
    simpa only [Function.comp_apply,Sym2.map_mk] using h.2.2.1 (e.symm i) (e.symm j) (ha i j hij) (e.symm k)
  · intro i j u v hij huv hn
    simpa only [Function.comp_apply,Sym2.map_mk] using h.2.2.2.1 (e.symm i) (e.symm j) (e.symm u) (e.symm v) (ha i j hij) (ha u v huv) (hne i j u v hn)
  · intro i j u v hij huv hn hl
    simp only [Function.comp_apply,Sym2.map_mk] at hl ⊢
    exact h.2.2.2.2 (e.symm i) (e.symm j) (e.symm u) (e.symm v) (ha i j hij) (ha u v huv) (hne i j u v hn) hl

theorem marked_canonical {n : ℕ} (T : SimpleGraph (Fin n)) (C : CanonicalOrdering T) :
    ∃ p m, MarkedLayout T p m := by
  obtain ⟨p,m,h⟩ := marked_of_schedule (relabelGraph T C.equiv) (scheduleOfCanonical C)
  exact ⟨_,_,marked_relabel T C.equiv p m h⟩

theorem marked_subgraph {n : ℕ} {G T : SimpleGraph (Fin n)} (hGT : G ≤ T)
    {p : Fin n → ℕ} {m : Sym2 (Fin n) → ℕ} (h : MarkedLayout T p m) : MarkedLayout G p m := by
  exact ⟨h.1,fun i j hij => h.2.1 i j (hGT hij),
    fun i j hij => h.2.2.1 i j (hGT hij),
    fun i j u v hij huv => h.2.2.2.1 i j u v (hGT hij) (hGT huv),
    fun i j u v hij huv => h.2.2.2.2 i j u v (hGT hij) (hGT huv)⟩

#print axioms scheduleOfCanonical
#print axioms marked_canonical

end MonotoneBook
