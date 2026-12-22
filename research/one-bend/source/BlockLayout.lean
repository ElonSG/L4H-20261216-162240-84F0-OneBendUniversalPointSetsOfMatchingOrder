import RotationBridge

namespace MonotoneBook

open OneBendLines Finset Set

/-- Local marked layouts on the fibres of a finite partition. The functions
are defined on the original vertex set; their conditions only concern
vertices and edges in the designated fibre. -/
structure BlockLayout {n k : ℕ} (G : SimpleGraph (Fin n)) (block : Fin n → Fin k) where
  vertex : Fin k → Fin n → ℕ
  mark : Fin k → Sym2 (Fin n) → ℕ
  sameBlock : ∀ i j, G.Adj i j → block i = block j
  inj : ∀ c, Set.InjOn (vertex c) {i | block i = c}
  between : ∀ i j, G.Adj i j →
    min (vertex (block i) i) (vertex (block i) j) < mark (block i) s(i,j) ∧
    mark (block i) s(i,j) < max (vertex (block i) i) (vertex (block i) j)
  vertex_ne_mark : ∀ i j, G.Adj i j → ∀ v, block v = block i →
    vertex (block i) v ≠ mark (block i) s(i,j)
  marks_ne : ∀ i j u v, G.Adj i j → G.Adj u v → block i = block u →
    s(i,j) ≠ s(u,v) → mark (block i) s(i,j) ≠ mark (block i) s(u,v)
  pages : ∀ i j u v, G.Adj i j → G.Adj u v → block i = block u →
    s(i,j) ≠ s(u,v) → mark (block i) s(i,j) < mark (block i) s(u,v) →
    (min (vertex (block i) u) (vertex (block i) v) ≤ min (vertex (block i) i) (vertex (block i) j) ∨
      mark (block i) s(i,j) < min (vertex (block i) u) (vertex (block i) v)) ∧
    (max (vertex (block i) u) (vertex (block i) v) ≤ max (vertex (block i) i) (vertex (block i) j) ∨
      max (vertex (block i) i) (vertex (block i) j) < mark (block i) s(u,v))

/-- Concatenate finite marked layouts in disjoint, ordered rank intervals
with a common width strictly larger than every local vertex and mark rank. -/
theorem marked_of_blocks {n k : ℕ} (G : SimpleGraph (Fin n)) (block : Fin n → Fin k)
    (L : BlockLayout G block) : ∃ p m, MarkedLayout G p m := by
  classical
  let B := (Finset.univ : Finset (Fin k × Fin n)).sup (fun a => L.vertex a.1 a.2) +
    (Finset.univ : Finset (Fin k × Sym2 (Fin n))).sup (fun a => L.mark a.1 a.2) + 1
  have hv (c : Fin k) (i : Fin n) : L.vertex c i < B := by
    have h : L.vertex c i ≤
        (Finset.univ : Finset (Fin k × Fin n)).sup (fun a => L.vertex a.1 a.2) :=
      le_sup (f := fun a => L.vertex a.1 a.2) (mem_univ (c,i))
    dsimp [B]
    omega
  have hm (c : Fin k) (e : Sym2 (Fin n)) : L.mark c e < B := by
    have h : L.mark c e ≤
        (Finset.univ : Finset (Fin k × Sym2 (Fin n))).sup (fun a => L.mark a.1 a.2) :=
      le_sup (f := fun a => L.mark a.1 a.2) (mem_univ (c,e))
    dsimp [B]
    omega
  let base (c : Fin k) := B * c.val
  have hband {a b : Fin k} (h : a < b) : base a + B ≤ base b := by
    dsimp [base]
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (show a.val + 1 ≤ b.val from h)
  let p (i : Fin n) := base (block i) + L.vertex (block i) i
  let f (i j : Fin n) := if block i = block j then
      base (block i) + L.mark (block i) s(i,j) else 0
  have hf : ∀ i j, f i j = f j i := by
    intro i j
    by_cases h : block i = block j
    · simp only [f,ite_eq_left h,ite_eq_left h.symm]
      rw [h,Sym2.eq_swap]
    · simp [f,h,Ne.symm h]
  let m := Sym2.lift ⟨f,hf⟩
  have m_edge {i j : Fin n} (h : G.Adj i j) :
      m s(i,j) = base (block i) + L.mark (block i) s(i,j) := by
    simp [m,f,L.sameBlock i j h]
  have pv (i : Fin n) : base (block i) ≤ p i ∧ p i < base (block i) + B := by
    dsimp [p]; have h := hv (block i) i; omega
  have mv {i j : Fin n} (h : G.Adj i j) :
      base (block i) ≤ m s(i,j) ∧ m s(i,j) < base (block i) + B := by
    rw [m_edge h]; have he := hm (block i) s(i,j); omega
  have pp {i j : Fin n} (h : block i < block j) : p i < p j := by
    have h1 := pv i; have h2 := pv j; have h3 := hband h; omega
  have pm {i u v : Fin n} (h : G.Adj u v) (h' : block i < block u) : p i < m s(u,v) := by
    have h1 := pv i; have h2 := mv h; have h3 := hband h'; omega
  have mp {i j u : Fin n} (h : G.Adj i j) (h' : block i < block u) : m s(i,j) < p u := by
    have h1 := mv h; have h2 := pv u; have h3 := hband h'; omega
  have mm {i j u v : Fin n} (h : G.Adj i j) (h' : G.Adj u v) (hb : block i < block u) :
      m s(i,j) < m s(u,v) := by
    have h1 := mv h; have h2 := mv h'; have h3 := hband hb; omega
  refine ⟨p,m,?_,?_,?_,?_,?_⟩
  · intro i j h
    rcases lt_trichotomy (block i) (block j) with hlt|heq|hgt
    · exact ((pp hlt).ne h).elim
    · have hi : i ∈ {a | block a = block i} := rfl
      have hj : j ∈ {a | block a = block i} := heq.symm
      apply L.inj (block i) hi hj
      dsimp [p] at h
      rw [← heq] at h
      omega
    · exact ((pp hgt).ne h.symm).elim
  · intro i j h
    have hb := L.sameBlock i j h
    have hloc := L.between i j h
    rw [m_edge h]
    dsimp [p]
    rw [← hb]
    omega
  · intro i j h v
    rcases lt_trichotomy (block v) (block i) with hlt|heq|hgt
    · exact (pm h hlt).ne
    · rw [m_edge h]
      dsimp [p]
      rw [heq]
      have hloc := L.vertex_ne_mark i j h v heq
      omega
    · exact (mp h hgt).ne.symm
  · intro i j u v hij huv hne
    rcases lt_trichotomy (block i) (block u) with hlt|heq|hgt
    · exact (mm hij huv hlt).ne
    · rw [m_edge hij,m_edge huv,← heq]
      have hloc := L.marks_ne i j u v hij huv heq hne
      omega
    · exact (mm huv hij hgt).ne.symm
  · intro i j u v hij huv hne horder
    have hbij := L.sameBlock i j hij
    have hbuv := L.sameBlock u v huv
    rcases lt_trichotomy (block i) (block u) with hlt|heq|hgt
    · refine ⟨Or.inr (lt_min (mp hij hlt) (mp hij (hlt.trans_le hbuv.le))), Or.inr ?_⟩
      exact max_lt (pm huv hlt) (pm huv (hbij.ge.trans_lt hlt))
    · rw [m_edge hij,m_edge huv,← heq] at horder
      have hloc := L.pages i j u v hij huv heq hne (Nat.lt_of_add_lt_add_left horder)
      rw [m_edge hij,m_edge huv]
      dsimp [p]
      rw [← hbij,← hbuv,← heq]
      omega
    · exact ((mm huv hij hgt).not_gt horder).elim

#print axioms marked_of_blocks

end MonotoneBook
