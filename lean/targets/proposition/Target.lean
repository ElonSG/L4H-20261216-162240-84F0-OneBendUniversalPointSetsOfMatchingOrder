import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Basic

abbrev Pt45 := EuclideanSpace ℝ (Fin 2)

def Drawing45 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45) : Prop :=
  Function.Injective p ∧
    ∀ u v x y, G.Adj u v → G.Adj x y → s(u,v) ≠ s(x,y) →
      segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆
        p '' (({u,v} : Set (Fin n)) ∩ {x,y})

def Strict45 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45) : Prop :=
  Drawing45 G p ∧ ∀ u v, G.Adj u v → ∀ w, p w ∈ segment ℝ (p u) (p v) → w = u ∨ w = v

def planar45 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p, Strict45 G p

def path45 {n : ℕ} (p : Fin n → Pt45) (b : Sym2 (Fin n) → Pt45)
    (i j : Fin n) : Set Pt45 :=
  segment ℝ (p i) (b s(i,j)) ∪ segment ℝ (b s(i,j)) (p j)

def oneBend45 {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Pt45)
    (b : Sym2 (Fin n) → Pt45) : Prop :=
  Function.Injective p ∧
  (∀ i j, G.Adj i j →
    segment ℝ (p i) (b s(i,j)) ∩ segment ℝ (b s(i,j)) (p j) = {b s(i,j)}) ∧
  (∀ i j, G.Adj i j → ∀ w, p w ∈ path45 p b i j → w = i ∨ w = j) ∧
  ∀ i j u v, G.Adj i j → G.Adj u v → s(i,j) ≠ s(u,v) →
    path45 p b i j ∩ path45 p b u v ⊆
      p '' (({i,j} : Set (Fin n)) ∩ {u,v})

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, ∃ P : Finset Pt45, P.card = n ∧
    ∀ G : SimpleGraph (Fin n), planar45 G →
      ∃ p b, oneBend45 G p b ∧ ∀ i, p i ∈ P