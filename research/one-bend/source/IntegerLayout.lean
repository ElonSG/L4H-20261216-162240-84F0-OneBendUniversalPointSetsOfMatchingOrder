import GraphBends

namespace OneBendLines

noncomputable def codeX (i : ℕ) : ℝ := -((1/32:ℝ)^i)

theorem code_negative (i : ℕ) : codeX i < 0 := by
  unfold codeX
  exact neg_lt_zero.mpr (by positivity)

theorem code_separation {i j : ℕ} (h : i < j) :
    codeX i ≤ 16*codeX j ∧ codeX i/2 < codeX j := by
  have hp : (1/32:ℝ)^j ≤ (1/32:ℝ)^(i+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_succ] at hp
  have hn := code_negative j
  unfold codeX at *
  constructor <;> linarith

theorem code_strictMono : StrictMono codeX := by
  intro i j h
  have hs := (code_separation h).1
  have hn := code_negative j
  linarith

private theorem code_min (i j : ℕ) :
    min (codeX i) (codeX j) = codeX (min i j) := by
  rcases le_total i j with h | h
  · rw [min_eq_left h,min_eq_left (code_strictMono.monotone h)]
  · rw [min_eq_right h,min_eq_right (code_strictMono.monotone h)]

private theorem code_max (i j : ℕ) :
    max (codeX i) (codeX j) = codeX (max i j) := by
  rcases le_total i j with h | h
  · rw [max_eq_right h,max_eq_right (code_strictMono.monotone h)]
  · rw [max_eq_left h,max_eq_left (code_strictMono.monotone h)]

/-- The purely order-theoretic data sufficient for the geometric construction
on a linearly ordered set of vertex and mark positions. -/
def MarkedLayout {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin n → ℕ) (mark : Sym2 (Fin n) → ℕ) : Prop :=
  Function.Injective p ∧
  (∀ i j, G.Adj i j → min (p i) (p j) < mark s(i,j) ∧ mark s(i,j) < max (p i) (p j)) ∧
  (∀ i j, G.Adj i j → ∀ k, p k ≠ mark s(i,j)) ∧
  (∀ i j u v, G.Adj i j → G.Adj u v → s(i,j) ≠ s(u,v) → mark s(i,j) ≠ mark s(u,v)) ∧
  (∀ i j u v, G.Adj i j → G.Adj u v → s(i,j) ≠ s(u,v) →
    mark s(i,j) < mark s(u,v) →
    (min (p u) (p v) ≤ min (p i) (p j) ∨ mark s(i,j) < min (p u) (p v)) ∧
    (max (p u) (p v) ≤ max (p i) (p j) ∨ max (p i) (p j) < mark s(u,v)))

theorem marked_layout_draws {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin n → ℕ) (mark : Sym2 (Fin n) → ℕ) (h : MarkedLayout G p mark) :
    oneBend45 G (graphSites (codeX ∘ p)) (edgeBends (codeX ∘ p) (codeX ∘ mark)) := by
  obtain ⟨hinj,hbetween,hvertices,hmarks,hpages⟩ := h
  apply graph_one_bend
  · exact code_strictMono.injective.comp hinj
  · intro i
    exact code_negative (p i)
  · intro i j hij
    obtain ⟨h₁,h₂⟩ := hbetween i j hij
    simp only [Function.comp_apply,code_min,code_max]
    exact ⟨(code_separation h₁).1,(code_separation h₂).2⟩
  · intro i j hij k
    rcases lt_or_gt_of_ne (hvertices i j hij k) with hk | hk
    · exact Or.inl (code_strictMono hk)
    · exact Or.inr (code_separation hk).2
  · intro i j u v hij huv hne
    exact fun he => hmarks i j u v hij huv hne (code_strictMono.injective he)
  · intro i j u v hij huv hne hlt
    have horder := code_strictMono.lt_iff_lt.mp hlt
    obtain ⟨hupper,hlower⟩ := hpages i j u v hij huv hne horder
    simp only [Function.comp_apply,code_min,code_max]
    refine ⟨(code_separation horder).2,?_,?_⟩
    · rcases hupper with h | h
      · exact Or.inl (code_strictMono.monotone h)
      · exact Or.inr (code_separation h).2
    · rcases hlower with h | h
      · exact Or.inl (code_strictMono.monotone h)
      · exact Or.inr (code_strictMono h)

/-- For a fixed positive code spacing M, permutations of the vertex ranks
all use one common set of n sites. -/
theorem universal_from_marked_layouts (n M : ℕ) (hM : 0 < M)
    (layouts : ∀ G : SimpleGraph (Fin n), planar45 G →
      ∃ rank : Equiv.Perm (Fin n), ∃ mark : Sym2 (Fin n) → ℕ,
        MarkedLayout G (fun i => (rank i).val*M) mark) :
    ∃ P : Finset Pt45, P.card = n ∧
      ∀ G : SimpleGraph (Fin n), planar45 G →
        ∃ p b, oneBend45 G p b ∧ ∀ i, p i ∈ P := by
  classical
  let sites := graphSites (fun i : Fin n => codeX (i.val*M))
  have hinj : Function.Injective sites := by
    intro i j h
    apply Fin.ext
    have hx := congrArg (fun p : Pt45 => p 0) h
    have he : i.val*M = j.val*M := code_strictMono.injective hx
    exact Nat.eq_of_mul_eq_mul_right hM he
  refine ⟨Finset.univ.image sites, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  · intro G planar
    obtain ⟨rank,mark,hlayout⟩ := layouts G planar
    let p := fun i : Fin n => (rank i).val*M
    refine ⟨graphSites (codeX ∘ p),edgeBends (codeX ∘ p) (codeX ∘ mark),
      marked_layout_draws G p mark hlayout,?_⟩
    intro i
    apply Finset.mem_image.mpr
    exact ⟨rank i,Finset.mem_univ _,rfl⟩

#print axioms code_separation
#print axioms marked_layout_draws
#print axioms universal_from_marked_layouts

end OneBendLines
