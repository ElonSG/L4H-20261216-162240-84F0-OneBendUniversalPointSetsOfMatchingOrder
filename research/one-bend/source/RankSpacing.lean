import IntegerLayout

namespace OneBendLines

open Finset

def rankCount {n : ℕ} (p : Fin n → ℕ) (t : ℕ) : ℕ :=
  (univ.filter fun i => p i < t).card

theorem rankCount_mono {n : ℕ} (p : Fin n → ℕ) : Monotone (rankCount p) := by
  intro t u h
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le h⟩

theorem rankCount_strict {n : ℕ} (p : Fin n → ℕ) {t u : ℕ}
    (h : t ≤ u) (w : ∃ i, t ≤ p i ∧ p i < u) :
    rankCount p t < rankCount p u := by
  obtain ⟨i,hi,hj⟩ := w
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro j hj'
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj').2.trans_le h⟩
  · intro he
    have hm : i ∈ univ.filter (fun j => p j < u) := mem_filter.mpr ⟨mem_univ _,hj⟩
    rw [← he] at hm
    exact (not_lt_of_ge hi) (mem_filter.mp hm).2

theorem rankCount_lt_n {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    rankCount p (p i) < n := by
  have hm : i ∉ univ.filter (fun j => p j < p i) := by simp
  have hc : (univ.filter (fun j => p j < p i)).card < (univ : Finset (Fin n)).card := by
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun h => hm (by rw [h]; exact mem_univ i)⟩)
  simpa [rankCount] using hc

noncomputable def rankPerm {n : ℕ} (p : Fin n → ℕ) (hinj : Function.Injective p) :
    Equiv.Perm (Fin n) := by
  let f (i : Fin n) : Fin n := ⟨rankCount p (p i),rankCount_lt_n p i⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra hij
    have hneq : p i ≠ p j := fun h => hij (hinj h)
    have heq := congrArg Fin.val he
    rcases lt_or_gt_of_ne hneq with h | h
    · exact (ne_of_lt (rankCount_strict p h.le ⟨i,le_rfl,h⟩)) heq
    · exact (ne_of_lt (rankCount_strict p h.le ⟨j,le_rfl,h⟩)) heq.symm
  exact Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩

@[simp] theorem rankPerm_val {n : ℕ} (p : Fin n → ℕ) (hinj : Function.Injective p) (i : Fin n) :
    (rankPerm p hinj i).val = rankCount p (p i) := rfl

noncomputable def packedPosition {n : ℕ} (p : Fin n → ℕ) (M t : ℕ) : ℕ :=
  if ∃ i, p i = t then rankCount p t*M
  else (rankCount p t-1)*M+(t+1)

theorem packedPosition_vertex {n : ℕ} (p : Fin n → ℕ) (M : ℕ) (i : Fin n) :
    packedPosition p M (p i) = rankCount p (p i)*M := by
  unfold packedPosition
  rw [ite_eq_left ⟨i,rfl⟩]

/-- Stretch all marked positions so that the vertex ranks are spaced by M.
Every relevant nonvertex position has a vertex strictly before it. -/
theorem packedPosition_strict {n : ℕ} (p : Fin n → ℕ) (M t u : ℕ)
    (hM : 0 < M) (h : t < u) (htM : t+1 < M)
    (ht : ∃ i, p i ≤ t) (hu : ∃ i, p i ≤ u) :
    packedPosition p M t < packedPosition p M u := by
  let r := rankCount p t
  let s := rankCount p u
  have hrs : r ≤ s := rankCount_mono p h.le
  have hrS : ¬ (∃ i, p i = t) → 0 < r := by
    intro hn
    obtain ⟨i,hi⟩ := ht
    have hi' : p i < t := lt_of_le_of_ne hi (fun he => hn ⟨i,he⟩)
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi'⟩⟩
  have hsS : ¬ (∃ i, p i = u) → 0 < s := by
    intro hn
    obtain ⟨i,hi⟩ := hu
    have hi' : p i < u := lt_of_le_of_ne hi (fun he => hn ⟨i,he⟩)
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi'⟩⟩
  unfold packedPosition
  by_cases tv : ∃ i, p i = t
  · rw [ite_eq_left tv]
    have hrs' : r < s := by
      obtain ⟨i,he⟩ := tv
      exact rankCount_strict p h.le ⟨i,by omega,by omega⟩
    by_cases uv : ∃ i, p i = u
    · rw [ite_eq_left uv]
      exact Nat.mul_lt_mul_of_pos_right hrs' hM
    · rw [ite_eq_right uv]
      have hh := Nat.mul_le_mul_right M (show r ≤ s-1 by omega)
      change r*M < (s-1)*M+(u+1)
      omega
  · rw [ite_eq_right tv]
    have hr := hrS tv
    have hleft : (r-1)*M+(t+1) < r*M := by
      have he : (r-1+1)*M = r*M := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      rw [Nat.add_mul,one_mul] at he
      omega
    by_cases uv : ∃ i, p i = u
    · rw [ite_eq_left uv]
      exact hleft.trans_le (Nat.mul_le_mul_right M hrs)
    · rw [ite_eq_right uv]
      change (r-1)*M+(t+1) < (s-1)*M+(u+1)
      have hh := Nat.mul_le_mul_right M (show r-1 ≤ s-1 by omega)
      omega

#print axioms rankPerm_val
#print axioms packedPosition_strict

end OneBendLines
