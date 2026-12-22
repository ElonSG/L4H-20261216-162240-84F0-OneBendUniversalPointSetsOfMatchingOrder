import Mathlib.Tactic

namespace MonotoneBook

structure Arc where
  left : ℕ
  mark : ℕ
  right : ℕ
  deriving DecidableEq

def Proper (a : Arc) : Prop := a.left < a.mark ∧ a.mark < a.right

def Ordered (a b : Arc) : Prop :=
  (b.left ≤ a.left ∨ a.mark < b.left) ∧
  (b.right ≤ a.right ∨ a.right < b.mark)

def Compatible (a b : Arc) : Prop :=
  a.mark ≠ b.mark ∧ (a.mark < b.mark → Ordered a b) ∧
    (b.mark < a.mark → Ordered b a)

def Visible (a : Arc) (x : ℕ) : Prop := x ≤ a.mark ∨ a.right ≤ x

def shift (pivot gap x : ℕ) : ℕ := if x ≤ pivot then x else x + gap

def shiftArc (pivot gap : ℕ) (a : Arc) : Arc :=
  ⟨shift pivot gap a.left, shift pivot gap a.mark, shift pivot gap a.right⟩

def firstArc (pivot : ℕ) : Arc := ⟨pivot,pivot+1,pivot+2⟩

def outgoing (pivot gap x : ℕ) : Arc := ⟨pivot+2,pivot+gap-x,x+gap⟩

theorem shift_mono (pivot gap : ℕ) : StrictMono (shift pivot gap) := by
  intro a b h
  unfold shift
  split_ifs <;> omega

theorem shift_le_iff (pivot gap a b : ℕ) :
    shift pivot gap a ≤ shift pivot gap b ↔ a ≤ b :=
  (shift_mono pivot gap).le_iff_le

theorem shift_lt_iff (pivot gap a b : ℕ) :
    shift pivot gap a < shift pivot gap b ↔ a < b :=
  (shift_mono pivot gap).lt_iff_lt

theorem shift_proper {a : Arc} (h : Proper a) (pivot gap : ℕ) :
    Proper (shiftArc pivot gap a) := by
  simpa [Proper,shiftArc,shift_lt_iff] using h

theorem compatible_symm {a b : Arc} (h : Compatible a b) : Compatible b a := by
  exact ⟨h.1.symm,h.2.2,h.2.1⟩

theorem shift_compatible {a b : Arc} (h : Compatible a b) (pivot gap : ℕ) :
    Compatible (shiftArc pivot gap a) (shiftArc pivot gap b) := by
  unfold Compatible Ordered at *
  simp [shiftArc, (shift_mono pivot gap).injective.eq_iff, shift_lt_iff, shift_le_iff] at *
  exact h

theorem shift_visible {a : Arc} {x : ℕ} (h : Visible a x) (pivot gap : ℕ) :
    Visible (shiftArc pivot gap a) (shift pivot gap x) := by
  simpa [Visible,shiftArc,shift_le_iff] using h

theorem first_proper (pivot : ℕ) : Proper (firstArc pivot) := by
  simp [Proper,firstArc]

theorem outgoing_proper {pivot gap x : ℕ} (hx : pivot < x) (hgap : x+2 < gap) :
    Proper (outgoing pivot gap x) := by
  unfold Proper outgoing
  simp only
  omega

theorem old_first_compatible {a : Arc} {pivot gap : ℕ} (ha : Proper a)
    (hv : Visible a pivot) (hm : a.mark ≠ pivot) (hg : 2 < gap) :
    Compatible (shiftArc pivot gap a) (firstArc pivot) := by
  rcases a with ⟨l,m,r⟩
  simp only [Proper,Visible] at ha hv
  unfold Compatible Ordered shiftArc firstArc shift at *
  dsimp at *
  split_ifs <;> omega

theorem old_outgoing_compatible {a : Arc} {pivot gap x : ℕ} (ha : Proper a)
    (hv₁ : Visible a pivot) (hv₂ : Visible a x)
    (hm₁ : a.mark ≠ pivot) (hm₂ : a.mark ≠ x)
    (hx : pivot < x) (hg : x+2 < gap) :
    Compatible (shiftArc pivot gap a) (outgoing pivot gap x) := by
  rcases a with ⟨l,m,r⟩
  simp only [Proper,Visible] at ha hv₁ hv₂
  unfold Compatible Ordered shiftArc outgoing shift at *
  dsimp at *
  split_ifs <;> omega

theorem first_outgoing_compatible {pivot gap x : ℕ}
    (hg : x+2 < gap) : Compatible (firstArc pivot) (outgoing pivot gap x) := by
  unfold Compatible Ordered firstArc outgoing
  dsimp
  omega

theorem outgoing_compatible {pivot gap x y : ℕ}
    (hg₁ : x+2 < gap) (hg₂ : y+2 < gap) (hne : x ≠ y) :
    Compatible (outgoing pivot gap x) (outgoing pivot gap y) := by
  unfold Compatible Ordered outgoing
  dsimp
  omega

theorem new_visible_old {a : Arc} {pivot gap : ℕ} (hv : Visible a pivot)
    (hne : a.mark ≠ pivot) (hg : 2 < gap) :
    Visible (shiftArc pivot gap a) (pivot+2) := by
  unfold Visible shiftArc shift at *
  dsimp at *
  split_ifs <;> omega

theorem new_visible_first (pivot : ℕ) : Visible (firstArc pivot) (pivot+2) := by
  simp [Visible,firstArc]

theorem new_visible_outgoing {pivot gap x : ℕ} (hg : x+2 < gap) :
    Visible (outgoing pivot gap x) (pivot+2) := by
  unfold Visible outgoing
  dsimp
  omega

theorem survivor_visible_first {pivot gap w : ℕ} :
    Visible (firstArc pivot) (shift pivot gap w) := by
  unfold Visible firstArc shift
  dsimp
  split_ifs <;> omega

theorem survivor_visible_outgoing {pivot gap x w : ℕ}
    (hg : x+2 < gap) (hs : w ≤ pivot ∨ x ≤ w) :
    Visible (outgoing pivot gap x) (shift pivot gap w) := by
  unfold Visible outgoing shift
  dsimp
  split_ifs <;> omega

#print axioms old_first_compatible
#print axioms old_outgoing_compatible
#print axioms outgoing_compatible
#print axioms survivor_visible_outgoing

end MonotoneBook
