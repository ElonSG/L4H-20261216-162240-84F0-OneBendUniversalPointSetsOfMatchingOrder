import BendLines

namespace OneBendLines

noncomputable def height (a d b z x : ℝ) : ℝ :=
  if x ≤ z then upper a d x else lower d b x

theorem upper_ge_parabola (a d x : ℝ) (ha : a ≤ x) (hd : x ≤ d) :
    x^2 ≤ upper a d x := by
  have h := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd)
  unfold upper
  nlinarith only [h]

theorem upper_le_parabola_after (a d x : ℝ) (ha : a ≤ x) (hd : d ≤ x) :
    upper a d x ≤ x^2 := by
  have h := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd)
  unfold upper
  nlinarith only [h]

theorem lower_le_parabola (d b x : ℝ) (hd : d < 0) (hb : b < 0) (hx : x ≤ b) :
    lower d b x ≤ x^2 := by
  have h := mul_nonneg_of_nonpos_of_nonpos (show x-b ≤ 0 by linarith)
    (show x+b+4*d ≤ 0 by linarith only [hx,hb,hd])
  unfold lower
  nlinarith only [h]

/-- Two edges with ordered separated marks and no alternating endpoints on
either page have strictly separated heights, except at shared endpoints.
The page order assumptions already include the exclusion of vertices
between a mark and half that mark. -/
theorem separated_heights
    (a d b z A w B Z x : ℝ)
    (had : a < d) (hzh : z < d/2) (hb : b < 0)
    (hAw : A < w) (hwZ : w < Z) (hZh : Z < w/2)
    (hsep : d/2 < w)
    (upperOrder : A ≤ a ∨ d/2 < A)
    (lowerOrder : B ≤ b ∨ b < w)
    (bend₂ : upper A w Z = lower w B Z)
    (ha : a ≤ x) (hbx : x ≤ b) (hA : A ≤ x) (hBx : x ≤ B)
    (notShared : ¬ ((x = a ∨ x = b) ∧ (x = A ∨ x = B))) :
    height a d b z x < height A w B Z x := by
  have hwneg : w < 0 := by linarith only [hwZ,hZh]
  have hdneg : d < 0 := by linarith only [hsep,hwneg]
  have hzw : z < w := hzh.trans hsep
  by_cases hxz : x ≤ z
  · have hxZ : x ≤ Z := hxz.trans (hzw.trans hwZ).le
    unfold height
    rw [ite_eq_left hxz, ite_eq_left hxZ]
    have hAa : A ≤ a := by
      rcases upperOrder with h | h
      · exact h
      · linarith
    by_cases hxd : x ≤ d
    · by_cases hax : a < x
      · exact nested_upper a d A w x hAa (by linarith) hax hxd
      · have hxa : x=a := by linarith
        have hAx : A < x := by
          by_contra! h
          have he : x=A := by linarith
          exact notShared ⟨Or.inl hxa,Or.inl he⟩
        have hh := upper_above_parabola A w x hAx (by linarith)
        have he : upper a d x = x^2 := by rw [hxa]; unfold upper; ring
        linarith only [hh,he]
    · have hlo := upper_le_parabola_after a d x ha (le_of_not_ge hxd)
      have hhi := upper_above_parabola A w x (by linarith) (by linarith)
      exact hlo.trans_lt hhi
  · have hxz' : z < x := lt_of_not_ge hxz
    have hfloor : height A w B Z x ≥ lower w B x := by
      unfold height
      by_cases hxZ : x ≤ Z
      · rw [ite_eq_left hxZ]
        exact (affine_order_at_bend A w B Z x (by linarith) bend₂).1 hxZ
      · rw [ite_eq_right hxZ]
    have hfirst : height a d b z x = lower d b x := by unfold height; rw [ite_eq_right hxz]
    rw [hfirst]
    by_cases hxw : x < w
    · have hxZ : x ≤ Z := (hxw.trans hwZ).le
      unfold height
      rw [ite_eq_left hxZ]
      have hupper := upper_ge_parabola A w x hA hxw.le
      by_cases hxb : x < b
      · exact (lower_below_parabola d b x hdneg hxb hb).trans_le hupper
      · have hxe : x=b := by linarith
        have hAx : A < x := by
          by_contra! h
          have he : x=A := by linarith
          exact notShared ⟨Or.inr hxe,Or.inl he⟩
        have hlow := lower_le_parabola d b x hdneg hb hbx
        exact hlow.trans_lt (upper_above_parabola A w x hAx hxw)
    · have hBB : B ≤ b := by
        rcases lowerOrder with h | h
        · exact h
        · linarith
      by_cases hxB : x < B
      · exact (nested_lower d b w B x (by linarith) hdneg hBB hb hxB).trans_le hfloor
      · have hxe : x=B := by linarith
        have hxb : x < b := by
          by_contra! h
          have he : x=b := by linarith
          exact notShared ⟨Or.inr he,Or.inr hxe⟩
        have hlow := lower_below_parabola d b x hdneg hxb hb
        have he : lower w B x = x^2 := by rw [hxe]; unfold lower; ring
        linarith only [hfloor,hlow,he]

#print axioms separated_heights

end OneBendLines
