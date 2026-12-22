import Target
import Mathlib.Tactic

namespace OneBendLines

def upper (a d x : ℝ) : ℝ := (a+d)*x-a*d
def lower (d b x : ℝ) : ℝ := b^2-4*d*(x-b)

/-- Formula for the intersection of the two affine parts of an edge. -/
theorem bend_between (a d b : ℝ)
    (had : a ≤ 16*d) (hdb : d/2 < b) (hb : b < 0) :
    ∃ z : ℝ, d < z ∧ z < d/2 ∧ upper a d z = lower d b z := by
  have hd : d < 0 := by linarith
  have ha : a < 0 := by linarith
  have hdb' : d < b := by linarith
  have hslope : a+5*d < 0 := by linarith
  have hleft : lower d b d < upper a d d := by
    have hp := mul_pos_of_neg_of_neg (show d-b < 0 by linarith)
      (show 5*d+b < 0 by linarith)
    unfold lower upper
    nlinarith only [hp]
  have hright : upper a d (d/2) < lower d b (d/2) := by
    have hap := mul_le_mul_of_nonpos_right had hd.le
    have hbd := mul_pos_of_neg_of_neg hd hb
    unfold lower upper
    nlinarith [sq_nonneg b]
  let z := (a*d+b^2+4*d*b)/(a+5*d)
  have hEq : (a+5*d)*z = a*d+b^2+4*d*b := by
    dsimp [z]
    rw [mul_comm, div_mul_cancel₀ _ hslope.ne]
  refine ⟨z,?_,?_,?_⟩
  · by_contra! hz
    have hm := mul_le_mul_of_nonpos_left hz hslope.le
    unfold lower upper at hleft
    nlinarith only [hm,hEq,hleft]
  · by_contra! hz
    have hm := mul_le_mul_of_nonpos_left hz hslope.le
    unfold lower upper at hright
    nlinarith only [hm,hEq,hright]
  · unfold lower upper
    nlinarith only [hEq]

theorem upper_above_parabola (a d x : ℝ) (hax : a < x) (hxd : x < d) :
    x^2 < upper a d x := by
  have hp := mul_pos (sub_pos.mpr hax) (sub_pos.mpr hxd)
  unfold upper
  nlinarith only [hp]

theorem lower_below_parabola (d b x : ℝ) (hd : d < 0)
    (hxb : x < b) (hb : b < 0) :
    lower d b x < x^2 := by
  have hp := mul_pos_of_neg_of_neg (show x-b < 0 by linarith)
    (show x+b+4*d < 0 by linarith only [hxb,hb,hd])
  unfold lower
  nlinarith only [hp]

/-- A line segment on the upper arc is lower than a nested upper arc
whenever the latter starts weakly earlier and ends strictly later. -/
theorem nested_upper (a d A D x : ℝ) (ha : A ≤ a) (hd : d < D)
    (hax : a < x) (hxd : x ≤ d) :
    upper a d x < upper A D x := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ d-x by linarith)
  have h₂ := mul_pos (show 0 < x-A by linarith) (sub_pos.mpr hd)
  unfold upper
  nlinarith only [h₁,h₂]

/-- Nested lower arcs are separated on their common interior, with the
rightmost endpoint and the earlier mark determining the lower arc. -/
theorem nested_lower (d b w B x : ℝ)
    (hd : d < w) (hdneg : d < 0) (hB : B ≤ b) (hBb : b < 0)
    (hx : x < B) :
    lower d b x < lower w B x := by
  have h₁ := mul_pos (sub_pos.mpr hd) (show 0 < B-x by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ -b-B-4*d by linarith only [hB,hBb,hdneg])
  unfold lower
  nlinarith only [h₁,h₂]

/-- At and after its bend, the upper affine line is below the lower
affine line. Before the bend it lies above the lower line. -/
theorem affine_order_at_bend (a d b z x : ℝ)
    (hneg : a+5*d < 0) (heq : upper a d z = lower d b z) :
    (x ≤ z → lower d b x ≤ upper a d x) ∧
    (z ≤ x → upper a d x ≤ lower d b x) := by
  unfold upper lower at *
  constructor
  · intro hx
    have hm := mul_le_mul_of_nonpos_left hx hneg.le
    nlinarith only [hm,heq]
  · intro hx
    have hm := mul_le_mul_of_nonpos_left hx hneg.le
    nlinarith only [hm,heq]

#print axioms bend_between
#print axioms upper_above_parabola
#print axioms lower_below_parabola
#print axioms nested_upper
#print axioms nested_lower
#print axioms affine_order_at_bend

end OneBendLines
