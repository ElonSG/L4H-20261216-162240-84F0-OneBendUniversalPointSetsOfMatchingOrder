import BendSeparation

namespace OneBendLines

open Set

noncomputable def xy (x y : ℝ) : Pt45 := WithLp.toLp 2 ![x,y]

@[simp] theorem xy_zero (x y : ℝ) : xy x y 0 = x := rfl
@[simp] theorem xy_one (x y : ℝ) : xy x y 1 = y := rfl

theorem point_eq_xy (p : Pt45) : p = xy (p 0) (p 1) := by
  ext i
  fin_cases i <;> rfl

theorem segment_on_affine {p q v : Pt45} (m k : ℝ)
    (hpq : p 0 ≤ q 0) (hp : p 1 = m*p 0+k) (hq : q 1 = m*q 0+k)
    (hv : v ∈ segment ℝ p q) :
    p 0 ≤ v 0 ∧ v 0 ≤ q 0 ∧ v 1 = m*v 0+k := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hv
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  refine ⟨?_,?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_left hpq hs
    nlinarith only [hm,congrArg (fun t : ℝ => t*(p 0)) hrs]
  · have hm := mul_le_mul_of_nonneg_left hpq hr
    nlinarith only [hm,congrArg (fun t : ℝ => t*(q 0)) hrs]
  · rw [hp,hq]
    linear_combination k*hrs

noncomputable def bendTrace (a d b z : ℝ) : Set Pt45 :=
  segment ℝ (xy a (a^2)) (xy z (upper a d z)) ∪
    segment ℝ (xy z (upper a d z)) (xy b (b^2))

private theorem upper_segment (a d z : ℝ) (haz : a ≤ z) {v : Pt45}
    (hv : v ∈ segment ℝ (xy a (a^2)) (xy z (upper a d z))) :
    a ≤ v 0 ∧ v 0 ≤ z ∧ v 1 = upper a d (v 0) := by
  have h := segment_on_affine (a+d) (-a*d) (by simpa using haz)
    (by simp; ring) (by simp [upper,sub_eq_add_neg]) hv
  refine ⟨by simpa using h.1,by simpa using h.2.1,?_⟩
  unfold upper
  linarith only [h.2.2]

private theorem lower_segment (a d b z : ℝ) (hzb : z ≤ b)
    (heq : upper a d z = lower d b z) {v : Pt45}
    (hv : v ∈ segment ℝ (xy z (upper a d z)) (xy b (b^2))) :
    z ≤ v 0 ∧ v 0 ≤ b ∧ v 1 = lower d b (v 0) := by
  have h := segment_on_affine (-4*d) (b^2+4*d*b) (by simpa using hzb)
    (by simp [heq,lower]; ring) (by simp) hv
  refine ⟨by simpa using h.1,by simpa using h.2.1,?_⟩
  unfold lower
  linarith only [h.2.2]

/-- Every point of a two-segment edge has the scalar height used by the
separation theorem. -/
theorem trace_graph (a d b z : ℝ) (haz : a ≤ z) (hzb : z ≤ b)
    (heq : upper a d z = lower d b z) {v : Pt45}
    (hv : v ∈ bendTrace a d b z) :
    a ≤ v 0 ∧ v 0 ≤ b ∧ v 1 = height a d b z (v 0) := by
  rcases hv with hv | hv
  · obtain ⟨h1,h2,h3⟩ := upper_segment a d z haz hv
    refine ⟨h1,h2.trans hzb,?_⟩
    rw [height, ite_eq_left h2]
    exact h3
  · obtain ⟨h1,h2,h3⟩ := lower_segment a d b z hzb heq hv
    refine ⟨haz.trans h1,h2,?_⟩
    by_cases h : v 0 ≤ z
    · have hx : v 0 = z := le_antisymm h h1
      rw [height,ite_eq_left h,hx,heq]
      simpa [hx] using h3
    · rwa [height,ite_eq_right h]

/-- The two segments meet only at the selected bend. -/
theorem trace_segments_inter (a d b z : ℝ) (haz : a ≤ z) (hzb : z ≤ b)
    (heq : upper a d z = lower d b z) :
    segment ℝ (xy a (a^2)) (xy z (upper a d z)) ∩
      segment ℝ (xy z (upper a d z)) (xy b (b^2)) =
    {xy z (upper a d z)} := by
  ext v
  constructor
  · rintro ⟨hv₁,hv₂⟩
    obtain ⟨_,hi,hy⟩ := upper_segment a d z haz hv₁
    obtain ⟨hj,_,_⟩ := lower_segment a d b z hzb heq hv₂
    have hx : v 0 = z := le_antisymm hi hj
    rw [mem_singleton_iff,point_eq_xy v,hx,hy,hx]
  · intro h
    rw [mem_singleton_iff] at h
    subst v
    exact ⟨right_mem_segment ℝ _ _,left_mem_segment ℝ _ _⟩

/-- A vertex on the parabola cannot lie inside an edge when its abscissa
avoids the mark-to-bend transition interval. -/
theorem no_interior_parabola_vertex (a d b z x : ℝ)
    (ha : a < x) (hb : x < b) (hd : d < z) (hz : z < d/2) (hbneg : b < 0)
    (hposition : x < d ∨ d/2 < x) (hEq : upper a d z = lower d b z)
    (haz : a ≤ z) (hzb : z ≤ b) :
    xy x (x^2) ∉ bendTrace a d b z := by
  intro h
  have hgraph := (trace_graph a d b z haz hzb hEq h).2.2
  simp only [xy_zero,xy_one] at hgraph
  rcases hposition with hx | hx
  · have hlo := upper_above_parabola a d x ha hx
    rw [height,ite_eq_left (hx.trans hd).le] at hgraph
    linarith
  · have hdneg : d < 0 := by linarith
    have hhi := lower_below_parabola d b x hdneg hb hbneg
    rw [height,ite_eq_right (show ¬ x ≤ z by linarith)] at hgraph
    linarith

theorem height_left_endpoint (a d b z : ℝ) (haz : a ≤ z) :
    height a d b z a = a^2 := by
  rw [height,ite_eq_left haz]
  unfold upper
  ring

theorem height_right_endpoint (a d b z : ℝ) (hzb : z < b) :
    height a d b z b = b^2 := by
  rw [height,ite_eq_right (not_le.mpr hzb)]
  unfold lower
  ring

/-- The scalar separation argument implies the actual Euclidean segment
traces intersect only in shared endpoint sites. -/
theorem trace_intersection_subset
    (a d b z A w B Z : ℝ)
    (had : a < d) (hzh : z < d/2) (hb : b < 0)
    (hAw : A < w) (hwZ : w < Z) (hZh : Z < w/2)
    (haz : a ≤ z) (hzb : z < b) (hAZ : A ≤ Z) (hZB : Z < B)
    (hsep : d/2 < w)
    (upperOrder : A ≤ a ∨ d/2 < A)
    (lowerOrder : B ≤ b ∨ b < w)
    (bend₁ : upper a d z = lower d b z)
    (bend₂ : upper A w Z = lower w B Z) :
    bendTrace a d b z ∩ bendTrace A w B Z ⊆
      ({xy a (a^2),xy b (b^2)} : Set Pt45) ∩ {xy A (A^2),xy B (B^2)} := by
  intro v hv
  obtain ⟨hva,hvb,hy1⟩ := trace_graph a d b z haz hzb.le bend₁ hv.1
  obtain ⟨hvA,hvB,hy2⟩ := trace_graph A w B Z hAZ hZB.le bend₂ hv.2
  have shared : (v 0 = a ∨ v 0 = b) ∧ (v 0 = A ∨ v 0 = B) := by
    by_contra h
    have ht := separated_heights a d b z A w B Z (v 0) had hzh hb hAw hwZ hZh
      hsep upperOrder lowerOrder bend₂ hva hvb hvA hvB h
    linarith only [ht,hy1,hy2]
  have hvpar : v = xy (v 0) ((v 0)^2) := by
    have hval : v 1 = (v 0)^2 := by
      rcases shared.1 with h | h
      · rw [h] at hy1 ⊢
        exact hy1.trans (height_left_endpoint a d b z haz)
      · rw [h] at hy1 ⊢
        exact hy1.trans (height_right_endpoint a d b z hzb)
    exact (point_eq_xy v).trans (by rw [hval])
  refine ⟨?_,?_⟩
  · rcases shared.1 with h | h
    · rw [hvpar,h]
      simp
    · rw [hvpar,h]
      simp
  · rcases shared.2 with h | h
    · rw [hvpar,h]
      simp
    · rw [hvpar,h]
      simp

#print axioms trace_graph
#print axioms trace_segments_inter
#print axioms no_interior_parabola_vertex
#print axioms trace_intersection_subset

end OneBendLines
