module

public import DiskCovering.N18.Lower.Classification.GuardCapacity
public import DiskCovering.Geometry.Rod.AngularWitness
public import DiskCovering.Geometry.UnitDiskVoronoi.Boundary

@[expose] public section

/-!
The length of a finite covering of the direction circle.

This is a covering theorem, rather than a packing theorem for disjoint
shadows. In particular, many edges may lie in the same cap, and caps may
overlap. One cap is paid once. The proof cuts each cap into two ordinary
closed intervals and proves the necessary interval-covering inequality by
finite induction. No measure, numerical angular ordering, or winding
assertion is hidden in the statement.
-/

namespace DiskCovering.N18.Lower.Classification.GuardCapacityCircle
open Geometry.Basic (blend blend_linear dot dot_comm dot_le_length_mul length length_nonneg length_sq sqNorm sqNorm_scale vadd vsmul)

open scoped BigOperators
open Geometry.UnitDiskVoronoi Geometry.Rod.AngularWitness

noncomputable section

/-- A finite closed-interval covering of the open interval `(L,H)` has total
length at least `H-L`. Degenerate intervals and arbitrary overlaps are
allowed. Endpoints of the covered interval are immaterial. -/
theorem interval_cover_length {ι : Type*} (s : Finset ι) :
    ∀ (lo hi : ι → ℝ) {L H : ℝ}, L ≤ H →
      (∀ i ∈ s, L ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ H) →
      (∀ x, L < x → x < H → ∃ i ∈ s, lo i ≤ x ∧ x ≤ hi i) →
      H-L ≤ ∑ i ∈ s, (hi i-lo i) := by
  classical
  refine Finset.strongInductionOn s (p := fun t =>
    ∀ (lo hi : ι → ℝ) {L H : ℝ}, L ≤ H →
      (∀ i ∈ t, L ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ H) →
      (∀ x, L < x → x < H → ∃ i ∈ t, lo i ≤ x ∧ x ≤ hi i) →
      H-L ≤ ∑ i ∈ t, (hi i-lo i)) ?_
  intro s ih lo hi L H hLH hbox hcover
  by_cases hEq : L=H
  · subst H
    have hn : 0 ≤ ∑ i ∈ s, (hi i-lo i) :=
      Finset.sum_nonneg (fun i hi => sub_nonneg.mpr (hbox i hi).2.1)
    simpa using hn
  have hlt : L<H := lt_of_le_of_ne hLH hEq
  have hs : s.Nonempty := by
    obtain ⟨i, hi, _⟩ := hcover ((L+H)/2) (by linarith) (by linarith)
    exact ⟨i,hi⟩
  obtain ⟨i, hiMem, hmin⟩ :=
    Set.exists_min_image (s : Set ι) lo s.finite_toSet hs
  have hiBox := hbox i hiMem
  have hiLeft : lo i=L := by
    apply le_antisymm _ hiBox.1
    by_contra hn
    have hLi : L<lo i := lt_of_not_ge hn
    have hmidH : (L+lo i)/2<H := by linarith [hiBox.2.1,hiBox.2.2]
    obtain ⟨j,hj,hjl,_⟩ := hcover ((L+lo i)/2) (by linarith) hmidH
    have hleast := hmin j hj
    linarith
  let lo' : ι → ℝ := fun j => max (hi i) (lo j)
  let hi' : ι → ℝ := fun j => max (hi i) (hi j)
  have hbox' (j : ι) (hj : j∈s.erase i) :
      hi i≤lo' j ∧ lo' j≤hi' j ∧ hi' j≤H := by
    have hb := hbox j (Finset.mem_of_mem_erase hj)
    exact ⟨le_max_left _ _,max_le_max_left _ hb.2.1,
      max_le hiBox.2.2 hb.2.2⟩
  have hcover' (x : ℝ) (hx : hi i<x) (hxH : x<H) :
      ∃ j∈s.erase i, lo' j≤x ∧ x≤hi' j := by
    obtain ⟨j,hj,hjl,hjh⟩ := hcover x (by linarith [hiBox.1,hiBox.2.1]) hxH
    have hji : j≠i := by
      intro he
      subst j
      linarith
    exact ⟨j,Finset.mem_erase.mpr ⟨hji,hj⟩,
      max_le hx.le hjl,hjh.trans (le_max_right _ _)⟩
  have hremaining := ih (s.erase i) (Finset.erase_ssubset hiMem)
    lo' hi' hiBox.2.2 hbox' hcover'
  have hshrink (j : ι) (hj : j∈s.erase i) : hi' j-lo' j≤hi j-lo j := by
    have hjBox := hbox j (Finset.mem_of_mem_erase hj)
    dsimp [lo',hi']
    rcases le_total (hi i) (lo j) with h | h
    · rw [max_eq_right h,max_eq_right (h.trans hjBox.2.1)]
    · rw [max_eq_left h]
      rcases le_total (hi i) (hi j) with hh | hh
      · rw [max_eq_right hh]
        linarith
      · rw [max_eq_left hh]
        linarith [hjBox.2.1]
  have hsum := Finset.sum_le_sum hshrink
  have hsplit := Finset.sum_erase_add s (fun j => hi j-lo j) hiMem
  rw [hiLeft] at hsplit
  linarith

/-- The two closed pieces of a short circular cap after cutting at turn 0.
The second piece is allowed to have length zero. -/
def capLo (phi width : ℝ) (j : Fin 2) : ℝ :=
  if phi<width then (if j=0 then 0 else 1+phi-width)
  else if 1<phi+width then (if j=0 then phi-width else 0)
  else (if j=0 then phi-width else 0)

def capHi (phi width : ℝ) (j : Fin 2) : ℝ :=
  if phi<width then (if j=0 then phi+width else 1)
  else if 1<phi+width then (if j=0 then 1 else phi+width-1)
  else (if j=0 then phi+width else 0)

theorem cap_box {phi width : ℝ} (hp : phi∈Set.Icc (0 : ℝ) 1)
    (hw : width∈Set.Icc (0 : ℝ) (1/2)) (j : Fin 2) :
    0≤capLo phi width j ∧ capLo phi width j≤capHi phi width j ∧
      capHi phi width j≤1 := by
  fin_cases j <;> norm_num [capLo,capHi] <;> split_ifs <;>
    rcases hp with ⟨hp0,hp1⟩ <;> rcases hw with ⟨hw0,hw1⟩ <;>
    constructor <;> (try constructor) <;> linarith

theorem cap_total_length {phi width : ℝ} :
    (∑ j : Fin 2, (capHi phi width j-capLo phi width j))=2*width := by
  rw [Fin.sum_univ_two]
  norm_num [capHi,capLo]
  split_ifs <;> ring

/-- On a full turn, a cosine cap is either close to its center or close
across the chosen cut. This is the only periodic trigonometric step. -/
theorem cosine_cap_distance {t phi width : ℝ}
    (ht : t∈Set.Icc (0 : ℝ) 1) (hp : phi∈Set.Icc (0 : ℝ) 1)
    (hw : width∈Set.Icc (0 : ℝ) (1/2))
    (hc : Real.cos (2*Real.pi*width)≤Real.cos (2*Real.pi*(t-phi))) :
    |t-phi|≤width ∨ 1-width≤|t-phi| := by
  have hw0 : 0≤width := hw.1
  have ha0 : 0≤|t-phi| := abs_nonneg _
  have ha1 : |t-phi|≤1 := abs_le.mpr ⟨by linarith [ht.1,hp.2],by linarith [ht.2,hp.1]⟩
  have hcosabs : Real.cos (2*Real.pi*|t-phi|)=Real.cos (2*Real.pi*(t-phi)) := by
    rcases le_total 0 (t-phi) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg,Real.cos_neg]
  have hsmall (v : ℝ) (hv0 : 0≤v) (hv1 : v≤1/2)
      (hcv : Real.cos (2*Real.pi*width)≤Real.cos (2*Real.pi*v)) : v≤width := by
    by_contra hn
    have hvw : width<v := lt_of_not_ge hn
    have hangle : 2*Real.pi*width<2*Real.pi*v :=
      mul_lt_mul_of_pos_left hvw (by positivity)
    have hbad := Real.cos_lt_cos_of_nonneg_of_le_pi
      (show 0≤2*Real.pi*width by positivity)
      (show 2*Real.pi*v≤Real.pi by nlinarith [Real.pi_pos]) hangle
    exact (not_lt_of_ge hcv) hbad
  by_cases hhalf : |t-phi|≤1/2
  · exact Or.inl (hsmall _ ha0 hhalf (by rwa [hcosabs]))
  · apply Or.inr
    have hreflect : Real.cos (2*Real.pi*(1-|t-phi|))=
        Real.cos (2*Real.pi*|t-phi|) := by
      rw [show 2*Real.pi*(1-|t-phi|)=2*Real.pi-2*Real.pi*|t-phi| by ring,
        Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
      ring
    have h := hsmall (1-|t-phi|) (by linarith) (by linarith)
      (by rwa [hreflect,hcosabs])
    linarith

theorem cap_contains_turn {t phi width : ℝ}
    (ht : t∈Set.Ioo (0 : ℝ) 1) (hp : phi∈Set.Icc (0 : ℝ) 1)
    (hw : width∈Set.Icc (0 : ℝ) (1/2))
    (hc : Real.cos (2*Real.pi*width)≤Real.cos (2*Real.pi*(t-phi))) :
    ∃ j : Fin 2, capLo phi width j≤t ∧ t≤capHi phi width j := by
  have hd := cosine_cap_distance ⟨ht.1.le,ht.2.le⟩ hp hw hc
  by_cases hleft : phi<width
  · rcases hd with hn | hf
    · refine ⟨0,?_⟩
      have hn' := abs_le.mp hn
      simp only [capLo,capHi,ite_eq_left hleft,ite_true]
      constructor <;> linarith [ht.1]
    · rcases le_total 0 (t-phi) with hsign | hsign
      · rw [abs_of_nonneg hsign] at hf
        refine ⟨1,?_⟩
        simp only [capLo,capHi,ite_eq_left hleft]
        norm_num
        constructor <;> linarith [ht.2]
      · rw [abs_of_nonpos hsign] at hf
        exfalso
        linarith [ht.1,hw.2]
  · by_cases hright : 1<phi+width
    · rcases hd with hn | hf
      · refine ⟨0,?_⟩
        have hn' := abs_le.mp hn
        simp only [capLo,capHi,ite_eq_right hleft,ite_eq_left hright,ite_true]
        constructor <;> linarith [ht.2]
      · rcases le_total 0 (t-phi) with hsign | hsign
        · rw [abs_of_nonneg hsign] at hf
          exfalso
          linarith [ht.2,hw.2]
        · rw [abs_of_nonpos hsign] at hf
          refine ⟨1,?_⟩
          simp only [capLo,capHi,ite_eq_right hleft,ite_eq_left hright]
          norm_num
          constructor <;> linarith [ht.1]
    · refine ⟨0,?_⟩
      simp only [capLo,capHi,ite_eq_right hleft,ite_eq_right hright,ite_true]
      rcases hd with hn | hf
      · have hn' := abs_le.mp hn
        constructor <;> linarith
      · rcases le_total 0 (t-phi) with hsign | hsign
        · rw [abs_of_nonneg hsign] at hf
          exfalso
          linarith [ht.2]
        · rw [abs_of_nonpos hsign] at hf
          exfalso
          linarith [ht.1]

/-- Actual unit-vector caps covering every direction have total normalized
width at least one. No disjointness hypothesis is required. -/
theorem unit_caps_cover {ι : Type*} [Fintype ι]
    (axis : ι → Point) (width : ι → ℝ)
    (haxis : ∀ i, sqNorm (axis i)=1)
    (hwidth : ∀ i, width i∈Set.Icc (0 : ℝ) (1/2))
    (hcover : ∀ q, sqNorm q=1 → ∃ i,
      Real.cos (2*Real.pi*width i)≤dot (axis i) q) :
    1≤∑ i, 2*width i := by
  classical
  choose phase hphase hrep using
    (fun i => exists_boundary_turn_param (haxis i))
  let lo : ι×Fin 2 → ℝ := fun p => capLo (phase p.1) (width p.1) p.2
  let hi : ι×Fin 2 → ℝ := fun p => capHi (phase p.1) (width p.1) p.2
  have hbox (p : ι×Fin 2) (_ : p∈Finset.univ) :
      0≤lo p ∧ lo p≤hi p ∧ hi p≤1 := cap_box (hphase p.1) (hwidth p.1) p.2
  have hcovered (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
      ∃ p∈(Finset.univ : Finset (ι×Fin 2)), lo p≤t ∧ t≤hi p := by
    obtain ⟨i,hiCap⟩ := hcover (boundaryPoint t) (boundaryPoint_sqNorm t)
    rw [← hrep i,dot_comm,boundaryPoint_dot] at hiCap
    obtain ⟨j,hj⟩ := cap_contains_turn ⟨ht0,ht1⟩ (hphase i) (hwidth i) hiCap
    exact ⟨(i,j),Finset.mem_univ _,hj⟩
  have hlength := interval_cover_length Finset.univ lo hi (by norm_num) hbox hcovered
  have hsum : (∑ p : ι×Fin 2, (hi p-lo p))=∑ i, 2*width i := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    exact cap_total_length
  simpa only [sub_zero,hsum] using hlength

/-- A point on a positive unit ray and in an actual disk produces the
expected unit-axis cosine cap. The point need not be a disk center. -/
theorem ray_point_in_cap {w q : Point} {r s : ℝ}
    (hq : sqNorm q=1) (hs : 0<s) (hr : 0≤r) (hwr : r<length w)
    (hrod : sqDist (vsmul s q) w≤r^2) :
    Real.cos (Real.arcsin (r/length w))≤dot (unitize w) q := by
  have hw : 0<length w := lt_of_le_of_lt hr hwr
  have hp : length (vsmul s q)=s := by
    have hsq := length_sq (vsmul s q)
    rw [sqNorm_scale,hq,mul_one] at hsq
    nlinarith [length_nonneg (vsmul s q)]
  have hproj := rod_projection hr hwr hrod
  rw [hp] at hproj
  have hdot : dot (vsmul s q) w=s*dot w q := by
    dsimp [dot,vsmul]
    ring
  rw [hdot] at hproj
  have hquot : length w*Real.cos (Real.arcsin (r/length w))≤dot w q := by
    apply (mul_le_mul_iff_of_pos_left hs).mp
    nlinarith [hproj]
  have hunit : dot (unitize w) q=dot w q/length w := by
    dsimp [unitize,dot,vsmul]
    simp only [div_eq_mul_inv]
    ring
  rw [hunit]
  apply (le_div_iff₀ hw).2
  nlinarith

/-- The full-circle cap budget in its physical disk form. The premise says
that every positive direction has an actual point in one selected disk. -/
theorem physical_caps_cover {ι : Type*} [Fintype ι]
    (center : ι → Point) (rod : ι → ℝ)
    (hrod0 : ∀ i, 0≤rod i) (hfar : ∀ i, rod i<length (center i))
    (hcover : ∀ q, sqNorm q=1 → ∃ i s, 0<s ∧
      sqDist (vsmul s q) (center i)≤(rod i)^2) :
    1≤∑ i, Real.arcsin (rod i/length (center i))/Real.pi := by
  let axis : ι → Point := fun i => unitize (center i)
  let width : ι → ℝ := fun i => Real.arcsin (rod i/length (center i))/(2*Real.pi)
  have hcenter (i : ι) : 0<length (center i) := (hrod0 i).trans_lt (hfar i)
  have hwidth (i : ι) : width i∈Set.Icc (0 : ℝ) (1/2) := by
    have ha0 : 0≤Real.arcsin (rod i/length (center i)) := by
      have hh := Real.arcsin_le_arcsin (div_nonneg (hrod0 i) (hcenter i).le)
      simpa only [Real.arcsin_zero] using hh
    have ha1 := Real.arcsin_le_pi_div_two (rod i/length (center i))
    constructor
    · exact div_nonneg ha0 (by positivity)
    · apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).2
      nlinarith [Real.pi_pos]
  have hcancel (i : ι) : 2*Real.pi*width i=Real.arcsin (rod i/length (center i)) := by
    dsimp [width]
    field_simp [ne_of_gt Real.pi_pos]
  have hcover' : ∀ q, sqNorm q=1 → ∃ i,
      Real.cos (2*Real.pi*width i)≤dot (axis i) q := by
    intro q hq
    obtain ⟨i,s,hs,hd⟩ := hcover q hq
    refine ⟨i,?_⟩
    rw [hcancel]
    exact ray_point_in_cap hq hs (hrod0 i) (hfar i) hd
  have hc := unit_caps_cover axis width
    (fun i => unitize_sqNorm (hcenter i)) hwidth hcover'
  have heq : (∑ i, 2*width i)=∑ i, Real.arcsin (rod i/length (center i))/Real.pi := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [width]
    field_simp [ne_of_gt Real.pi_pos]
  rwa [heq] at hc

/-- The actual angular bisector of two nonopposite, nonzero coordinate
vectors. It is defined without choosing an angular lift. -/
def bisectorAxis (x y : Point) : Point :=
  unitize (vadd (unitize x) (unitize y))

theorem bisector_properties {x y : Point}
    (hx : 0<length x) (hy : 0<length y)
    (hshort : Geometry.Basic.VectorAngle.angle x y<Real.pi) :
    sqNorm (bisectorAxis x y)=1 ∧
    dot (bisectorAxis x y) x=length x*Real.cos (Geometry.Basic.VectorAngle.angle x y/2) ∧
    dot (bisectorAxis x y) y=length y*Real.cos (Geometry.Basic.VectorAngle.angle x y/2) := by
  let theta := Geometry.Basic.VectorAngle.angle x y
  let c := Real.cos (theta/2)
  let w := vadd (unitize x) (unitize y)
  have ht0 : 0≤theta := (Geometry.Basic.VectorAngle.angle_mem_Icc x y).1
  have hc : 0<c := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [theta]; linarith [Real.pi_pos,(Geometry.Basic.VectorAngle.angle_mem_Icc x y).1],
      by dsimp [theta]; linarith⟩
  have hxy : dot (unitize x) (unitize y)=Real.cos theta := by
    rw [unitize_dot,Geometry.Basic.VectorAngle.gram]
    dsimp [theta]
    field_simp [ne_of_gt hx,ne_of_gt hy]
  have hdouble : Real.cos theta=2*c^2-1 := by
    have hid := Real.sin_sq_add_cos_sq (theta/2)
    rw [show theta=theta/2+theta/2 by ring,Real.cos_add]
    dsimp [c]
    nlinarith
  have hnorm : sqNorm w=4*c^2 := by
    have hid : sqNorm w=sqNorm (unitize x)+sqNorm (unitize y)+
        2*dot (unitize x) (unitize y) := by
      dsimp [w,sqNorm,vadd,dot]
      ring
    rw [unitize_sqNorm hx,unitize_sqNorm hy,hxy,hdouble] at hid
    nlinarith
  have hwlen : length w=2*c := by
    have hs := length_sq w
    rw [hnorm] at hs
    nlinarith [length_nonneg w]
  have hw : 0<length w := by rw [hwlen]; positivity
  have hwx : dot w (unitize x)=2*c^2 := by
    have hid : dot w (unitize x)=sqNorm (unitize x)+
        dot (unitize x) (unitize y) := by
      dsimp [w,dot,vadd,sqNorm]
      ring
    rw [unitize_sqNorm hx,hxy,hdouble] at hid
    linarith
  have hwy : dot w (unitize y)=2*c^2 := by
    have hid : dot w (unitize y)=sqNorm (unitize y)+
        dot (unitize x) (unitize y) := by
      dsimp [w,dot,vadd,sqNorm]
      ring
    rw [unitize_sqNorm hy,hxy,hdouble] at hid
    linarith
  have hdotunit (z : Point) : dot (unitize w) z=dot w z/length w := by
    dsimp [unitize,dot,vsmul]
    simp only [div_eq_mul_inv]
    ring
  have hxu : dot (unitize w) (unitize x)=c := by
    rw [hdotunit,hwx,hwlen]
    field_simp [ne_of_gt hc]
  have hyu : dot (unitize w) (unitize y)=c := by
    rw [hdotunit,hwy,hwlen]
    field_simp [ne_of_gt hc]
  have hback (z : Point) (hz : 0<length z) : vsmul (length z) (unitize z)=z := by
    apply Prod.ext <;> dsimp [unitize,vsmul] <;>
      field_simp [ne_of_gt hz]
  have hscale (z q : Point) (s : ℝ) : dot z (vsmul s q)=s*dot z q := by
    dsimp [dot,vsmul]
    ring
  refine ⟨unitize_sqNorm hw,?_,?_⟩
  · change dot (unitize w) x=length x*c
    calc
      _ = dot (unitize w) (vsmul (length x) (unitize x)) := by rw [hback x hx]
      _ = _ := by rw [hscale,hxu]
  · change dot (unitize w) y=length y*c
    calc
      _ = dot (unitize w) (vsmul (length y) (unitize y)) := by rw [hback y hy]
      _ = _ := by rw [hscale,hyu]

theorem ray_segment_in_bisector_cap {x y q : Point} {t s : ℝ}
    (hx : 0<length x) (hy : 0<length y)
    (hshort : Geometry.Basic.VectorAngle.angle x y<Real.pi)
    (hq : sqNorm q=1) (ht0 : 0≤t) (ht1 : t≤1) (hs : 0<s)
    (he : blend t x y=vsmul s q) :
    Real.cos (Geometry.Basic.VectorAngle.angle x y/2)≤dot (bisectorAxis x y) q := by
  obtain ⟨haxis,hxcap,hycap⟩ := bisector_properties hx hy hshort
  have hqLen : length q=1 := by rw [length,hq]; norm_num
  have hqx := dot_le_length_mul q x
  have hqy := dot_le_length_mul q y
  rw [hqLen,one_mul] at hqx hqy
  have hqx' := mul_le_mul_of_nonneg_left hqx ht0
  have hqy' := mul_le_mul_of_nonneg_left hqy (sub_nonneg.mpr ht1)
  have hlinear := blend_linear t x y q
  have hdotray : dot q (vsmul s q)=s := by
    calc
      _ = s*sqNorm q := by dsimp [dot,vsmul,sqNorm]; ring
      _ = s := by rw [hq,mul_one]
  rw [he,hdotray] at hlinear
  have hmass : s≤t*length x+(1-t)*length y := by linarith
  have hcos : 0≤Real.cos (Geometry.Basic.VectorAngle.angle x y/2) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos,(Geometry.Basic.VectorAngle.angle_mem_Icc x y).1],
        by linarith⟩
  have hpay := mul_le_mul_of_nonneg_right hmass hcos
  have haxisLinear := blend_linear t x y (bisectorAxis x y)
  have haxisRay : dot (bisectorAxis x y) (vsmul s q)=s*dot (bisectorAxis x y) q := by
    dsimp [dot,vsmul]
    ring
  rw [he,haxisRay,hxcap,hycap] at haxisLinear
  apply (mul_le_mul_iff_of_pos_left hs).mp
  nlinarith

/-- A real straight-edge family meeting every positive ray has total
unoriented edge angle at least one turn. This theorem does not require an
already constructed `SupportedCircle`, so it can supply that structure's
angle-cover field without a circular construction. -/
theorem ray_cover_shadow_sum {ι : Type*} [Fintype ι]
    (first second : ι → Point)
    (hfirst : ∀ i, 0<length (first i)) (hsecond : ∀ i, 0<length (second i))
    (hshort : ∀ i, Geometry.Basic.VectorAngle.angle (first i) (second i)<Real.pi)
    (hRay : ∀ q, sqNorm q=1 → ∃ i t s,
      0≤t ∧ t≤1 ∧ 0<s ∧ blend t (first i) (second i)=vsmul s q) :
    1≤∑ i, Geometry.Basic.VectorAngle.angle (first i) (second i)/(2*Real.pi) := by
  let axis : ι → Point := fun i => bisectorAxis (first i) (second i)
  let width : ι → ℝ := fun i => Geometry.Basic.VectorAngle.angle (first i) (second i)/(4*Real.pi)
  have haxis (i : ι) : sqNorm (axis i)=1 :=
    (bisector_properties (hfirst i) (hsecond i) (hshort i)).1
  have hwidth (i : ι) : width i∈Set.Icc (0 : ℝ) (1/2) := by
    constructor
    · exact div_nonneg (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 (by positivity)
    · apply (div_le_iff₀ (by positivity : 0<4*Real.pi)).2
      nlinarith [hshort i,Real.pi_pos]
  have hangle (i : ι) : 2*Real.pi*width i=Geometry.Basic.VectorAngle.angle (first i) (second i)/2 := by
    dsimp [width]
    field_simp [ne_of_gt Real.pi_pos]; ring
  have hc : ∀ q, sqNorm q=1 → ∃ i,
      Real.cos (2*Real.pi*width i)≤dot (axis i) q := by
    intro q hq
    obtain ⟨i,t,s,ht0,ht1,hs,he⟩ := hRay q hq
    refine ⟨i,?_⟩
    rw [hangle]
    exact ray_segment_in_bisector_cap (hfirst i) (hsecond i) (hshort i)
      hq ht0 ht1 hs he
  have hh := unit_caps_cover axis width haxis hwidth hc
  have hsum : (∑ i, 2*width i)=
      ∑ i, Geometry.Basic.VectorAngle.angle (first i) (second i)/(2*Real.pi) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [width]
    field_simp [ne_of_gt Real.pi_pos]; ring
  rwa [hsum] at hh

theorem common_witness_angle_lt_pi {x y w : Point} {r : ℝ}
    (hr : 0≤r) (hfar : r<length w)
    (hx : sqDist x w≤r^2) (hy : sqDist y w≤r^2) :
    Geometry.Basic.VectorAngle.angle x y<Real.pi := by
  have hw : 0<length w := hr.trans_lt hfar
  have hq0 : 0≤r/length w := div_nonneg hr hw.le
  have hq1 : r/length w<1 := (div_lt_iff₀ hw).2 (by simpa using hfar)
  have ha : Real.arcsin (r/length w)<Real.pi/2 := by
    have hle := Real.arcsin_le_pi_div_two (r/length w)
    by_contra hn
    have heq := le_antisymm hle (le_of_not_gt hn)
    have hsin := Real.sin_arcsin (by linarith : -1≤r/length w) hq1.le
    rw [heq,Real.sin_pi_div_two] at hsin
    linarith
  have hangle := common_witness_angle hr hfar hx hy
  linarith

/-- BII face witnesses discharge every local hypothesis of the independent
ray-cover-to-shadow-sum theorem. The witness and its radius may vary by edge. -/
theorem ray_cover_shadow_sum_of_witness {ι : Type*} [Fintype ι]
    (first second witness : ι → Point) (rod : ι → ℝ)
    (hr : ∀ i, 0≤rod i) (hfar : ∀ i, rod i<length (witness i))
    (hfirst : ∀ i, sqDist (first i) (witness i)≤(rod i)^2)
    (hsecond : ∀ i, sqDist (second i) (witness i)≤(rod i)^2)
    (hRay : ∀ q, sqNorm q=1 → ∃ i t s,
      0≤t ∧ t≤1 ∧ 0<s ∧ blend t (first i) (second i)=vsmul s q) :
    1≤∑ i, Geometry.Basic.VectorAngle.angle (first i) (second i)/(2*Real.pi) :=
  ray_cover_shadow_sum first second
    (fun i => endpoint_length_pos (hr i) (hfar i) (hfirst i))
    (fun i => endpoint_length_pos (hr i) (hfar i) (hsecond i))
    (fun i => common_witness_angle_lt_pi (hr i) (hfar i) (hfirst i) (hsecond i)) hRay

end
end DiskCovering.N18.Lower.Classification.GuardCapacityCircle
