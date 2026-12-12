module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.AngularBoundary
public import DiskCovering.N20.Lower.Classification.SupportedCycle.DirectionCover

@[expose] public section

/-! A nonzero boundary angle forces membership in a real face of the
selected finite family. This works at any point, including an original
site or a degenerate location on an internal edge; only the exterior
boundary must avoid that point. No polygon Jordan theorem is assumed. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Rod (orient triangle_of_halfplanes)
open Geometry.Basic (InTriangle PreparedCover blend cross dot exists_point_avoiding_existing_centers_and_collinearities length sqNorm vsub)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle.AngularStep DiskCovering.N20.Lower.Classification.SupportedCycle.DirectionCover
noncomputable section

def faceRegion {m : ℕ} {c : Fin m → Point} (f : ActualFace c) : Set Point :=
  {x | InTriangle (c (f.labels 0)) (c f.positiveSecond) (c f.positiveThird) x}

variable {N : ℕ} {ρ : ℝ} (C : PreparedCover N ρ)

theorem faceRegion_closed (f : ActualFace C.center) : IsClosed (faceRegion f) := by
  let a := C.center (f.labels 0)
  let b := C.center f.positiveSecond
  let c := C.center f.positiveThird
  have harea : 0 < orient a b c := f.positive_orientation C.general_position.no_three
  have heq : faceRegion f = {x | 0 ≤ orient a b x} ∩
      {x | 0 ≤ orient b c x} ∩ {x | 0 ≤ orient c a x} := by
    ext x
    constructor
    · intro h
      obtain ⟨hab,hbc,hca⟩ := (Geometry.Rod.InTriangle.halfplanes (hp := h)) harea
      exact ⟨⟨hab,hbc⟩,hca⟩
    · rintro ⟨⟨hab,hbc⟩,hca⟩
      exact triangle_of_halfplanes harea hab hbc hca
  rw [heq]
  exact ((isClosed_le continuous_const (by fun_prop [orient,cross,vsub])).inter
    (isClosed_le continuous_const (by fun_prop [orient,cross,vsub]))).inter
    (isClosed_le continuous_const (by fun_prop [orient,cross,vsub]))

theorem faceAngle_zero_of_not_mem (f : ActualFace C.center) {x : Point}
    (hx : GenericProbe.Generic C.center x) (hnot : x ∉ faceRegion f) :
    faceAngle f x=0 := by
  rw [faceAngle_triangle]
  have hd := f.positive_labels
  have hu := hx.cross_sub_ne hd.1
  have hv := hx.cross_sub_ne hd.2.1
  have hw := hx.cross_sub_ne hd.2.2.1.symm
  apply triangleWeight_zero_of_mixed hu hv hw
  · rintro ⟨hab,hbc,hca⟩
    apply hnot
    have hid (a b : Point) : orient a b x=cross (vsub a x) (vsub b x) := by
      unfold orient cross vsub
      ring
    apply triangle_of_halfplanes (f.positive_orientation C.general_position.no_three)
    · rw [hid]; exact hab.le
    · rw [hid]; exact hbc.le
    · rw [hid]; exact hca.le
  · rintro ⟨hab,hbc,hca⟩
    have harea := positive_face_translated_area C f x
    have hid (a b c : Point) : orient a b c=cross a b+cross b c+cross c a := by
      unfold orient cross vsub
      ring
    rw [hid] at harea
    linarith

theorem generic_probe_near {m : ℕ} (c : Fin m → Point) (hc : Function.Injective c)
    (base : Point) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Point,|x.1-base.1| < ε ∧ |x.2-base.2| < ε ∧ GenericProbe.Generic c x := by
  obtain ⟨x,hx,hy,_,hg⟩ := exists_point_avoiding_existing_centers_and_collinearities c hc
    (xlo := base.1-ε) (xhi := base.1+ε) (ylo := base.2-ε) (yhi := base.2+ε)
    (by linarith) (by linarith)
  exact ⟨x,abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,
    abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩,hg⟩

theorem lower_at_point_of_generic {m : ℕ} (c : Fin m → Point)
    (hc : Function.Injective c) (base : Point) (f : Point → ℝ)
    (hf : ContinuousAt f base) (K ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ x,|x.1-base.1| < ε → |x.2-base.2| < ε →
      GenericProbe.Generic c x → K ≤ f x) : K ≤ f base := by
  by_contra hnot
  have hlt : f base < K := lt_of_not_ge hnot
  have hpre : {x : Point | f x < K} ∈ nhds base :=
    hf.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hpre
  obtain ⟨x,hx,hy,hg⟩ := generic_probe_near c hc base (lt_min hε hδ)
  have hb : x ∈ Metric.ball base δ := by
    change max (dist x.1 base.1) (dist x.2 base.2)<δ
    simpa only [Real.dist_eq] using max_lt_iff.mpr
      ⟨hx.trans_le (min_le_right ε δ),hy.trans_le (min_le_right ε δ)⟩
  exact not_lt_of_ge
    (hbound x (hx.trans_le (min_le_left ε δ)) (hy.trans_le (min_le_left ε δ)) hg)
    (hball hb)

theorem atPoint_continuousAt {p q base : Point}
    (havoid : ∀ t : ℝ,0 ≤ t → t ≤ 1 → blend t p q ≠ base) :
    ContinuousAt (atPoint p q) base := by
  have hd : 0 < denominator (vsub p base) (vsub q base) := by
    apply denominator_pos_of_segment
    intro t ht0 ht1 he
    apply havoid t ht0 ht1
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    apply Prod.ext
    · dsimp [blend,vsub] at hx ⊢; nlinarith only [hx]
    · dsimp [blend,vsub] at hy ⊢; nlinarith only [hy]
  have hnum : Continuous (fun x : Point => cross (vsub p x) (vsub q x)) := by
    fun_prop [cross,vsub]
  have hden : Continuous (fun x : Point => denominator (vsub p x) (vsub q x)) := by
    fun_prop [denominator,length,sqNorm,dot,vsub]
  exact (Real.continuous_arctan.continuousAt.comp
    (hnum.continuousAt.div hden.continuousAt hd.ne')).const_mul 2

def sideAngle (S : Finset (ActualFace C.center)) (x : Point) : ℝ :=
  ∑ e ∈ actualDirectedBoundary S,atPoint (C.center e.1) (C.center e.2) x

theorem sideAngle_faces (S : Finset (ActualFace C.center)) (x : Point) :
    sideAngle C S x=∑ f ∈ S,faceAngle f x :=
  actualDirectedBoundary_sum C.general_position.injective C.general_position.no_three
    C.general_position.no_four C.general_position.no_boundary_three S
    (fun e => atPoint (C.center e.1) (C.center e.2) x)
    (fun e => atPoint_swap (C.center e.1) (C.center e.2) x)

theorem sideAngle_continuousAt (S : Finset (ActualFace C.center)) (base : Point)
    (havoid : ∀ e ∈ actualDirectedBoundary S,∀ t : ℝ,0 ≤ t → t ≤ 1 →
      blend t (C.center e.1) (C.center e.2) ≠ base) :
    ContinuousAt (sideAngle C S) base := by
  unfold ContinuousAt sideAngle
  exact tendsto_finsetSum _ (fun e he => atPoint_continuousAt (havoid e he))

/-- Every nonzero side angle at a point is accounted for by an actual
selected face containing that point, including limiting/degenerate cases. -/
theorem exists_face_of_sideAngle_ne_zero (S : Finset (ActualFace C.center)) (base : Point)
    (havoid : ∀ e ∈ actualDirectedBoundary S,∀ t : ℝ,0 ≤ t → t ≤ 1 →
      blend t (C.center e.1) (C.center e.2) ≠ base)
    (hne : sideAngle C S base ≠ 0) : ∃ f ∈ S,base ∈ faceRegion f := by
  classical
  by_contra hnone
  push Not at hnone
  have hnbd : ∀ᶠ x in nhds base,∀ f : S,x ∉ faceRegion f.val := by
    apply Filter.eventually_all.mpr
    intro f
    exact (faceRegion_closed C f.val).isOpen_compl.mem_nhds (hnone f.val f.property)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnbd
  have hzero (x : Point) (hx : |x.1-base.1| < ε) (hy : |x.2-base.2| < ε)
      (hg : GenericProbe.Generic C.center x) : sideAngle C S x=0 := by
    have hb : x ∈ Metric.ball base ε := by
      change max (dist x.1 base.1) (dist x.2 base.2)<ε
      simpa only [Real.dist_eq] using max_lt_iff.mpr ⟨hx,hy⟩
    rw [sideAngle_faces]
    apply Finset.sum_eq_zero
    intro f hf
    exact faceAngle_zero_of_not_mem C f hg (hball hb ⟨f,hf⟩)
  have hcont := sideAngle_continuousAt C S base havoid
  have hlow := lower_at_point_of_generic C.center C.general_position.injective base
    (sideAngle C S) hcont 0 ε hε (by intro x hx hy hg; rw [hzero x hx hy hg])
  have hhigh := lower_at_point_of_generic C.center C.general_position.injective base
    (fun x => -sideAngle C S x) hcont.neg 0 ε hε
    (by intro x hx hy hg; rw [hzero x hx hy hg]; norm_num)
  exact hne (by linarith)

end
end DiskCovering.N20.Lower.Classification.SupportedCycle
