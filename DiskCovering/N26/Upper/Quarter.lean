module

public import DiskCovering.N26.Upper.CircleGeometry
public import DiskCovering.N26.Upper.Enclosures

@[expose] public section

namespace DiskCovering.N26.Upper
open DiskCovering.N26.Root (reflectY)
open Geometry.Basic (length sqNorm)
open Exact.Interval
noncomputable section

private theorem lower_positive {a : Bounds} {v : ℝ} (hp : 0 < a.lo) (h : Contains a v) :
    0 < v := lt_of_lt_of_le (by exact_mod_cast hp) h.1

structure QuarterFacts (z : Root.Variables) : Prop where
  unit0 : sqNorm (Root.quarter z).q0 = 1
  unit1 : sqNorm (Root.quarter z).q1 = 1
  unit2 : sqNorm (Root.quarter z).q2 = 1
  unit3 : sqNorm (Root.quarter z).q3 = 1
  e00 : sqDist (Root.quarter z).q0 (Root.quarter z).c0 = z 2
  e01 : sqDist (Root.quarter z).q0 (Root.quarter z).c1 = z 2
  e11 : sqDist (Root.quarter z).q1 (Root.quarter z).c1 = z 2
  e12 : sqDist (Root.quarter z).q1 (Root.quarter z).c2 = z 2
  e22 : sqDist (Root.quarter z).q2 (Root.quarter z).c2 = z 2
  e23 : sqDist (Root.quarter z).q2 (Root.quarter z).c3 = z 2
  e33 : sqDist (Root.quarter z).q3 (Root.quarter z).c3 = z 2
  e34 : sqDist (Root.quarter z).q3 (Root.quarter z).c4 = z 2

def top1 (z : Root.Variables) : Point := (z 0, Real.sqrt (z 2))
def top2 (z : Root.Variables) : Point := (z 1, Real.sqrt (z 2))
def dropR (p : Point) (t : ℝ) : Point := (p.1,p.2-Real.sqrt t)

/-- Ordered representatives of the five positive and three weak inner-face orbits. -/
def threeRods (w : Point) (a b c : Point) (t : ℝ) : Prop :=
  sqDist w a = t ∧ sqDist w b = t ∧ sqDist w c = t

structure InnerFacts (z : Root.Variables) : Prop where
  w1217 : threeRods (Root.quarter z).w1 (Root.quarter z).c1 (Root.quarter z).c2 (Root.quarter z).c17 (z 2)
  w11617 : threeRods (top1 z) (Root.quarter z).c1 (Root.quarter z).c16 (Root.quarter z).c17 (z 2)
  w3418 : threeRods (circum (Root.quarter z).c3 (Root.quarter z).c4 (Root.quarter z).c18)
    (Root.quarter z).c3 (Root.quarter z).c4 (Root.quarter z).c18 (z 2)
  w31718 : threeRods (Root.quarter z).w3 (Root.quarter z).c3 (Root.quarter z).c17 (Root.quarter z).c18 (z 2)
  w171824 : threeRods (top2 z) (Root.quarter z).c17 (Root.quarter z).c18 (Root.quarter z).c24 (z 2)
  w0116 : threeRods (dropR (Root.quarter z).c1 (z 2)) (Root.quarter z).c0 (Root.quarter z).c1 (Root.quarter z).c16 (z 2)
  w161724 : threeRods (dropR (Root.quarter z).c17 (z 2)) (Root.quarter z).c16 (Root.quarter z).c17 (Root.quarter z).c24 (z 2)
  w182425 : threeRods (dropR (Root.quarter z).c18 (z 2)) (Root.quarter z).c18 (Root.quarter z).c24 (reflectY (Root.quarter z).c24) (z 2)

structure MovingInnerFacts (z : Root.Variables) : Prop where
  w1217 : threeRods (Root.quarter z).w1 (Root.quarter z).c1 (Root.quarter z).c2 (Root.quarter z).c17 (z 2)
  w11617 : threeRods (top1 z) (Root.quarter z).c1 (Root.quarter z).c16 (Root.quarter z).c17 (z 2)
  w3418 : threeRods (circum (Root.quarter z).c3 (Root.quarter z).c4 (Root.quarter z).c18)
    (Root.quarter z).c3 (Root.quarter z).c4 (Root.quarter z).c18
    (Root.circumSquared (Root.quarter z).c3 (Root.quarter z).c4 (Root.quarter z).c18)
  w31718 : threeRods (Root.quarter z).w3 (Root.quarter z).c3 (Root.quarter z).c17 (Root.quarter z).c18 (z 2)
  w171824 : threeRods (top2 z) (Root.quarter z).c17 (Root.quarter z).c18 (Root.quarter z).c24 (z 2)
  w0116 : threeRods (dropR (Root.quarter z).c1 (z 2)) (Root.quarter z).c0 (Root.quarter z).c1 (Root.quarter z).c16 (z 2)
  w161724 : threeRods (dropR (Root.quarter z).c17 (z 2)) (Root.quarter z).c16 (Root.quarter z).c17 (Root.quarter z).c24 (z 2)
  w182425 : threeRods (dropR (Root.quarter z).c18 (z 2)) (Root.quarter z).c18 (Root.quarter z).c24 (reflectY (Root.quarter z).c24) (z 2)

private theorem down_dist (p : Point) {t : ℝ} (ht : 0 ≤ t) : sqDist (dropR p t) p = t := by
  dsimp [sqDist,dropR]
  nlinarith only [Real.sq_sqrt ht]

theorem moving_quarter_facts (z : Root.Variables) (hz : z ∈ Root.box) :
    QuarterFacts z ∧ MovingInnerFacts z := by
  let q := Root.quarter z
  let t := z 2
  let r := Real.sqrt t
  have h := (enclose z hz).1
  have ht : 0 ≤ t := (lower_positive (by decide +kernel) h.t).le
  have ht1 : 0 ≤ 1 - t := by
    have htmax := h.t.2
    norm_num [ib] at htmax
    dsimp [t]
    linarith
  have r2 : r^2 = t := Real.sq_sqrt ht
  have h1 := mid_lengths (r := r) (lower_positive (by decide +kernel) h.gap0).le
  have h17 := mid_lengths (r := r) (lower_positive (by decide +kernel) h.gap1).le
  have h18 := axis_lengths (r := r) (lower_positive (by decide +kernel) h.gap2).le
  have ref1 := axis_reflection q.c1 q.q0 (ne_of_gt (lower_positive (by decide +kernel) h.norm1))
  have ref2 := axis_reflection q.c2 q.q1 (ne_of_gt (lower_positive (by decide +kernel) h.norm2))
  have ref3 := axis_reflection q.c3 q.q2 (ne_of_gt (lower_positive (by decide +kernel) h.norm3))
  have c3len := lower_center_lengths q.q2 q.w3 t
    (lower_positive (by decide +kernel) h.length) (lower_positive (by decide +kernel) h.height).le
  have c4len := final_axis q.q3 t (lower_positive (by decide +kernel) h.axis).le
  have e0 : sqDist q.q0 q.c0 = t := by
    change sqDist (Real.sqrt (1-t),r) (Real.sqrt (1-t),0) = t
    simpa [sqDist] using r2
  have unit0 : sqNorm q.q0 = 1 := by
    change (Real.sqrt (1-t))^2 + r^2 = 1
    rw [Real.sq_sqrt ht1,r2]
    ring
  have e01 : sqDist q.q0 q.c1 = t := (dist_comm _ _).trans h1.1
  have e11 : sqDist q.q1 q.c1 = t := ref1.2.trans e01
  have w1c1 : sqDist q.w1 q.c1 = t :=
    (translate_first q.c1 q.c17 (top1 z)).trans h17.1
  have w1c17 : sqDist q.w1 q.c17 = t :=
    (translate_second q.c1 q.c17 (top1 z)).trans h1.2.1
  have e12 : sqDist q.q1 q.c2 = t :=
    (dist_comm _ _).trans ((translate_first q.q1 q.w1 q.c1).trans w1c1)
  have w1c2 : sqDist q.w1 q.c2 = t :=
    (dist_comm _ _).trans ((translate_second q.q1 q.w1 q.c1).trans e11)
  have e22 : sqDist q.q2 q.c2 = t := ref2.2.trans e12
  have e23 : sqDist q.q2 q.c3 = t := (dist_comm _ _).trans c3len.1
  have e33 : sqDist q.q3 q.c3 = t := ref3.2.trans e23
  refine ⟨⟨unit0,ref1.1.trans unit0,ref2.1.trans (ref1.1.trans unit0),
    ref3.1.trans (ref2.1.trans (ref1.1.trans unit0)),e0,e01,e11,e12,e22,e23,e33,c4len⟩,?_⟩
  have top1d : sqDist (top1 z) q.c16 = t := by
    change sqDist (z 0,r) (z 0,0) = t
    simpa [sqDist] using r2
  have top2g : sqDist (top2 z) q.c24 = t := by
    change sqDist (z 1,r) (z 1,0) = t
    simpa [sqDist] using r2
  have free := circum_lengths q.c3 q.c4 q.c18 (ne_of_gt (lower_positive (by decide +kernel) h.cross3))
  refine ⟨⟨w1c1,w1c2,w1c17⟩,⟨(dist_comm _ _).trans h1.2.1,top1d,
      (dist_comm _ _).trans h17.1⟩,
    free,
    ⟨(dist_comm _ _).trans c3len.2,
      (translate_first q.c17 q.c18 (top2 z)).trans h18.1,
      (translate_second q.c17 q.c18 (top2 z)).trans h17.2.1⟩,
    ⟨(dist_comm _ _).trans h17.2.1,(dist_comm _ _).trans h18.1,top2g⟩,
    ⟨h1.2.2.1,down_dist q.c1 ht,h1.2.2.2⟩,
    ⟨h17.2.2.1,down_dist q.c17 ht,h17.2.2.2⟩,
    ⟨down_dist q.c18 ht,h18.2.1,h18.2.2⟩⟩

theorem quarter_facts (z : Root.Variables) (hz : z ∈ Root.box) (hh : Root.residual z = 0) :
    QuarterFacts z ∧ InnerFacts z := by
  obtain ⟨hq,hi⟩ := moving_quarter_facts z hz
  have he : Root.circumSquared (Root.quarter z).c3 (Root.quarter z).c4 (Root.quarter z).c18 = z 2 :=
    sub_eq_zero.mp hh
  refine ⟨hq,hi.w1217,hi.w11617,?_,hi.w31718,hi.w171824,hi.w0116,hi.w161724,hi.w182425⟩
  simpa only [he] using hi.w3418

end
end DiskCovering.N26.Upper
