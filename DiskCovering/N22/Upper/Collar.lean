module

public import DiskCovering.N22.Upper.Midpoint

@[expose] public section

/-!
A pointwise replacement for the folded filling argument of PROOF §1.2.
In each half-sector, two exact chord lines cut off the circular caps.  The
remaining quadrilateral is covered by the midpoint mesh, the switching
triangle, and two triangles contained in single disks.  Thus no unstated
Jordan or polygon-filling hypothesis is used in the upper construction.
-/

namespace DiskCovering.N22.Upper
open Geometry.Basic (InTriangle blend cross dot sqNorm sqNorm_nonneg switching_triangle_covered unitDisk_iff vadd vsub)
open Geometry.Rod (orient orient_cyclic triangle_flip triangle_of_halfplanes triangle_split_collinear)
open Geometry.Circle (CircularCap)
noncomputable section
open DiskCovering.N22.Root.Construction

theorem anchor_dist_b {c s : ℝ} (hunit : c^2+s^2=1) (r : ℝ) :
    sqDist (anchor c s r) (b0 c r)=r^2 := by
  have hs : s^2=1-c^2 := by linarith
  dsimp [anchor,b0,sqDist]
  ring_nf
  simp only [hs]
  ring

theorem anchor_dist_m {c s : ℝ} (hunit : c^2+s^2=1) (r : ℝ) :
    sqDist (anchor c s r) (mid c s r)=r^2 := by
  have hs : s^2=1-c^2 := by linarith
  dsimp [anchor,mid,sqDist]
  ring_nf
  simp only [hs]
  ring

theorem anchorBefore_dist_b {c s : ℝ} (hunit : c^2+s^2=1) (r : ℝ) :
    sqDist (anchorBefore c s r) (b0 c r)=r^2 := by
  have hs : s^2=1-c^2 := by linarith
  dsimp [anchorBefore,b0,sqDist]
  ring_nf
  simp only [hs]
  ring

theorem anchorAfter_dist_m {c s : ℝ} (hunit : c^2+s^2=1) (r : ℝ) :
    sqDist (anchorAfter c s r) (mid c s r)=r^2 := by
  have hs : s^2=1-c^2 := by linarith
  dsimp [anchorAfter,mid,sqDist]
  ring_nf
  simp only [hs]
  ring

theorem anchor_norm {c s r : ℝ} (hunit : c^2+s^2=1)
    (hscale : r^2*(32*c^4-8*c^2+1)=1) : sqNorm (anchor c s r)=1 := by
  have hs : s^2=1-c^2 := by linarith
  calc
    _ = r^2*(32*c^4-8*c^2+1) := by
      dsimp [anchor,sqNorm]
      ring_nf
      simp only [hs]
      ring
    _ = 1 := hscale

theorem anchorBefore_norm {c s r : ℝ} (hunit : c^2+s^2=1)
    (hscale : r^2*(32*c^4-8*c^2+1)=1) : sqNorm (anchorBefore c s r)=1 := by
  have he : sqNorm (anchorBefore c s r)=sqNorm (anchor c s r) := by
    dsimp [anchorBefore,anchor,sqNorm]
    ring
  rw [he]
  exact anchor_norm hunit hscale

theorem anchorAfter_norm {c s r : ℝ} (hunit : c^2+s^2=1)
    (hscale : r^2*(32*c^4-8*c^2+1)=1) : sqNorm (anchorAfter c s r)=1 := by
  have hs : s^2=1-c^2 := by linarith
  calc
    _ = r^2*(32*c^4-8*c^2+1) := by
      dsimp [anchorAfter,sqNorm]
      ring_nf
      simp only [hs]
      ring
    _ = 1 := hscale

private theorem midpoint_in_disk {a b z : Point} {r : ℝ}
    (ha : sqDist a z ≤ r^2) (hb : sqDist b z ≤ r^2) :
    sqDist (blend (1/2) a b) z ≤ r^2 := by
  have he : 4*sqDist (blend (1/2) a b) z =
      2*sqDist a z+2*sqDist b z-sqDist a b := by
    dsimp [blend,sqDist]
    ring
  have hn : 0 ≤ sqDist a b := sqNorm_nonneg (vsub a b)
  nlinarith [he]

theorem chordB_distance {c s : ℝ} (hunit : c^2+s^2=1) (r : ℝ) :
    sqDist (chordB c s r) (b0 c r) ≤ r^2 := by
  have he : chordB c s r=blend (1/2) (anchorBefore c s r) (anchor c s r) := by
    apply Prod.ext <;> dsimp [chordB,blend,anchorBefore,anchor] <;> ring
  rw [he]
  exact midpoint_in_disk (anchorBefore_dist_b hunit r).le (anchor_dist_b hunit r).le

theorem chordM_distance {c s : ℝ} (hunit : c^2+s^2=1) (r : ℝ) :
    sqDist (chordM c s r) (mid c s r) ≤ r^2 := by
  have he : chordM c s r=blend (1/2) (anchor c s r) (anchorAfter c s r) := by
    apply Prod.ext <;> dsimp [chordM,blend,anchor,anchorAfter] <;> ring
  rw [he]
  exact midpoint_in_disk (anchor_dist_m hunit r).le (anchorAfter_dist_m hunit r).le

/-- All four signs needed by the actual diagonal flip. -/
private theorem collar_orientations {c s r : ℝ}
    (hc : 0<c) (hs : 0<s) (hr : 0<r) (hc2 : 3/4<c^2) :
    0<orient (0,0) (b0 c r) (anchor c s r) ∧
    0<orient (0,0) (anchor c s r) (mid c s r) ∧
    0<orient (0,0) (b0 c r) (mid c s r) ∧
    0<orient (b0 c r) (anchor c s r) (mid c s r) := by
  have h2 : 0<2*c^2-1 := by linarith
  have h4 : 0<4*c^2-1 := by linarith
  have e1 : orient (0,0) (b0 c r) (anchor c s r)=4*r^2*c*s*(4*c^2-1) := by
    dsimp [orient,cross,vsub,b0,anchor]; ring
  have e2 : orient (0,0) (anchor c s r) (mid c s r)=8*r^2*c^3*s := by
    dsimp [orient,cross,vsub,mid,anchor]; ring
  have e3 : orient (0,0) (b0 c r) (mid c s r)=16*r^2*c^3*s := by
    dsimp [orient,cross,vsub,b0,mid]; ring
  have e4 : orient (b0 c r) (anchor c s r) (mid c s r)=4*r^2*c*s*(2*c^2-1) := by
    dsimp [orient,cross,vsub,b0,mid,anchor]; ring
  rw [e1,e2,e3,e4]
  constructor
  · positivity
  constructor
  · positivity
  constructor <;> positivity

/-- The two halves adjacent to an anchor fill by a genuine convex flip. -/
theorem collar_core_covered {c s r : ℝ}
    (hunit : c^2+s^2=1) (hc : 0<c) (hs : 0<s) (hr : 0<r)
    (hc2 : 3/4<c^2) {p : Point}
    (hp : InTriangle (0,0) (b0 c r) (anchor c s r) p ∨
      InTriangle (0,0) (anchor c s r) (mid c s r) p) : LocalCovered c s r p := by
  have ho := collar_orientations hc hs hr hc2
  obtain h | h := triangle_flip ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 hp
  · exact half_triangle_covered hunit r h
  · have h' : InTriangle (b0 c r) (mid c s r) (anchor c s r) p := by
      apply Geometry.Rod.MeshCertificate.triangle_reverse.mp
      exact Geometry.Rod.MeshCertificate.triangle_cycle.mp h
    obtain hb | hm := switching_triangle_covered
      (anchor_dist_b hunit r).le (anchor_dist_m hunit r).le h'
    · exact ⟨3,hb⟩
    · exact ⟨5,hm⟩

/-- The closed half-sector 0 ≤ arg(p) ≤ h, including the origin. -/
theorem half_sector_covered {c s r : ℝ}
    (hunit : c^2+s^2=1) (hc : 0<c) (hs : 0<s) (hr : 0<r)
    (hc2 : 3/4<c^2) (hscale : r^2*(32*c^4-8*c^2+1)=1)
    (hsmall : r^2<1) {p : Point} (hp : inUnitDisk p)
    (hy : 0≤p.2) (hwedge : 0≤s*p.1-c*p.2) : LocalCovered c s r p := by
  have h2 : 0<2*c^2-1 := by linarith
  have h3 : 0<4*c^2-3 := by linarith
  have h4 : 0<4*c^2-1 := by linarith
  have h6 : 0<6*c^2-1 := by linarith
  have hs2 : s^2=1-c^2 := by linarith
  have hqx : 0<(anchor c s r).1 := by dsimp [anchor]; positivity
  have hqy : 0<(anchor c s r).2 := by dsimp [anchor]; positivity
  have hqnorm := anchor_norm hunit hscale
  have hbnorm := anchorBefore_norm hunit hscale
  have hmnorm := anchorAfter_norm hunit hscale
  have hqb := (anchor_dist_b hunit r).le
  have hqm := (anchor_dist_m hunit r).le
  have hB0 : sqDist (b0 c r) (b0 c r) ≤ r^2 := by simpa [sqDist] using sq_nonneg r
  have hM0 : sqDist (mid c s r) (mid c s r) ≤ r^2 := by simpa [sqDist] using sq_nonneg r
  by_cases hside : 0≤cross p (anchor c s r)
  · by_cases hcap : (anchor c s r).1≤p.1
    · refine ⟨3,?_⟩
      apply Geometry.Circle.CircularCap.distance_le hbnorm hqnorm hsmall
        (anchorBefore_dist_b hunit r).le hqb
      refine ⟨hp,?_⟩
      have hm := mul_le_mul_of_nonneg_left hcap (by linarith : 0≤2*(anchor c s r).1)
      convert hm using 1 <;> (dsimp [dot,vadd,anchorBefore,anchor]; ring)
    · have hx : p.1≤(anchor c s r).1 := le_of_lt (lt_of_not_ge hcap)
      have harea : 0<orient (0,0) (chordB c s r) (anchor c s r) := by
        have he : orient (0,0) (chordB c s r) (anchor c s r)=
            (anchor c s r).1*(anchor c s r).2 := by
          dsimp [orient,cross,vsub,chordB,anchor]; ring
        rw [he]; exact mul_pos hqx hqy
      have ht : InTriangle (0,0) (chordB c s r) (anchor c s r) p := by
        apply triangle_of_halfplanes harea
        · have hm := mul_nonneg hqx.le hy
          simpa [orient,cross,vsub,chordB,anchor] using hm
        · have hm := mul_nonneg hqy.le (sub_nonneg.mpr hx)
          convert hm using 1
          dsimp [orient,cross,vsub,chordB,anchor]
          ring
        · convert hside using 1
          dsimp [orient,cross,vsub]
          ring
      have ho := collar_orientations hc hs hr hc2
      have hgap : 0<orient (b0 c r) (chordB c s r) (anchor c s r) := by
        have he : orient (b0 c r) (chordB c s r) (anchor c s r)=
            r^2*c*s*(4*c^2-3)*(4*c^2-1) := by
          dsimp [orient,cross,vsub,b0,chordB,anchor]; ring
        rw [he]; positivity
      have hcol : orient (0,0) (chordB c s r) (b0 c r)=0 := by
        simp [orient,cross,vsub,chordB,b0]
      obtain ht | ht := triangle_split_collinear harea ho.1 hgap hcol ht
      · exact collar_core_covered hunit hc hs hr hc2 (Or.inl ht)
      · exact ⟨3,triangle_in_disk hB0 (chordB_distance hunit r) hqb ht⟩
  · have hside' : 0≤cross (anchor c s r) p := by
      dsimp [cross] at hside ⊢
      linarith
    by_cases hcap : r*(6*c^2-1)≤c*p.1+s*p.2
    · refine ⟨5,?_⟩
      apply Geometry.Circle.CircularCap.distance_le hqnorm hmnorm hsmall hqm (anchorAfter_dist_m hunit r).le
      refine ⟨hp,?_⟩
      have he : dot (vadd (anchor c s r) (anchorAfter c s r)) p-
          dot (vadd (anchor c s r) (anchorAfter c s r)) (anchor c s r)=
          2*r*(6*c^2-1)*(c*p.1+s*p.2-r*(6*c^2-1)) := by
        dsimp [dot,vadd,anchor,anchorAfter]
        ring_nf
        simp only [hs2]
        ring
      have hn := mul_nonneg (by positivity : 0≤2*r*(6*c^2-1)) (sub_nonneg.mpr hcap)
      linarith [he]
    · have hproj : c*p.1+s*p.2≤r*(6*c^2-1) := le_of_lt (lt_of_not_ge hcap)
      have harea : 0<orient (0,0) (anchor c s r) (chordM c s r) := by
        have he : orient (0,0) (anchor c s r) (chordM c s r)=2*r^2*c*s*(6*c^2-1) := by
          dsimp [orient,cross,vsub,anchor,chordM]; ring
        rw [he]; positivity
      have ht : InTriangle (0,0) (anchor c s r) (chordM c s r) p := by
        apply triangle_of_halfplanes harea
        · simpa [orient,cross,vsub] using hside'
        · have he : orient (anchor c s r) (chordM c s r) p=
              2*r*c*s*(r*(6*c^2-1)-(c*p.1+s*p.2)) := by
            dsimp [orient,cross,vsub,anchor,chordM]
            ring_nf
            simp only [hs2]
            ring
          rw [he]
          exact mul_nonneg (by positivity) (sub_nonneg.mpr hproj)
        · have he : orient (chordM c s r) (0,0) p=
              r*(6*c^2-1)*(s*p.1-c*p.2) := by
            dsimp [orient,cross,vsub,chordM]; ring
          rw [he]
          exact mul_nonneg (by positivity) hwedge
      have ho := collar_orientations hc hs hr hc2
      have harea' : 0<orient (chordM c s r) (0,0) (anchor c s r) := by
        rw [orient_cyclic]
        exact harea
      have hgap : 0<orient (chordM c s r) (mid c s r) (anchor c s r) := by
        have he : orient (chordM c s r) (mid c s r) (anchor c s r)=
            2*r^2*c*s*(2*c^2-1) := by
          dsimp [orient,cross,vsub,chordM,mid,anchor]; ring
        rw [he]; positivity
      have hinner : 0<orient (mid c s r) (0,0) (anchor c s r) := by
        rw [orient_cyclic]
        exact ho.2.1
      have hcol : orient (chordM c s r) (0,0) (mid c s r)=0 := by
        dsimp [orient,cross,vsub,chordM,mid]; ring
      have ht' := Geometry.Rod.MeshCertificate.triangle_cycle.mp (Geometry.Rod.MeshCertificate.triangle_cycle.mp ht)
      obtain ht' | ht' := triangle_split_collinear harea' hgap hinner hcol ht'
      · exact ⟨5,triangle_in_disk (chordM_distance hunit r) hM0 hqm ht'⟩
      · exact collar_core_covered hunit hc hs hr hc2
          (Or.inr (Geometry.Rod.MeshCertificate.triangle_cycle.mp ht'))

/-- Reflection joins the two closed half-sectors, without a symmetry
assumption on competitors: this theorem concerns only the fixed construction. -/
theorem full_sector_covered {c s r : ℝ}
    (hunit : c^2+s^2=1) (hc : 0<c) (hs : 0<s) (hr : 0<r)
    (hc2 : 3/4<c^2) (hscale : r^2*(32*c^4-8*c^2+1)=1)
    (hsmall : r^2<1) {p : Point} (hp : inUnitDisk p)
    (hy : 0≤p.2) (hwedge : 0≤2*c*s*p.1-(2*c^2-1)*p.2) : LocalCovered c s r p := by
  by_cases h : 0≤s*p.1-c*p.2
  · exact half_sector_covered hunit hc hs hr hc2 hscale hsmall hp hy h
  · have hp' : inUnitDisk (reflect c s p) := by
      rw [unitDisk_iff,reflect_sqNorm hunit]
      exact (unitDisk_iff p).mp hp
    have hy' : 0≤(reflect c s p).2 := hwedge
    have hw' : 0≤s*(reflect c s p).1-c*(reflect c s p).2 := by
      have hs2 : s^2=1-c^2 := by linarith
      have he : s*(reflect c s p).1-c*(reflect c s p).2=-(s*p.1-c*p.2) := by
        dsimp [reflect]
        ring_nf
        simp only [hs2]
        ring
      rw [he]
      linarith
    obtain ⟨i,hi⟩ := half_sector_covered hunit hc hs hr hc2 hscale hsmall hp' hy' hw'
    refine ⟨reflectedIndex i,?_⟩
    have hd := reflect_sqDist hunit (reflect c s p) (localCenters c s r i)
    rw [reflect_involutive hunit,reflect_localCenters hunit] at hd
    exact hd.le.trans hi

end
end DiskCovering.N22.Upper
