module

public import DiskCovering.N23.Upper.LocalCoverage

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! A finite sector argument for this reflected fifteen-anchor polygon.
It uses signs of cross products and the negative x-coordinate of the final
upper anchor.  There is no floating-angle ordering or unstated winding claim. -/

namespace DiskCovering.N23.Upper
open Root (actualPoint boundary origin_point)
open Geometry.Basic (InTriangle cross sector_triangle_or_cap)
open Geometry.Circle (CircularCap mirror)
open Geometry.Rod.MeshCertificate

private theorem upper_half_sector (q : RawChart) (hx : (q.w 6).1 ≤ 0)
    (p : Point) (hp : 0 ≤ p.2) :
    ∃ i : Fin 15, 0 ≤ cross (q.boundary i) p ∧
      0 ≤ cross p (q.boundary (nextIndex i)) := by
  by_cases h0 : cross (q.w 0) p ≤ 0
  · refine ⟨14,?_⟩
    norm_num [RawChart.boundary,nextIndex,cross] at h0 ⊢
    exact ⟨hp,by linarith only [h0]⟩
  by_cases h1 : cross (q.w 1) p ≤ 0
  · refine ⟨0,?_⟩
    norm_num [RawChart.boundary,nextIndex,cross] at h0 h1 ⊢
    constructor <;> linarith
  by_cases h2 : cross (q.w 2) p ≤ 0
  · refine ⟨1,?_⟩
    norm_num [RawChart.boundary,nextIndex,cross] at h1 h2 ⊢
    constructor <;> linarith
  by_cases h3 : cross (q.w 3) p ≤ 0
  · refine ⟨2,?_⟩
    norm_num [RawChart.boundary,nextIndex,cross] at h2 h3 ⊢
    constructor <;> linarith
  by_cases h4 : cross (q.w 4) p ≤ 0
  · refine ⟨3,?_⟩
    norm_num [RawChart.boundary,nextIndex,cross] at h3 h4 ⊢
    constructor <;> linarith
  by_cases h5 : cross (q.w 5) p ≤ 0
  · refine ⟨4,?_⟩
    norm_num [RawChart.boundary,nextIndex,cross] at h4 h5 ⊢
    constructor <;> linarith
  by_cases h6 : cross (q.w 6) p ≤ 0
  · refine ⟨5,?_⟩
    norm_num [RawChart.boundary,nextIndex,cross] at h5 h6 ⊢
    constructor <;> linarith
  · refine ⟨6,?_⟩
    have hm : (q.w 6).1*p.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx hp
    norm_num [RawChart.boundary,nextIndex,cross,mirror] at h6 ⊢
    constructor <;> linarith

private theorem reflected_sectors (q : RawChart) (hx : (q.w 6).1 ≤ 0)
    (p : Point) :
    ∃ i : Fin 15, 0 ≤ cross (q.boundary i) p ∧
      0 ≤ cross p (q.boundary (nextIndex i)) := by
  by_cases hp : 0 ≤ p.2
  · exact upper_half_sector q hx p hp
  · have hm : 0 ≤ (mirror p).2 := by dsimp [mirror]; linarith
    obtain ⟨i,ha,hb⟩ := upper_half_sector q hx (mirror p) hm
    refine ⟨⟨(27-i.val)%15,by omega⟩,?_⟩
    fin_cases i <;>
      norm_num [RawChart.boundary,nextIndex,cross,mirror] at ha hb ⊢ <;>
      constructor <;> linarith

theorem boundary_sectors (p : Point) :
    ∃ i : Fin 15, 0 ≤ cross (boundary i) p ∧
      0 ≤ cross p (boundary (nextIndex i)) := by
  have hx : ((rawAt Root.exactRoot).w 6).1 ≤ 0 := by
    change Root.Program.node55 Root.exactRoot ≤ 0
    have hu : (Root.Bounds.Program.bound55.hi : ℝ) < 0 := by
      exact_mod_cast (show Root.Bounds.Program.bound55.hi < 0 by decide +kernel)
    exact ((Root.RangeBlocks.Program.range55 Root.exactRoot Root.exactRoot_isRoot.1).2.trans_lt hu).le
  obtain ⟨i,ha,hb⟩ := reflected_sectors (rawAt Root.exactRoot) hx p
  rw [raw_boundary_binding] at ha hb
  exact ⟨i,ha,hb⟩

theorem disk_regions (p : Point) (hp : inUnitDisk p) :
    Contains actualPoint Input.initialFaces p ∨
      ∃ i : Fin 15, CircularCap (boundary i) (boundary (nextIndex i)) p := by
  obtain ⟨i,ha,hb⟩ := boundary_sectors p
  obtain ht | hc := sector_triangle_or_cap (boundary_unit i) (boundary_unit (nextIndex i))
    hp (boundary_adjacent_cross_positive i) ha hb
  · left
    refine ⟨(Geometry.Rod.MeshCertificate.Face.mk 61 (46+i.val) (46+(nextIndex i).val)).normalize,?_,?_⟩
    · fin_cases i <;> decide +kernel
    · rw [Geometry.Rod.MeshCertificate.Face.contains_normalize]
      change InTriangle (actualPoint 61) (actualPoint (46+i.val))
        (actualPoint (46+(nextIndex i).val)) p
      rw [show actualPoint 61 = (0,0) from origin_point Root.exactRoot,
        actual_boundary,actual_boundary]
      exact ht
  · exact Or.inr ⟨i,hc⟩

end DiskCovering.N23.Upper
