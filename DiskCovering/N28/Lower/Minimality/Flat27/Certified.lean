module

public import DiskCovering.N28.Lower.Minimality.Flat27.Ordered
public import DiskCovering.N28.Lower.Minimality.Flat27.TwoDeep.Block000
public import DiskCovering.N28.Lower.Minimality.Flat27.TwoDeep.Block001

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Flat27
open Root (upperRadius)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization

def twoDeepBlocks : List (Exact.Certificate.CompactData.Payload × List Nat) :=
  [(TwoDeep.Block000.payload,TwoDeep.Block000.keys), (TwoDeep.Block001.payload,TwoDeep.Block001.keys)]

theorem accepted {b} (hb : b ∈ twoDeepBlocks) {rs : List Row} (hd : decode b.1=some rs)
    {r : Row} (hr : r ∈ rs) : DiskCovering.N28.Lower.Minimality.Flat27.Physical.acceptsRow r = true := by
  have h : ((decode b.1).any fun rows =>
      decide (rows.map Row.key = b.2) && rows.all DiskCovering.N28.Lower.Minimality.Flat27.Physical.acceptsRow) = true := by
    simp only [twoDeepBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact TwoDeep.Block000.accepted
    · exact TwoDeep.Block001.accepted
  rw [hd] at h
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 r hr

theorem excludes {b} (hb : b ∈ twoDeepBlocks) {rs} (hd : decode b.1=some rs)
    {r : Row} (hr : r ∈ rs) (z : Vertex → Point) (rods : RodsWithin r z upperRadius)
    (g u : Fin 16 → ℝ) (t : ℝ) (order : DiskCovering.N28.Lower.Minimality.Flat27.Physical.Ordered z g u t) : False :=
  DiskCovering.N28.Lower.Minimality.Flat27.Physical.row_sound (accepted hb hd hr) g u ⟨order.nonneg,order.cap,order.total,order.angles⟩
    z rods t order.point

theorem exclude_placement {d : Fin 27 → Point} {C : BoundaryCycle d} (hn : NormalizedCover d upperRadius)
    {b} (hb : b ∈ twoDeepBlocks) {rs} (hd : decode b.1=some rs) {r} (hr : r ∈ rs)
    (P : Placement r C) : False := by
  obtain ⟨g,u,t,ht⟩ := P.ordered hn
  exact excludes hb hd hr P.point (P.rods hn) g u t ht

end DiskCovering.N28.Lower.Minimality.Flat27
