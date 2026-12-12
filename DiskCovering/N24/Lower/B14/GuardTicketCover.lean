module

public import DiskCovering.N24.Lower.B14.GuardTicketData
public import DiskCovering.N24.Lower.B14.NormalChart

@[expose] public section

namespace DiskCovering.N24.Lower.B14.GuardTickets
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.AnnularPacket DiskCovering.N24.Lower.B14.OwnerFan
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

def Matches (i : Fin 43) (hb : D.B=14) (s : Fin C.rim.size) (rev : Bool) : Prop :=
  let t := ticket i
  let P := makePlacement D C hb s rev
  t.size=C.rim.size ∧ (∀ x : Fin C.rim.size,width t x.val=span D C (P.S x)) ∧ t.ear=marker P

theorem absent (hR : R≤comparisonRadius) (hb : D.B=14) (hm : D.m=24)
    (ha : (outerNonowners C).card=0) (s : Fin C.rim.size) (rev : Bool) (i : Fin 43) :
    ¬Matches (C:=C) i hb s rev := by
  rintro ⟨hs,w,e⟩
  let P := makePlacement D C hb s rev
  let L := labels D C hb hm ha P.O P.S
  have ch := chart_from_numbers (t:=ticket i) hb hR s rev hs w e
  exact (ticket i).sound (checked i) D C hs hb hm ha (D.rho_lt.le.trans hR)
    P L (ch.source (checked i) L hR hb ha)

end
end DiskCovering.N24.Lower.B14.GuardTickets
