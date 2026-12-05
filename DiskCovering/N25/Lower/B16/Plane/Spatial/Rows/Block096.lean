module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block044
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block045
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block050
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block051
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block044
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block045
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block050
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block051

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block096

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block044.entry ++
  (List.finRange 12).map Scalars.Block045.entry ++
  (List.finRange 12).map Scalars.Block050.entry ++
  (List.finRange 12).map Scalars.Block051.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block044.checked j
  · rw [← hj]; exact Scalars.Block045.checked j
  · rw [← hj]; exact Scalars.Block050.checked j
  · rw [← hj]; exact Scalars.Block051.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(22,(548537/200000)), (246,-1)], (-39419/12500)⟩,
  ⟨#[(22,(21207/4000)), (246,-1)], (-3082217/1000000)⟩,
  ⟨#[(22,(3550983/500000)), (246,-1)], (-47058/15625)⟩,
  ⟨#[(22,(8512043/1000000)), (246,-1)], (-736859/250000)⟩,
  ⟨#[(22,(494351/50000)), (246,-1)], (-1439299/500000)⟩,
  ⟨#[(22,(1448953/125000)), (246,-1)], (-174151/62500)⟩,
  ⟨#[(0,(1/7)), (1,(-6/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (245,-1)], (-3003447/7000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (245,-1)], (-2617649/7000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (245,-1)], (-5221809/14000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(21/100)), (245,-1)], (-2589271/7000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(13/40)), (245,-1)], (-510717/1400000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (245,1)], (-2867649/7000000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(1/10)), (245,1)], (-5721809/14000000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(21/100)), (245,1)], (-2839271/7000000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(13/40)), (245,1)], (-560717/1400000)⟩,
  ⟨#[(105,-1), (246,1), (258,-2)], 0⟩]

private def itemsPayload : CompactData.Payload := ⟨285,
    "1c 7 c r 1t 1u 39 4g c 7 c s @8,5 b d 0 4h b d 1 4h 9 d 0 3a 4h 4i -1 d 9 d 3 @8,5 7 d 5 1v 1w 3a 4i @8,3 t @8,7 u @8,7 v @8,6 e w 1x 1y 3b 4k e \
      7 e x @8,7 y @8,7 z @8,5 b f 1 4l 9 f 3 3c 4l 4m -1 f 7 f 6 1z 20 3c 4m @8,3 a @8,7 b @8,7 d @8,7 10 @8,7 11 @8,5 0 0 0 1 0 2 0 3 0 4 0 5 0 6 0 \
      7 0 8 0 9 0 a 0 b 0 c 0 d 0 e 9 g 0 6u 6t 6v -1 -1 9 g 3 @8,5 7 g 12 2v 2w 6u 6v @8,3 13 @8,7 14 @8,5 3 3 1 0 0 9 76 77 3 5 @8,6 0 f 5 1 9 \
      -tro8v 1njchs 2kt5b 2z60w 78 19 1a 2v 2w @c,3 -l1scr tro8w l1scr @2,1 @c,5 @16,4 1 9 78 79"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(22,(548537/200000)), (246,-1)], (-39419/12500)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((548537/200000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.outer)))≤(((-39419/12500) : ℚ) : ℝ)
  push_cast
  have h := RadialPlane.profile_lower (Radial.checked 8) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [LensEnvelope.B]) (P.arc_physical 0)
  change (((14419/12500) : ℚ) : ℝ)+(((548537/200000) : ℚ) : ℝ)*P.arc 0+2≤SupportCapacity.radialT U (P.arc 0) at h
  have far := (Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Ray.rad]
  linarith only [h,far]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(22,(21207/4000)), (246,-1)], (-3082217/1000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((21207/4000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.outer)))≤(((-3082217/1000000) : ℚ) : ℝ)
  push_cast
  have h := RadialPlane.profile_lower (Radial.checked 16) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [LensEnvelope.B]) (P.arc_physical 0)
  change (((1082217/1000000) : ℚ) : ℝ)+(((21207/4000) : ℚ) : ℝ)*P.arc 0+2≤SupportCapacity.radialT U (P.arc 0) at h
  have far := (Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Ray.rad]
  linarith only [h,far]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(22,(3550983/500000)), (246,-1)], (-47058/15625)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((3550983/500000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.outer)))≤(((-47058/15625) : ℚ) : ℝ)
  push_cast
  have h := RadialPlane.profile_lower (Radial.checked 24) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [LensEnvelope.B]) (P.arc_physical 0)
  change (((15808/15625) : ℚ) : ℝ)+(((3550983/500000) : ℚ) : ℝ)*P.arc 0+2≤SupportCapacity.radialT U (P.arc 0) at h
  have far := (Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Ray.rad]
  linarith only [h,far]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(22,(8512043/1000000)), (246,-1)], (-736859/250000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((8512043/1000000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.outer)))≤(((-736859/250000) : ℚ) : ℝ)
  push_cast
  have h := RadialPlane.profile_lower (Radial.checked 32) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [LensEnvelope.B]) (P.arc_physical 0)
  change (((236859/250000) : ℚ) : ℝ)+(((8512043/1000000) : ℚ) : ℝ)*P.arc 0+2≤SupportCapacity.radialT U (P.arc 0) at h
  have far := (Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Ray.rad]
  linarith only [h,far]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(22,(494351/50000)), (246,-1)], (-1439299/500000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((494351/50000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.outer)))≤(((-1439299/500000) : ℚ) : ℝ)
  push_cast
  have h := RadialPlane.profile_lower (Radial.checked 40) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [LensEnvelope.B]) (P.arc_physical 0)
  change (((439299/500000) : ℚ) : ℝ)+(((494351/50000) : ℚ) : ℝ)*P.arc 0+2≤SupportCapacity.radialT U (P.arc 0) at h
  have far := (Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Ray.rad]
  linarith only [h,far]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(22,(1448953/125000)), (246,-1)], (-174151/62500)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((1448953/125000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.outer)))≤(((-174151/62500) : ℚ) : ℝ)
  push_cast
  have h := RadialPlane.profile_lower (Radial.checked 48) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [LensEnvelope.B]) (P.arc_physical 0)
  change (((49151/62500) : ℚ) : ℝ)+(((1448953/125000) : ℚ) : ℝ)*P.arc 0+2≤SupportCapacity.radialT U (P.arc 0) at h
  have far := (Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Ray.rad]
  linarith only [h,far]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(1/7)), (1,(-6/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (245,-1)], (-3003447/7000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((-6/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+((((-1/7) : ℚ) : ℝ)*P.Y 6+((((1/10) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))))≤(((-3003447/7000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 1 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 25 0 .D rfl
  change SupportCapacity.D U (P.arc 0)≤(((53079/500000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block007.t1 H]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (245,-1)], (-2617649/7000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+((((-1/7) : ℚ) : ℝ)*P.Y 6+((-1 : ℚ) : ℝ)*(Ray.phase H (.outer))))))))))))))))≤(((-2617649/7000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 32 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((108193/500000) : ℚ) : ℝ)-((0 : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block007.t2 H]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (245,-1)], (-5221809/14000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+((((-1/7) : ℚ) : ℝ)*P.Y 6+((((1/10) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))))≤(((-5221809/14000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 33 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((218313/1000000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block007.t2 H]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(21/100)), (245,-1)], (-2589271/7000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+((((-1/7) : ℚ) : ℝ)*P.Y 6+((((21/100) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))))≤(((-2589271/7000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 34 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((112247/500000) : ℚ) : ℝ)-(((21/50) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block007.t2 H]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(13/40)), (245,-1)], (-510717/1400000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+((((-1/7) : ℚ) : ℝ)*P.Y 6+((((13/40) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))))≤(((-510717/1400000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 35 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((23469/100000) : ℚ) : ℝ)-(((13/20) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block007.t2 H]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (245,1)], (-2867649/7000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((1 : ℚ) : ℝ)*(Ray.phase H (.outer))))))))))))))))≤(((-2867649/7000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 32 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((108193/500000) : ℚ) : ℝ)-((0 : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block007.t14 H]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(1/10)), (245,1)], (-5721809/14000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((((1/10) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))))≤(((-5721809/14000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 33 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((218313/1000000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block007.t14 H]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(21/100)), (245,1)], (-2839271/7000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((((21/100) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))))≤(((-2839271/7000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 34 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((112247/500000) : ℚ) : ℝ)-(((21/50) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block007.t14 H]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(13/40)), (245,1)], (-560717/1400000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((((13/40) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))))≤(((-560717/1400000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 35 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((23469/100000) : ℚ) : ℝ)-(((13/20) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block007.t14 H]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(105,-1), (246,1), (258,-2)], 0⟩ := by
  rw [Advance.paid_iff]
  change (((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.outer))+((-2 : ℚ) : ℝ)*Faces.chord P 0 9))≤((0 : ℚ) : ℝ)
  push_cast
  have h := radial_triangle (point H (.site 9)) (point H (.site 0))
  have dist := scaled_chord H 9 0
  dsimp only [halfLength] at dist
  rw [Faces.chord_swap P 9 0] at dist
  have lA := ray_length H (.outer)
  dsimp only [Ray.knot] at lA
  have lB := ray_length H (.inner 0)
  rw [show ((.inner 0) : Ray).knot = .site 0 by decide] at lB
  linarith only [h,dist,lA,lB]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked ⟨row_22 H, row_23 H, row_24 H, row_25 H, row_26 H, row_27 H, row_28 H, row_29 H, row_30 H, row_31 H, row_32 H, row_33 H, row_34 H, row_35 H, row_36 H, row_44 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block096
