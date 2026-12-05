module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block006
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block006
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block007

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block014

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block006.entry ++
  (List.finRange 12).map Scalars.Block007.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block006.checked j
  · rw [← hj]; exact Scalars.Block007.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(22,(548537/200000)), (246,-1)], (-39419/12500)⟩,
  ⟨#[(22,(21207/4000)), (246,-1)], (-3082217/1000000)⟩,
  ⟨#[(22,(3550983/500000)), (246,-1)], (-47058/15625)⟩,
  ⟨#[(0,(1/6)), (1,(-5/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(1/10)), (245,-1)], (-1090763/3000000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(1/10)), (245,-1)], (-1845061/6000000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(21/100)), (245,-1)], (-913259/3000000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(13/40)), (245,-1)], (-179593/600000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(1/10)), (245,1)], (-2845061/6000000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(21/100)), (245,1)], (-1413259/3000000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(13/40)), (245,1)], (-279593/600000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (14,-1), (22,(1/10)), (245,1)], (-1590763/3000000)⟩,
  ⟨#[(107,-1), (246,1), (258,-2)], 0⟩,
  ⟨#[(24,1), (26,1), (28,1), (30,1), (124,1), (259,1)], 2⟩,
  ⟨#[(32,1), (42,1), (126,1), (134,1), (261,1), (263,1)], 2⟩]

private def itemsPayload : CompactData.Payload := ⟨275,
    "16 7 f a 21 22 3e 4m f 7 f b @8,5 0 0 0 1 0 2 0 3 0 4 0 5 0 6 0 7 0 8 0 9 0 a 7 g c 2x 2y 6u 6v -1 7 g d @8,5 8 g c 0 @9,3 6t -1 @a,3 e @a,9 d \
      @a,9 f @a,7 3 4 1 0 0 9 76 77 3 5 @8,7 6 @8,6 0 b 5 1 9 -l1scr tro8w l1scr @2,1 78 1b 1c 2x 2y @c,3 -2kt5b 2z60w tro8v 1njchs @c,5 3 2 1 0 1 9 \
      78 79 3 3 @8,7 4 @8,6 5 7 @10,3 -tro8v @10,1 7a 1z 20 @1c,3 7 @1o,3 @2,2 @c,8 @m,2 @q,2 @c,5 3 3 1 7 7 9 7a 7b 3 4 @8,7 6 @8,6 a 0 1 2 o w q a 0 \
      2 8 q 3i 3g a 0 6 7 s 16 u @7,3 8 s 3q @e,3 7 9 u 7b 77 @z,3 9 o 79 77 0 c 0 d"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(22,(548537/200000)), (246,-1)], (-39419/12500)⟩ := by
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

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(22,(21207/4000)), (246,-1)], (-3082217/1000000)⟩ := by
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

private theorem row_4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(22,(3550983/500000)), (246,-1)], (-47058/15625)⟩ := by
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

private theorem row_5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(1/6)), (1,(-5/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(1/10)), (245,-1)], (-1090763/3000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((-5/6) : ℚ) : ℝ)*P.Y 0+((((-5/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+((((-1/6) : ℚ) : ℝ)*P.Y 5+((((1/10) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))≤(((-1090763/3000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 1 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 25 0 .D rfl
  change SupportCapacity.D U (P.arc 0)≤(((53079/500000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block000.t1 H]

private theorem row_6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(1/10)), (245,-1)], (-1845061/6000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((-5/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+((((-1/6) : ℚ) : ℝ)*P.Y 5+((((1/10) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))≤(((-1845061/6000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 33 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((218313/1000000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block000.t2 H]

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(21/100)), (245,-1)], (-913259/3000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((-5/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+((((-1/6) : ℚ) : ℝ)*P.Y 5+((((21/100) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))≤(((-913259/3000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 34 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((112247/500000) : ℚ) : ℝ)-(((21/50) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block000.t2 H]

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(13/40)), (245,-1)], (-179593/600000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((-5/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+((((-1/6) : ℚ) : ℝ)*P.Y 5+((((13/40) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))≤(((-179593/600000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 35 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((23469/100000) : ℚ) : ℝ)-(((13/20) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block000.t2 H]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(1/10)), (245,1)], (-2845061/6000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+((((-5/6) : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+((((1/10) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))))≤(((-2845061/6000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 33 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((218313/1000000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block000.t14 H]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(21/100)), (245,1)], (-1413259/3000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+((((-5/6) : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+((((21/100) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))))≤(((-1413259/3000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 34 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((112247/500000) : ℚ) : ℝ)-(((21/50) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block000.t14 H]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(13/40)), (245,1)], (-279593/600000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+((((-5/6) : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+((((13/40) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Ray.phase H (.outer)))))))))))))))))≤(((-279593/600000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 35 0 .G rfl
  change SupportCapacity.G U (P.arc 0)≤(((23469/100000) : ℚ) : ℝ)-(((13/20) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block000.t14 H]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (14,-1), (22,(1/10)), (245,1)], (-1590763/3000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Owner.arc_eq H (by decide)).symm
  rw [Advance.paid_iff]
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+((((-5/6) : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((((1/10) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Ray.phase H (.outer))))))))))))))))))≤(((-1590763/3000000) : ℚ) : ℝ)
  push_cast
  have raw := Owner.calibrated H (by decide) 15 (by decide)
  norm_num [Owner.wrap, Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 25 0 .D rfl
  change SupportCapacity.D U (P.arc 0)≤(((53079/500000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Ray.phase]
  linarith only [h,cap,Frame.Block000.t15 H]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(107,-1), (246,1), (258,-2)], 0⟩ := by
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

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(24,1), (26,1), (28,1), (30,1), (124,1), (259,1)], 2⟩ := by
  have key : P.row=17 := H.core
  have mark : P.repeats={0} := H.marked
  rw [Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*Faces.angle P 0 1+(((1 : ℚ) : ℝ)*Faces.angle P 0 2+(((1 : ℚ) : ℝ)*Faces.angle P 0 6+(((1 : ℚ) : ℝ)*Faces.angle P 0 7+(((1 : ℚ) : ℝ)*Faces.angle P 0 8+((1 : ℚ) : ℝ)*Faces.angle P 0 9)))))≤((2 : ℚ) : ℝ)
  push_cast
  have h := (Faces.row17 P key mark).2.spokes
  simp only [Fin.sum_univ_six] at h
  rw [show Faces.corner17 0 = (1 : Fin 10) by decide, show Faces.corner17 1 = (2 : Fin 10) by decide, show Faces.corner17 2 = (8 : Fin 10) by decide, show Faces.corner17 3 = (6 : Fin 10) by decide, show Faces.corner17 4 = (7 : Fin 10) by decide, show Faces.corner17 5 = (9 : Fin 10) by decide] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(32,1), (42,1), (126,1), (134,1), (261,1), (263,1)], 2⟩ := by
  have key : P.row=17 := H.core
  have mark : P.repeats={0} := H.marked
  rw [Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*Faces.angle P 1 2+(((1 : ℚ) : ℝ)*Faces.angle P 6 7+(((1 : ℚ) : ℝ)*Faces.angle P 2 8+(((1 : ℚ) : ℝ)*Faces.angle P 6 8+(((1 : ℚ) : ℝ)*Faces.angle P 1 9+((1 : ℚ) : ℝ)*Faces.angle P 7 9)))))≤((2 : ℚ) : ℝ)
  push_cast
  have h := (Faces.row17 P key mark).2.rim
  simp only [Fin.sum_univ_six] at h
  rw [show Faces.corner17 (finRotate 6 0) = (2 : Fin 10) by decide, show Faces.corner17 (finRotate 6 1) = (8 : Fin 10) by decide, show Faces.corner17 (finRotate 6 2) = (6 : Fin 10) by decide, show Faces.corner17 (finRotate 6 3) = (7 : Fin 10) by decide, show Faces.corner17 (finRotate 6 4) = (9 : Fin 10) by decide, show Faces.corner17 (finRotate 6 5) = (1 : Fin 10) by decide, show Faces.corner17 0 = (1 : Fin 10) by decide, show Faces.corner17 1 = (2 : Fin 10) by decide, show Faces.corner17 2 = (8 : Fin 10) by decide, show Faces.corner17 3 = (6 : Fin 10) by decide, show Faces.corner17 4 = (7 : Fin 10) by decide, show Faces.corner17 5 = (9 : Fin 10) by decide] at h
  rw [Faces.angle_swap P 8 6] at h
  rw [Faces.angle_swap P 9 1] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked ⟨row_2 H, row_3 H, row_4 H, row_5 H, row_6 H, row_7 H, row_8 H, row_9 H, row_10 H, row_11 H, row_12 H, row_22 H, row_40 H, row_41 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block014
