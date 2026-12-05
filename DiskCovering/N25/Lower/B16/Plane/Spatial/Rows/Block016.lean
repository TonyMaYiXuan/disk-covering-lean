module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block001
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block009

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block016

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block007.entry ++
  (List.finRange 12).map Scalars.Block008.entry ++
  (List.finRange 12).map Scalars.Block009.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block007.checked j
  · rw [← hj]; exact Scalars.Block008.checked j
  · rw [← hj]; exact Scalars.Block009.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(22,(21207/4000)), (266,-1)], (-3082217/1000000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(21/100)), (265,-1)], (-913259/3000000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(21/100)), (265,1)], (-1413259/3000000)⟩,
  ⟨#[(107,-1), (266,1), (278,-2)], 0⟩]

private def itemsPayload : CompactData.Payload := ⟨380,
    "1c 1 6 0 17 0 c l 3b 1 6 1 k 0 b k @8,4 s @8,4 2 6 14 0 l 3c 8 d a 1 1x 1y 3c 0 t d 1 7 1 1a 0 d l 3d 5 0 8 1njchr 1njchs 0 3f 17 18 23 24 3 2 0 \
      1 0 8 3f 3g 5 2 8 yo5v 3pyj4 sr5nn tro8w 3h 1f 1g 23 24 5 6 @c,3 -sr5nn @c,1 3p 1v 1w 23 24 a 0 2 8 q 3i 3g a 0 6 8 s 3q 3g 3 9 0 0 0 1 n o 3 l \
      @8,3 2 p q 3 m @8,7 l 0 2 0 6 r s @g,3 @8,6 9 @8,3 7 t u 3 a @8,7 e 0 1 2 8 3h 3i @8,3 3 6 8 3p 3q 7 2 b 1b 1c 31 4g 2 7 2 c @8,6 3 d 1d 1e 32 \
      4i 3 7 3 e @8,6 4 f 1f 1g 33 4k 4 7 4 g @8,6 6 h 1j 1k 35 4o 6 7 6 i @8,6 9 j 1p 1q 38 4u 9 7 9 k @8,6 a l 1r 1s 39 4w a 7 a m @8,6 c n 1v 1w 3b \
      50 c 7 c o @8,6 e p 1z 20 3d 54 e 7 e q @8,5 @5i,4 0 2 7 g r 2x 2y 7e 7f -1 7 g s @8,5 8 g r 0 @9,3 7d -1 -1 3 6 1 0 0 9 7q 7r 0 3 5 1 9 -l1scr \
      tro8w l1scr @2,1 7s 1b 1c 2x 2y 3 4 1 0 1 9 7s 7t 5 7 @k,3 @2,2 7u 1z 20 2x 2y"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .seventeen Frame.Block001.before Frame.Block001.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 284))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block001.cols Frame.Block001.before Frame.Block001.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(22,(21207/4000)), (266,-1)], (-3082217/1000000)⟩ := by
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

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(21/100)), (265,-1)], (-913259/3000000)⟩ := by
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
  linarith only [h,cap,Frame.Block001.t2 H]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(21/100)), (265,1)], (-1413259/3000000)⟩ := by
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
  linarith only [h,cap,Frame.Block001.t14 H]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(107,-1), (266,1), (278,-2)], 0⟩ := by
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
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Replay.pays (coordinates H Frame.Block001.cols) data := by
  exact Cert.soundWithManual H Frame.Block001.cols Frame.Block001.before Frame.Block001.other
    sectors itemsPayload manualRows prior (Frame.Block001.other_actual H prior)
    sectors_checked items_checked ⟨row_37 H, row_38 H, row_39 H, row_44 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block016
