module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block064
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block071
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block072
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block701
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block064
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block071
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block072
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block701

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block135

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block064.entry ++
  (List.finRange 12).map Scalars.Block071.entry ++
  (List.finRange 12).map Scalars.Block072.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block064.checked j
  · rw [← hj]; exact Scalars.Block071.checked j
  · rw [← hj]; exact Scalars.Block072.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(71,(6175559/20000000)), (72,(19022683/20000000)), (120,(59692773521870635556779307656037063492762053654349146037737611355028192816124409769334708204426793253491865884025232781087727/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (184,(-62831853/10000000))], (1/3125000)⟩,
  ⟨#[(22,(548537/200000)), (264,-1)], (-39419/12500)⟩,
  ⟨#[(22,(21207/4000)), (264,-1)], (-3082217/1000000)⟩,
  ⟨#[(22,(3550983/500000)), (264,-1)], (-47058/15625)⟩,
  ⟨#[(22,(8512043/1000000)), (264,-1)], (-736859/250000)⟩,
  ⟨#[(22,(494351/50000)), (264,-1)], (-1439299/500000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (263,-1)], (-5221809/14000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(21/100)), (263,-1)], (-2589271/7000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(13/40)), (263,-1)], (-510717/1400000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(1/10)), (263,1)], (-5721809/14000000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(21/100)), (263,1)], (-2839271/7000000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(13/40)), (263,1)], (-560717/1400000)⟩,
  ⟨#[(105,-1), (264,1), (276,-2)], 0⟩,
  ⟨#[(24,1), (26,1), (28,1), (122,1), (277,1)], (3/2)⟩]

private def itemsPayload : CompactData.Payload := ⟨323,
    "1c 9 e 2 3b 51 52 u e 7 e f 1x 1y 3b 52 @8,3 g @8,7 h @8,7 i @8,5 b f 1 53 9 f 3 3c 53 54 v f 9 f 2 @8,5 7 f j 1z 20 3c 54 @8,3 k @8,7 l @8,7 5 \
      @8,7 6 @8,7 7 @8,7 m @8,7 n @8,5 0 0 7 f o @i,7 p @i,6 1 0 2 0 3 0 4 0 5 0 6 0 7 0 8 0 9 0 a 0 b 9 g 0 7c 7b 7d -1 -1 7 g q 2v 2w 7c 7d @8,3 r \
      @8,7 s @8,5 8 g t 0 @9,3 7b -1 @a,3 q @a,9 u @a,9 v @a,7 3 3 1 0 0 9 7o 7p 3 4 @8,6 0 c 5 1 9 -l1scr tro8w l1scr @2,1 7q 19 1a 2v 2w @c,3 -2kt5b \
      2z60w tro8v 1njchs @c,5 @y,4 1 9 7q 7r a 0 2 8 q 3g 3e a @d,3 o 7r 7p 0 d 6 0 0 0 2 @1c,2 @2,2 8 h f h p 15 16 1d 1e 23 24"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(71,(6175559/20000000)), (72,(19022683/20000000)), (120,(59692773521870635556779307656037063492762053654349146037737611355028192816124409769334708204426793253491865884025232781087727/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (184,(-62831853/10000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((6175559/20000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).1+((((19022683/20000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).2+((((59692773521870635556779307656037063492762053654349146037737611355028192816124409769334708204426793253491865884025232781087727/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 15))+(((-62831853/10000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 15))*(Ray.phase H (.inner 15))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase15 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 15))∈Set.Icc (23751/25000) (98137/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block701.entry 5) (H:=H) (.inner 15) (Scalars.Block701.checked 5) (by rw [show (Scalars.Block701.entry 5).cert.lower = ((23751/25000) : ℚ) by rfl, show (Scalars.Block701.entry 5).cert.upper = ((98137/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 15) : Ray).knot = (.witness (.outer 7)) by decide] at h
  rw [show (Scalars.Block701.entry 5).x = ((6175559/20000000) : ℚ) by rfl, show (Scalars.Block701.entry 5).y = ((19022683/20000000) : ℚ) by rfl, show (Scalars.Block701.entry 5).intercept = ((-59692773521870635556779307656037063492762053654349146037737611355028192816124409769334708204426793253491865884025232781087727/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 5).slope = ((62831853/10000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(22,(548537/200000)), (264,-1)], (-39419/12500)⟩ := by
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

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(22,(21207/4000)), (264,-1)], (-3082217/1000000)⟩ := by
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

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(22,(3550983/500000)), (264,-1)], (-47058/15625)⟩ := by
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

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(22,(8512043/1000000)), (264,-1)], (-736859/250000)⟩ := by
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

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(22,(494351/50000)), (264,-1)], (-1439299/500000)⟩ := by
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

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (263,-1)], (-5221809/14000000)⟩ := by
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
  linarith only [h,cap,Frame.Block009.t2 H]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(21/100)), (263,-1)], (-2589271/7000000)⟩ := by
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
  linarith only [h,cap,Frame.Block009.t2 H]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(13/40)), (263,-1)], (-510717/1400000)⟩ := by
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
  linarith only [h,cap,Frame.Block009.t2 H]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(1/10)), (263,1)], (-5721809/14000000)⟩ := by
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
  linarith only [h,cap,Frame.Block009.t14 H]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(21/100)), (263,1)], (-2839271/7000000)⟩ := by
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
  linarith only [h,cap,Frame.Block009.t14 H]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(13/40)), (263,1)], (-560717/1400000)⟩ := by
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
  linarith only [h,cap,Frame.Block009.t14 H]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(105,-1), (264,1), (276,-2)], 0⟩ := by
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

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(24,1), (26,1), (28,1), (122,1), (277,1)], (3/2)⟩ := by
  have key : P.row=20 := H.core
  have mark : P.repeats={0} := H.marked
  rw [Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*Faces.angle P 0 1+(((1 : ℚ) : ℝ)*Faces.angle P 0 2+(((1 : ℚ) : ℝ)*Faces.angle P 0 7+(((1 : ℚ) : ℝ)*Faces.angle P 0 8+((1 : ℚ) : ℝ)*Faces.angle P 0 9))))≤(((3/2) : ℚ) : ℝ)
  push_cast
  have h := ((Faces.row20 P key).2 mark).spokes
  simp only [Fin.sum_univ_five] at h
  rw [show Faces.corner20 0 = (1 : Fin 10) by decide, show Faces.corner20 1 = (2 : Fin 10) by decide, show Faces.corner20 2 = (8 : Fin 10) by decide, show Faces.corner20 3 = (7 : Fin 10) by decide, show Faces.corner20 4 = (9 : Fin 10) by decide] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked ⟨row_16 H prior, row_19 H, row_20 H, row_21 H, row_22 H, row_23 H, row_24 H, row_25 H, row_26 H, row_27 H, row_28 H, row_29 H, row_40 H, row_46 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block135
