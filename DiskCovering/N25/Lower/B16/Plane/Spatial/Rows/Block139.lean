module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block010
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block073
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block074
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block701
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block010
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block073
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block074
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block701

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block139

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block073.entry ++
  (List.finRange 5).map Scalars.Block074.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block073.checked j
  · rw [← hj]; exact Scalars.Block074.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(41,(49590631/50000000)), (42,(2554033/20000000)), (105,(-5000000053042000000000000000000000000000000000001557868094568925128300648892537196500442164840280002612816890078823518627363/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (154,(1/100000000))], (1/3125000)⟩,
  ⟨#[(22,(21207/4000)), (264,-1)], (-3082217/1000000)⟩,
  ⟨#[(0,(-2689227/3500000)), (1,(-2689227/3500000)), (2,(-2689227/3500000)), (3,(-2689227/3500000)), (4,(-2689227/1750000)), (5,(-2689227/1750000)), (6,(-8067681/3500000)), (7,(-8067681/3500000)), (8,(-2689227/875000)), (9,(-2689227/875000)), (10,(-2689227/700000)), (11,(-2689227/700000)), (12,(-8067681/1750000)), (13,(-8067681/1750000)), (14,(-2689227/500000)), (120,-1), (263,(2689227/500000)), (264,1)], (-1942931/1120000)⟩,
  ⟨#[(0,(-7740109/7000000)), (1,(-7740109/7000000)), (2,(-7740109/7000000)), (3,(-7740109/7000000)), (4,(-7740109/3500000)), (5,(-7740109/3500000)), (6,(-23220327/7000000)), (7,(-23220327/7000000)), (8,(-7740109/1750000)), (9,(-7740109/1750000)), (10,(-7740109/1400000)), (11,(-7740109/1400000)), (12,(-23220327/3500000)), (13,(-23220327/3500000)), (14,(-7740109/1000000)), (120,-1), (263,(7740109/1000000)), (264,1)], (-162842721/56000000)⟩]

private def itemsPayload : CompactData.Payload := ⟨409,
    "16 2 5 w 0 k 38 8 b 1 1 1r 1s 38 0 r b 1 6 0 11 0 c l 39 1 6 1 t 0 b k 39 8 c 2 1 1t 1u 39 0 s c 2 6 w 0 l 3a 8 d 3 1 1v 1w 3a 0 t d 1 7 1 11 0 d \
      l 3b 8 e 4 1 1x 1y 3b 0 u e 8 e 5 @a,8 f 6 1 1z 20 3c 0 -1 f 8 f 7 @a,7 5 4 8 -1njchr 1njchs 0 3j 1l 1m 21 22 5 5 8 -l1scr tro8w @2,2 3l 1p 1q \
      @c,3 6 8 0 @o,2 3n 1t 1u 21 22 a 4 5 8 10 3m 3k a @j,3 12 3o 3m 3 c 0 5 4 5 z 10 @8,3 6 5 6 11 12 3 g 0 4 4 8 3j 3k 3 i 0 5 5 8 3l 3m @g,3 6 6 8 \
      3n 3o 0 0 7 4 8 1d 1e 31 0 4 7 6 9 1h 1i 33 0 6 7 8 a 1l 1m 35 0 8 7 9 b 1n 1o 36 0 9 7 a c 1p 1q 37 0 a 7 b d @6d,4 b 7 c e @5v,4 c 0 1 0 2 0 3 \
      8 g f 0 2v 2w 7c 7b -1 -1 8 g g @a,7 5 1 9 @4f,2 l1scr @2,1 7q 19 1a 2v 2w 6 @3b,4 0 1njchr @4j,1 8 h f h @5a,5 2b 2c 6 0 7 6 7 -ms81j @i,1 \
      1j0701 @2,1 3 5 4 5 13 1t 1u 1x 1y 2h 2i 6 1 0 @1h,4 @2,2 j 51 50 51 @1l,5 17 18 6 1 4 4 5 -1j0701 @12,1 @16,2 @14,4 z 1l 1m 1p 1q 1n 1o 6 1 5 5 \
      6 @i,2 @m,2 @k,4 11 1p 1q 1t 1u 1r 1s 6 1 7 7 @2q,3 0 l t k t r 1x 1y 15 16 1z 20"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block010.before Frame.Block010.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block010.cols Frame.Block010.before Frame.Block010.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(41,(49590631/50000000)), (42,(2554033/20000000)), (105,(-5000000053042000000000000000000000000000000000001557868094568925128300648892537196500442164840280002612816890078823518627363/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (154,(1/100000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((49590631/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((2554033/20000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-5000000053042000000000000000000000000000000000001557868094568925128300648892537196500442164840280002612816890078823518627363/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((1/100000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 0))*(Ray.phase H (.inner 0))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block010.phase0 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 0))∈Set.Icc (3/20000) (4061/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block701.entry 6) (H:=H) (.inner 0) (Scalars.Block701.checked 6) (by rw [show (Scalars.Block701.entry 6).cert.lower = ((3/20000) : ℚ) by rfl, show (Scalars.Block701.entry 6).cert.upper = ((4061/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  rw [show (Scalars.Block701.entry 6).x = ((49590631/50000000) : ℚ) by rfl, show (Scalars.Block701.entry 6).y = ((2554033/20000000) : ℚ) by rfl, show (Scalars.Block701.entry 6).intercept = ((5000000053042000000000000000000000000000000000001557868094568925128300648892537196500442164840280002612816890078823518627363/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 6).slope = ((-1/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(22,(21207/4000)), (264,-1)], (-3082217/1000000)⟩ := by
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

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(-2689227/3500000)), (1,(-2689227/3500000)), (2,(-2689227/3500000)), (3,(-2689227/3500000)), (4,(-2689227/1750000)), (5,(-2689227/1750000)), (6,(-8067681/3500000)), (7,(-8067681/3500000)), (8,(-2689227/875000)), (9,(-2689227/875000)), (10,(-2689227/700000)), (11,(-2689227/700000)), (12,(-8067681/1750000)), (13,(-8067681/1750000)), (14,(-2689227/500000)), (120,-1), (263,(2689227/500000)), (264,1)], (-1942931/1120000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-2689227/3500000) : ℚ) : ℝ)*P.X 0+((((-2689227/3500000) : ℚ) : ℝ)*P.Y 0+((((-2689227/3500000) : ℚ) : ℝ)*P.X 1+((((-2689227/3500000) : ℚ) : ℝ)*P.Y 1+((((-2689227/1750000) : ℚ) : ℝ)*P.X 2+((((-2689227/1750000) : ℚ) : ℝ)*P.Y 2+((((-8067681/3500000) : ℚ) : ℝ)*P.X 3+((((-8067681/3500000) : ℚ) : ℝ)*P.Y 3+((((-2689227/875000) : ℚ) : ℝ)*P.X 4+((((-2689227/875000) : ℚ) : ℝ)*P.Y 4+((((-2689227/700000) : ℚ) : ℝ)*P.X 5+((((-2689227/700000) : ℚ) : ℝ)*P.Y 5+((((-8067681/1750000) : ℚ) : ℝ)*P.X 6+((((-8067681/1750000) : ℚ) : ℝ)*P.Y 6+((((-2689227/500000) : ℚ) : ℝ)*P.X 7+(((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 15))+((((2689227/500000) : ℚ) : ℝ)*(Ray.phase H (.outer))+((1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.outer)))))))))))))))))))≤(((-1942931/1120000) : ℚ) : ℝ)
  push_cast
  norm_num [Ray.rad, Ray.phase]
  linarith only [OwnerLens.first H (by decide),Frame.Block010.t15 H]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(-7740109/7000000)), (1,(-7740109/7000000)), (2,(-7740109/7000000)), (3,(-7740109/7000000)), (4,(-7740109/3500000)), (5,(-7740109/3500000)), (6,(-23220327/7000000)), (7,(-23220327/7000000)), (8,(-7740109/1750000)), (9,(-7740109/1750000)), (10,(-7740109/1400000)), (11,(-7740109/1400000)), (12,(-23220327/3500000)), (13,(-23220327/3500000)), (14,(-7740109/1000000)), (120,-1), (263,(7740109/1000000)), (264,1)], (-162842721/56000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-7740109/7000000) : ℚ) : ℝ)*P.X 0+((((-7740109/7000000) : ℚ) : ℝ)*P.Y 0+((((-7740109/7000000) : ℚ) : ℝ)*P.X 1+((((-7740109/7000000) : ℚ) : ℝ)*P.Y 1+((((-7740109/3500000) : ℚ) : ℝ)*P.X 2+((((-7740109/3500000) : ℚ) : ℝ)*P.Y 2+((((-23220327/7000000) : ℚ) : ℝ)*P.X 3+((((-23220327/7000000) : ℚ) : ℝ)*P.Y 3+((((-7740109/1750000) : ℚ) : ℝ)*P.X 4+((((-7740109/1750000) : ℚ) : ℝ)*P.Y 4+((((-7740109/1400000) : ℚ) : ℝ)*P.X 5+((((-7740109/1400000) : ℚ) : ℝ)*P.Y 5+((((-23220327/3500000) : ℚ) : ℝ)*P.X 6+((((-23220327/3500000) : ℚ) : ℝ)*P.Y 6+((((-7740109/1000000) : ℚ) : ℝ)*P.X 7+(((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 15))+((((7740109/1000000) : ℚ) : ℝ)*(Ray.phase H (.outer))+((1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.outer)))))))))))))))))))≤(((-162842721/56000000) : ℚ) : ℝ)
  push_cast
  norm_num [Ray.rad, Ray.phase]
  linarith only [OwnerLens.second H (by decide),Frame.Block010.t15 H]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Replay.pays (coordinates H Frame.Block010.cols) data := by
  exact Cert.soundWithManual H Frame.Block010.cols Frame.Block010.before Frame.Block010.other
    sectors itemsPayload manualRows prior (Frame.Block010.other_actual H prior)
    sectors_checked items_checked ⟨row_22 H prior, row_30 H, row_31 H, row_32 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block139
