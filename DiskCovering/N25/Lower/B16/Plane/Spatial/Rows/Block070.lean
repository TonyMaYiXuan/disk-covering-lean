module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block033
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block034
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block037
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block038
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block700
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block033
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block034
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block037
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block038
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block700

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block070

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block033.entry ++
  (List.finRange 12).map Scalars.Block034.entry ++
  (List.finRange 12).map Scalars.Block037.entry ++
  (List.finRange 12).map Scalars.Block038.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block033.checked j
  · rw [← hj]; exact Scalars.Block034.checked j
  · rw [← hj]; exact Scalars.Block037.checked j
  · rw [← hj]; exact Scalars.Block038.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(50,(1617619/6250000)), (51,(48296291/50000000)), (112,(-451070349133220328162201036442485136793780084982030600263669082199203591091614195183777467411600776244093792462129628400313/390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(8898859/12500000))], (1/3125000)⟩,
  ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (112,(205541883148703510927869628644073458677186429134026976605918701143197654566648308617008705464281184604592471153017528026651/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(-195543851/50000000))], (1/3125000)⟩,
  ⟨#[(50,(-35355339/50000000)), (51,(35355339/50000000)), (112,(1371330969162308023691308030495957998946940382531785812408879536133587529693850017904643545600474767886224499298408648507931/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(-20201613/4000000))], (1/3125000)⟩,
  ⟨#[(50,(14770929/100000000)), (51,(49451541/50000000)), (112,(-10000000124521500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(1/100000000))], (1/3125000)⟩]

private def itemsPayload : CompactData.Payload := ⟨337,
    "1c b 1 1 4e 9 1 3 31 4e 4f h 1 9 1 2 @8,5 7 1 7 18 19 31 4f @8,3 q @8,7 8 @8,7 r @8,7 s @8,6 2 t 1a 1b 32 4h 2 7 2 u @8,5 b 3 0 4i 9 3 0 33 4i 4j \
      j 3 9 3 1 @8,5 7 3 v 1c 1d 33 4j @8,3 w @8,7 c @8,7 d @8,7 x @8,7 y @8,5 b 4 0 4k 9 4 0 34 4k 4l k 4 9 4 1 @8,5 7 4 z 1e 1f 34 4l @8,3 10 @8,7 \
      11 @8,7 12 @8,7 13 @8,5 0 0 7 4 f @i,7 g @8,7 14 @q,6 1 7 4 h @a,6 2 7 4 15 @a,6 3 b 5 0 4m b 5 1 4m 9 5 1 35 4m 4n l 5 9 5 2 @8,5 7 5 i 1g 1h \
      35 4n @8,3 j @8,7 16 @8,7 k @8,7 l @8,7 17 @8,5 b 6 1 4o 9 6 3 36 4o 4p m 6"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(1617619/6250000)), (51,(48296291/50000000)), (112,(-451070349133220328162201036442485136793780084982030600263669082199203591091614195183777467411600776244093792462129628400313/390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(8898859/12500000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-451070349133220328162201036442485136793780084982030600263669082199203591091614195183777467411600776244093792462129628400313/390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+(((8898859/12500000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 4))*(Ray.phase H (.inner 4))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block005.phase4 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 4))∈Set.Icc (217/1000) (23581/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block700.entry 1) (H:=H) (.inner 4) (Scalars.Block700.checked 1) (by rw [show (Scalars.Block700.entry 1).cert.lower = ((217/1000) : ℚ) by rfl, show (Scalars.Block700.entry 1).cert.upper = ((23581/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 4) : Ray).knot = (.site 2) by decide] at h
  rw [show (Scalars.Block700.entry 1).x = ((1617619/6250000) : ℚ) by rfl, show (Scalars.Block700.entry 1).y = ((48296291/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 1).intercept = ((451070349133220328162201036442485136793780084982030600263669082199203591091614195183777467411600776244093792462129628400313/390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 1).slope = ((-8898859/12500000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (112,(205541883148703510927869628644073458677186429134026976605918701143197654566648308617008705464281184604592471153017528026651/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(-195543851/50000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((205541883148703510927869628644073458677186429134026976605918701143197654566648308617008705464281184604592471153017528026651/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+(((-195543851/50000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 4))*(Ray.phase H (.inner 4))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block005.phase4 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 4))∈Set.Icc (217/1000) (23581/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block700.entry 2) (H:=H) (.inner 4) (Scalars.Block700.checked 2) (by rw [show (Scalars.Block700.entry 2).cert.lower = ((217/1000) : ℚ) by rfl, show (Scalars.Block700.entry 2).cert.upper = ((23581/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 4) : Ray).knot = (.site 2) by decide] at h
  rw [show (Scalars.Block700.entry 2).x = ((-49999999/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 2).y = ((4330127/5000000) : ℚ) by rfl, show (Scalars.Block700.entry 2).intercept = ((-205541883148703510927869628644073458677186429134026976605918701143197654566648308617008705464281184604592471153017528026651/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 2).slope = ((195543851/50000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(-35355339/50000000)), (51,(35355339/50000000)), (112,(1371330969162308023691308030495957998946940382531785812408879536133587529693850017904643545600474767886224499298408648507931/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(-20201613/4000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1371330969162308023691308030495957998946940382531785812408879536133587529693850017904643545600474767886224499298408648507931/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+(((-20201613/4000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 4))*(Ray.phase H (.inner 4))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block005.phase4 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 4))∈Set.Icc (217/1000) (23581/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block700.entry 3) (H:=H) (.inner 4) (Scalars.Block700.checked 3) (by rw [show (Scalars.Block700.entry 3).cert.lower = ((217/1000) : ℚ) by rfl, show (Scalars.Block700.entry 3).cert.upper = ((23581/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 4) : Ray).knot = (.site 2) by decide] at h
  rw [show (Scalars.Block700.entry 3).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 3).y = ((35355339/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 3).intercept = ((-1371330969162308023691308030495957998946940382531785812408879536133587529693850017904643545600474767886224499298408648507931/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 3).slope = ((20201613/4000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(14770929/100000000)), (51,(49451541/50000000)), (112,(-10000000124521500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(1/100000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((14770929/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((49451541/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-10000000124521500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+(((1/100000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 4))*(Ray.phase H (.inner 4))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block005.phase4 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 4))∈Set.Icc (217/1000) (23581/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block700.entry 4) (H:=H) (.inner 4) (Scalars.Block700.checked 4) (by rw [show (Scalars.Block700.entry 4).cert.lower = ((217/1000) : ℚ) by rfl, show (Scalars.Block700.entry 4).cert.upper = ((23581/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 4) : Ray).knot = (.site 2) by decide] at h
  rw [show (Scalars.Block700.entry 4).x = ((14770929/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 4).y = ((49451541/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 4).intercept = ((10000000124521500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 4).slope = ((-1/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked ⟨row_27 H prior, row_31 H prior, row_33 H prior, row_35 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block070
