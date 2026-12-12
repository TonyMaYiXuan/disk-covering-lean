module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block006
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block006
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007

@[expose] public section

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block070
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block033.entry ++
  (List.finRange 12).map Scalars.Block034.entry ++
  (List.finRange 12).map Scalars.Block037.entry ++
  (List.finRange 12).map Scalars.Block038.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block033.checked j
  · rw [← hj]; exact Scalars.Block034.checked j
  · rw [← hj]; exact Scalars.Block037.checked j
  · rw [← hj]; exact Scalars.Block038.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(50,(1617619/6250000)), (51,(48296291/50000000)), (112,(-451070349133220328162201036442485136793780084982030600263669082199203591091614195183777467411600776244093792462129628400313/390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(8898859/12500000))], (1/3125000)⟩,
  ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (112,(205541883148703510927869628644073458677186429134026976605918701143197654566648308617008705464281184604592471153017528026651/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(-195543851/50000000))], (1/3125000)⟩,
  ⟨#[(50,(-35355339/50000000)), (51,(35355339/50000000)), (112,(1371330969162308023691308030495957998946940382531785812408879536133587529693850017904643545600474767886224499298408648507931/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(-20201613/4000000))], (1/3125000)⟩,
  ⟨#[(50,(14770929/100000000)), (51,(49451541/50000000)), (112,(-10000000124521500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(1/100000000))], (1/3125000)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨337, r"00C1&0s#Wi1@cBIGeZam0]_ELwSfQt-#BpB@ImC8c$E:-M_[3IZ[y1/5C;Pj5[a6@d&&UrJLXUa.J~#]Lw9_V,;aWuhW3mB@,[tT:N[bu+-1y+[+p1p=BB?&A?[4/#Gnq~;?1v_4&f:Q0PZ57NkU6TygVe8B]eOi0PZA_Ml&admhk+_.RSp:;oyx*4(2KV0Pb;2?(TM?+%kZRWzbXsI!@=0.mdq^086CF)GW2SO/8PbynZZ^WpzEK1G(&#47HvZJ:&YF/Y#::;xLU$2Xx8+fIF?G7z4V:RYi;0i@7/Y8e3G@"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(1617619/6250000)), (51,(48296291/50000000)), (112,(-451070349133220328162201036442485136793780084982030600263669082199203591091614195183777467411600776244093792462129628400313/390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(8898859/12500000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-451070349133220328162201036442485136793780084982030600263669082199203591091614195183777467411600776244093792462129628400313/390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+(((8898859/12500000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 4))*(Contraction.Ray.phase H (.inner 4))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block005.phase4 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 4))∈Set.Icc (217/1000) (23581/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block700.entry 1) (H:=H) (.inner 4) (Scalars.Block700.checked 1) (by rw [show (Scalars.Block700.entry 1).cert.lower = ((217/1000) : ℚ) by rfl, show (Scalars.Block700.entry 1).cert.upper = ((23581/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 4) : Ray).knot = (.site 2) by decide] at h
  rw [show (Scalars.Block700.entry 1).x = ((1617619/6250000) : ℚ) by rfl, show (Scalars.Block700.entry 1).y = ((48296291/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 1).intercept = ((451070349133220328162201036442485136793780084982030600263669082199203591091614195183777467411600776244093792462129628400313/390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 1).slope = ((-8898859/12500000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (112,(205541883148703510927869628644073458677186429134026976605918701143197654566648308617008705464281184604592471153017528026651/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(-195543851/50000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((205541883148703510927869628644073458677186429134026976605918701143197654566648308617008705464281184604592471153017528026651/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+(((-195543851/50000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 4))*(Contraction.Ray.phase H (.inner 4))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block005.phase4 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 4))∈Set.Icc (217/1000) (23581/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block700.entry 2) (H:=H) (.inner 4) (Scalars.Block700.checked 2) (by rw [show (Scalars.Block700.entry 2).cert.lower = ((217/1000) : ℚ) by rfl, show (Scalars.Block700.entry 2).cert.upper = ((23581/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 4) : Ray).knot = (.site 2) by decide] at h
  rw [show (Scalars.Block700.entry 2).x = ((-49999999/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 2).y = ((4330127/5000000) : ℚ) by rfl, show (Scalars.Block700.entry 2).intercept = ((-205541883148703510927869628644073458677186429134026976605918701143197654566648308617008705464281184604592471153017528026651/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 2).slope = ((195543851/50000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(-35355339/50000000)), (51,(35355339/50000000)), (112,(1371330969162308023691308030495957998946940382531785812408879536133587529693850017904643545600474767886224499298408648507931/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(-20201613/4000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1371330969162308023691308030495957998946940382531785812408879536133587529693850017904643545600474767886224499298408648507931/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+(((-20201613/4000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 4))*(Contraction.Ray.phase H (.inner 4))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block005.phase4 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 4))∈Set.Icc (217/1000) (23581/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block700.entry 3) (H:=H) (.inner 4) (Scalars.Block700.checked 3) (by rw [show (Scalars.Block700.entry 3).cert.lower = ((217/1000) : ℚ) by rfl, show (Scalars.Block700.entry 3).cert.upper = ((23581/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 4) : Ray).knot = (.site 2) by decide] at h
  rw [show (Scalars.Block700.entry 3).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 3).y = ((35355339/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 3).intercept = ((-1371330969162308023691308030495957998946940382531785812408879536133587529693850017904643545600474767886224499298408648507931/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 3).slope = ((20201613/4000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(14770929/100000000)), (51,(49451541/50000000)), (112,(-10000000124521500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (165,(1/100000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((14770929/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((49451541/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-10000000124521500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+(((1/100000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 4))*(Contraction.Ray.phase H (.inner 4))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block005.phase4 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 4))∈Set.Icc (217/1000) (23581/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block700.entry 4) (H:=H) (.inner 4) (Scalars.Block700.checked 4) (by rw [show (Scalars.Block700.entry 4).cert.lower = ((217/1000) : ℚ) by rfl, show (Scalars.Block700.entry 4).cert.upper = ((23581/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 4) : Ray).knot = (.site 2) by decide] at h
  rw [show (Scalars.Block700.entry 4).x = ((14770929/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 4).y = ((49451541/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 4).intercept = ((10000000124521500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 4).slope = ((-1/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked ⟨row_27 H prior, row_31 H prior, row_33 H prior, row_35 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block070
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block071
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block035.entry ++
  (List.finRange 12).map Scalars.Block038.entry ++
  (List.finRange 12).map Scalars.Block039.entry ++
  (List.finRange 12).map Scalars.Block040.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block035.checked j
  · rw [← hj]; exact Scalars.Block038.checked j
  · rw [← hj]; exact Scalars.Block039.checked j
  · rw [← hj]; exact Scalars.Block040.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨357, r"00C1&0s#W$1@cBIBvc3o0]_EL$%X)CLFDuGdhDuA;X;!a;MdYO4]C$~0DEMhRA/tP/KKB0;yAjEdq3Qs(+l$eXPfi5/:RMB4]($L0DF^6tRsTMO2arTVd(RMNHD8Sz#h+n:uEvk)_D]vd%Qp%0qnH?pbvJGVSqi:l2-kYu03CTe.oFVm-:42cbZ8(@Pq6f0qp@+pbvPIB:-QW]U[(9:/]5Fj*AQd4Cu1Jv(AYu(y/xNdp;OM9Y;bO@J8,.!T^QfJfII?WXb?c@FSM34[#]$M0QwU,N$5:ZCRTm4[*bS&#d,f;(kj%gaPfDIY1uK)szA4;Rh]R0aD"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block071
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block072
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block036.entry ++
  (List.finRange 12).map Scalars.Block040.entry ++
  (List.finRange 12).map Scalars.Block041.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block036.checked j
  · rw [← hj]; exact Scalars.Block040.checked j
  · rw [← hj]; exact Scalars.Block041.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨485, r"0RdA(0]]c%2nGcNG(]W.0sv$q#ei=J8$,Vav?qQ+-3L72EvfAfJQ*Aw/xPA/aC*!E1ThFv0D9E?r~_ne#K0c18)LslKal+ydba1b$n.1%//GQbA_ELvfIV)1)B);Lv8V&kJ%vyQe+[L%d?R=+!y^BX+#k;KJU&~K0qlG,Wq5kb])BNDu:gAHX-cB^dupH$]~Hqk]A@NH#zyGq;vLz0A0MsR0P-T:)B)?j?@T.DB0%E!@1XQ21KDB#KpyI,ssQ(u08j@Mkc9wwZ@6+TWnYH$0DTR-0A/-z!sU9vg+oh~!I)$fTk@^L-(jk20s8_V*YB;g^499^qV-N?4T2%n1F+~f-3riTtBb3~1_*;jct6j+U]e2mM~e8xpzJyjkO=,6z91!4RrTQhTviYQ4OoDcv)~K#f1$UmA-.*aCqEB@16P)SP7o1)tcwBwfy)pRB^HG-gdvVVv-is=lm5KE1[!a0gfR#xv1msTL]0*A10W^52T%k(0c/@j"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block072
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block073
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨275, r"0RdA(0ssP&2L/QKG*ui30svDah0AbupIqm!KKk%~J=w%Lx,e+taI91;8%2Wg-e[Ia2^xmI-?F0xFd2,6ICb#iu:mU@u8ZpGW,.?Cqd~aX63hZt#?5CorwicY?nchJNguY]u!tBF4#z[ra1*&40XTr3okk27+iiFN3.:0q-n;U%,j4@4Ku.UcMvH))galv1-V:]K4Ph@iCqY-XaREHwjvOumo)BSwVJ!f@$5@h?3DH&_oIp/FjmL^CfSNdkI:ufs$XdlhW&tWnP!fm."⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block073
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block074
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1), (23,-1)], (-120331/312500)⟩,
  ⟨#[(1,1), (16,(13/40))], (171299/2000000)⟩,
  ⟨#[(1,1), (16,(1/2))], (96421/1000000)⟩,
  ⟨#[(2,1), (17,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (17,(1/2))], (96421/1000000)⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩,
  ⟨#[(54,(-1617619/6250000)), (55,(48296291/50000000)), (84,(1617619/6250000)), (85,(-48296291/50000000))], 1⟩,
  ⟨#[(74,(4330127/5000000)), (75,(-49999999/100000000)), (84,(-4330127/5000000)), (85,(49999999/100000000))], 1⟩,
  ⟨#[(70,(48296291/50000000)), (71,(-1617619/6250000)), (90,(-48296291/50000000)), (91,(1617619/6250000))], 1⟩,
  ⟨#[(74,(-49999999/100000000)), (75,(4330127/5000000)), (90,(49999999/100000000)), (91,(-4330127/5000000))], 1⟩,
  ⟨#[(26,-2), (42,(35355339/50000000)), (43,(-35355339/50000000)), (50,(-35355339/50000000)), (51,(35355339/50000000))], 0⟩,
  ⟨#[(36,-2), (58,(-1617619/6250000)), (59,(48296291/50000000)), (62,(1617619/6250000)), (63,(-48296291/50000000))], 0⟩,
  ⟨#[(38,-2), (62,(-48296291/50000000)), (63,(1617619/6250000)), (66,(48296291/50000000)), (67,(-1617619/6250000))], 0⟩,
  ⟨#[(0,(6942419/1000000)), (16,(4392299/250000)), (108,-1)], (-143/500)⟩,
  ⟨#[(15,(16660377/1000000)), (23,(8262223/1000000)), (108,-1)], (-53509/200000)⟩,
  ⟨#[(15,(17185997/1000000)), (23,(10986473/1000000)), (108,-1)], (-8049/62500)⟩,
  ⟨#[(4,(16660377/1000000)), (18,(8262223/1000000)), (112,-1)], (-53509/200000)⟩,
  ⟨#[(4,(17185997/1000000)), (18,(10986473/1000000)), (112,-1)], (-8049/62500)⟩,
  ⟨#[(3,(6942419/1000000)), (17,(4392299/250000)), (112,-1)], (-143/500)⟩,
  ⟨#[(6,(8362173/200000)), (19,(10042263/500000)), (114,-1)], (37707/20000)⟩,
  ⟨#[(5,(62985577/1000000)), (18,(428973/25000)), (114,-1)], (3234813/1000000)⟩,
  ⟨#[(5,(32358307/500000)), (18,(22635581/1000000)), (114,-1)], (3571309/1000000)⟩,
  ⟨#[(8,(8174997/200000)), (20,(16911481/1000000)), (116,-1)], (1677499/1000000)⟩,
  ⟨#[(7,(104641/4000)), (19,(7812129/500000)), (116,-1)], (321589/500000)⟩,
  ⟨#[(7,(8362173/200000)), (19,(10042263/500000)), (116,-1)], (37707/20000)⟩,
  ⟨#[(0,(3565187263/37012500000)), (1,(3565187263/37012500000)), (2,(3565187263/37012500000)), (3,(3565187263/37012500000)), (4,(3565187263/18506250000)), (5,(3565187263/18506250000)), (6,(3565187263/12337500000)), (7,(3565187263/12337500000)), (8,(-3565187263/12337500000)), (9,(-3565187263/12337500000)), (10,(-3565187263/18506250000)), (11,(-3565187263/18506250000)), (12,(-3565187263/37012500000)), (13,(-3565187263/37012500000)), (58,(99999999/100000000)), (116,(99618861/100000000))], (987675311851/370125000000000)⟩,
  ⟨#[(0,(4653007447/9253125000)), (1,(4653007447/9253125000)), (2,(4653007447/9253125000)), (3,(4653007447/9253125000)), (4,(4653007447/4626562500)), (5,(4653007447/4626562500)), (6,(4653007447/3084375000)), (7,(4653007447/3084375000)), (8,(-4653007447/3084375000)), (9,(-4653007447/3084375000)), (10,(-4653007447/4626562500)), (11,(-4653007447/4626562500)), (12,(-4653007447/9253125000)), (13,(-4653007447/9253125000)), (58,(48296291/50000000)), (59,(1617619/6250000)), (116,(46983437/50000000))], (1288912672819/92531250000000)⟩,
  ⟨#[(10,(32358307/500000)), (21,(22635581/1000000)), (118,-1)], (3571309/1000000)⟩,
  ⟨#[(10,(8362173/200000)), (21,(10042263/500000)), (118,-1)], (37707/20000)⟩,
  ⟨#[(10,(65864333/1000000)), (21,(26753721/1000000)), (118,-1)], (479789/125000)⟩,
  ⟨#[(9,(32358307/500000)), (20,(22635581/1000000)), (118,-1)], (3571309/1000000)⟩,
  ⟨#[(9,(8362173/200000)), (20,(10042263/500000)), (118,-1)], (37707/20000)⟩,
  ⟨#[(62,(35355339/50000000)), (63,(35355339/50000000)), (118,(49979117/50000000))], (1/3125000)⟩,
  ⟨#[(12,(104641/4000)), (22,(7812129/500000)), (120,-1)], (321589/500000)⟩,
  ⟨#[(12,(8362173/200000)), (22,(10042263/500000)), (120,-1)], (37707/20000)⟩,
  ⟨#[(11,(8174997/200000)), (21,(16911481/1000000)), (120,-1)], (1677499/1000000)⟩,
  ⟨#[(0,(-8271966439/16450000000)), (1,(-8271966439/16450000000)), (2,(-8271966439/16450000000)), (3,(-8271966439/16450000000)), (4,(-8271966439/8225000000)), (5,(-8271966439/8225000000)), (6,(-24815899317/16450000000)), (7,(-24815899317/16450000000)), (8,(-8271966439/4112500000)), (9,(-8271966439/4112500000)), (10,(-8271966439/3290000000)), (11,(-8271966439/3290000000)), (12,(8271966439/16450000000)), (13,(8271966439/16450000000)), (66,(1617619/6250000)), (67,(48296291/50000000)), (120,(46983437/50000000))], (-163147941436397/164500000000000)⟩,
  ⟨#[(0,(-6338074831/65800000000)), (1,(-6338074831/65800000000)), (2,(-6338074831/65800000000)), (3,(-6338074831/65800000000)), (4,(-6338074831/32900000000)), (5,(-6338074831/32900000000)), (6,(-19014224493/65800000000)), (7,(-19014224493/65800000000)), (8,(-6338074831/16450000000)), (9,(-6338074831/16450000000)), (10,(-6338074831/13160000000)), (11,(-6338074831/13160000000)), (12,(6338074831/65800000000)), (13,(6338074831/65800000000)), (67,(99999999/100000000)), (120,(99618861/100000000))], (-125005639331813/658000000000000)⟩,
  ⟨#[(14,(62985577/1000000)), (23,(428973/25000)), (122,-1)], (3234813/1000000)⟩,
  ⟨#[(13,(8362173/200000)), (22,(10042263/500000)), (122,-1)], (37707/20000)⟩,
  ⟨#[(58,(-99999999/100000000)), (74,(99999999/100000000)), (130,-2)], 0⟩,
  ⟨#[(62,(-35355339/50000000)), (63,(-35355339/50000000)), (74,(35355339/50000000)), (75,(35355339/50000000)), (132,-2)], 0⟩,
  ⟨#[(67,(-99999999/100000000)), (75,(99999999/100000000)), (134,-2)], 0⟩,
  ⟨#[(37,1), (131,1), (133,1)], 1⟩,
  ⟨#[(39,1), (133,1), (135,1)], 1⟩,
  ⟨#[(36,1), (37,(-398601/200000))], (212479/1000000)⟩,
  ⟨#[(38,1), (39,(-398601/200000))], (212479/1000000)⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  decide +kernel

private theorem row_6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(54,(-1617619/6250000)), (55,(48296291/50000000)), (84,(1617619/6250000)), (85,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(74,(4330127/5000000)), (75,(-49999999/100000000)), (84,(-4330127/5000000)), (85,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(70,(48296291/50000000)), (71,(-1617619/6250000)), (90,(-48296291/50000000)), (91,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 7)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 7)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 7)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 7) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(74,(-49999999/100000000)), (75,(4330127/5000000)), (90,(49999999/100000000)), (91,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 8)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 7) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(26,-2), (42,(35355339/50000000)), (43,(-35355339/50000000)), (50,(-35355339/50000000)), (51,(35355339/50000000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) 0 2
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(36,-2), (58,(-1617619/6250000)), (59,(48296291/50000000)), (62,(1617619/6250000)), (63,(-48296291/50000000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) 4 5
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(38,-2), (62,(-48296291/50000000)), (63,(1617619/6250000)), (66,(48296291/50000000)), (67,(-1617619/6250000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) 5 6
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(0,(6942419/1000000)), (16,(4392299/250000)), (108,-1)], (-143/500)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((6942419/1000000) : ℚ) : ℝ)*P.X 0+((((4392299/250000) : ℚ) : ℝ)*P.arc 0+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))))≤(((-143/500) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 0 false 65
  change (((143/500) : ℚ) : ℝ)+(((4392299/250000) : ℚ) : ℝ)*P.arc 0+(((6942419/1000000) : ℚ) : ℝ)*P.X 0≤(Contraction.Ray.rad (P:=P) (.inner 0)) at h
  push_cast at h
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(15,(16660377/1000000)), (23,(8262223/1000000)), (108,-1)], (-53509/200000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((16660377/1000000) : ℚ) : ℝ)*P.Y 7+((((8262223/1000000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))))≤(((-53509/200000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 0 true 19
  change (((53509/200000) : ℚ) : ℝ)+(((8262223/1000000) : ℚ) : ℝ)*P.arc 7+(((16660377/1000000) : ℚ) : ℝ)*P.Y 7≤(Contraction.Ray.rad (P:=P) (.inner 0)) at h
  push_cast at h
  linarith only [h]

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(15,(17185997/1000000)), (23,(10986473/1000000)), (108,-1)], (-8049/62500)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((17185997/1000000) : ℚ) : ℝ)*P.Y 7+((((10986473/1000000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))))≤(((-8049/62500) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 0 true 27
  change (((8049/62500) : ℚ) : ℝ)+(((10986473/1000000) : ℚ) : ℝ)*P.arc 7+(((17185997/1000000) : ℚ) : ℝ)*P.Y 7≤(Contraction.Ray.rad (P:=P) (.inner 0)) at h
  push_cast at h
  linarith only [h]

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(4,(16660377/1000000)), (18,(8262223/1000000)), (112,-1)], (-53509/200000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((16660377/1000000) : ℚ) : ℝ)*P.X 2+((((8262223/1000000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))≤(((-53509/200000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 2 false 19
  change (((53509/200000) : ℚ) : ℝ)+(((8262223/1000000) : ℚ) : ℝ)*P.arc 2+(((16660377/1000000) : ℚ) : ℝ)*P.X 2≤(Contraction.Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(4,(17185997/1000000)), (18,(10986473/1000000)), (112,-1)], (-8049/62500)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((17185997/1000000) : ℚ) : ℝ)*P.X 2+((((10986473/1000000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))≤(((-8049/62500) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 2 false 27
  change (((8049/62500) : ℚ) : ℝ)+(((10986473/1000000) : ℚ) : ℝ)*P.arc 2+(((17185997/1000000) : ℚ) : ℝ)*P.X 2≤(Contraction.Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(3,(6942419/1000000)), (17,(4392299/250000)), (112,-1)], (-143/500)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((6942419/1000000) : ℚ) : ℝ)*P.Y 1+((((4392299/250000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))≤(((-143/500) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 2 true 65
  change (((143/500) : ℚ) : ℝ)+(((4392299/250000) : ℚ) : ℝ)*P.arc 1+(((6942419/1000000) : ℚ) : ℝ)*P.Y 1≤(Contraction.Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(6,(8362173/200000)), (19,(10042263/500000)), (114,-1)], (37707/20000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 3+((((10042263/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 3 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 3+(((8362173/200000) : ℚ) : ℝ)*P.X 3≤(Contraction.Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(5,(62985577/1000000)), (18,(428973/25000)), (114,-1)], (3234813/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((62985577/1000000) : ℚ) : ℝ)*P.Y 2+((((428973/25000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))≤(((3234813/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 3 true 22
  change (((-3234813/1000000) : ℚ) : ℝ)+(((428973/25000) : ℚ) : ℝ)*P.arc 2+(((62985577/1000000) : ℚ) : ℝ)*P.Y 2≤(Contraction.Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(5,(32358307/500000)), (18,(22635581/1000000)), (114,-1)], (3571309/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((32358307/500000) : ℚ) : ℝ)*P.Y 2+((((22635581/1000000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))≤(((3571309/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 3 true 30
  change (((-3571309/1000000) : ℚ) : ℝ)+(((22635581/1000000) : ℚ) : ℝ)*P.arc 2+(((32358307/500000) : ℚ) : ℝ)*P.Y 2≤(Contraction.Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(8,(8174997/200000)), (20,(16911481/1000000)), (116,-1)], (1677499/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8174997/200000) : ℚ) : ℝ)*P.X 4+((((16911481/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))≤(((1677499/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 4 false 29
  change (((-1677499/1000000) : ℚ) : ℝ)+(((16911481/1000000) : ℚ) : ℝ)*P.arc 4+(((8174997/200000) : ℚ) : ℝ)*P.X 4≤(Contraction.Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(7,(104641/4000)), (19,(7812129/500000)), (116,-1)], (321589/500000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((104641/4000) : ℚ) : ℝ)*P.Y 3+((((7812129/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))≤(((321589/500000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 4 true 36
  change (((-321589/500000) : ℚ) : ℝ)+(((7812129/500000) : ℚ) : ℝ)*P.arc 3+(((104641/4000) : ℚ) : ℝ)*P.Y 3≤(Contraction.Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(7,(8362173/200000)), (19,(10042263/500000)), (116,-1)], (37707/20000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.Y 3+((((10042263/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 4 true 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 3+(((8362173/200000) : ℚ) : ℝ)*P.Y 3≤(Contraction.Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(0,(3565187263/37012500000)), (1,(3565187263/37012500000)), (2,(3565187263/37012500000)), (3,(3565187263/37012500000)), (4,(3565187263/18506250000)), (5,(3565187263/18506250000)), (6,(3565187263/12337500000)), (7,(3565187263/12337500000)), (8,(-3565187263/12337500000)), (9,(-3565187263/12337500000)), (10,(-3565187263/18506250000)), (11,(-3565187263/18506250000)), (12,(-3565187263/37012500000)), (13,(-3565187263/37012500000)), (58,(99999999/100000000)), (116,(99618861/100000000))], (987675311851/370125000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((3565187263/37012500000) : ℚ) : ℝ)*P.X 0+((((3565187263/37012500000) : ℚ) : ℝ)*P.Y 0+((((3565187263/37012500000) : ℚ) : ℝ)*P.X 1+((((3565187263/37012500000) : ℚ) : ℝ)*P.Y 1+((((3565187263/18506250000) : ℚ) : ℝ)*P.X 2+((((3565187263/18506250000) : ℚ) : ℝ)*P.Y 2+((((3565187263/12337500000) : ℚ) : ℝ)*P.X 3+((((3565187263/12337500000) : ℚ) : ℝ)*P.Y 3+((((-3565187263/12337500000) : ℚ) : ℝ)*P.X 4+((((-3565187263/12337500000) : ℚ) : ℝ)*P.Y 4+((((-3565187263/18506250000) : ℚ) : ℝ)*P.X 5+((((-3565187263/18506250000) : ℚ) : ℝ)*P.Y 5+((((-3565187263/37012500000) : ℚ) : ℝ)*P.X 6+((((-3565187263/37012500000) : ℚ) : ℝ)*P.Y 6+((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).1+(((99618861/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)))))))))))))))))≤(((987675311851/370125000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block006.phase8 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 8))∈Set.Icc (4861/10000) (3091/6250) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨24,by decide⟩
  change (Contraction.Ray.rad (P:=P) (.inner 8))∈Set.Icc (((11047/6250) : ℚ) : ℝ) (((5873/3125) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (11047/6250)≤(Contraction.Ray.rad (P:=P) (.inner 8)) := by linarith only [rbox.1]
  have h := Contraction.AngularSector.affine H (.inner 8) (Scalars.Block041.entry 10) (Scalars.Block041.checked 10) zlow (by rw [show (Scalars.Block041.entry 10).lo = ((4861/10000) : ℚ) by rfl, show (Scalars.Block041.entry 10).hi = ((3091/6250) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 8) : Ray).knot = (.site 4) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block041.entry 10).x = ((-99999999/100000000) : ℚ) by rfl, show (Scalars.Block041.entry 10).y = (0 : ℚ) by rfl, show (Scalars.Block041.entry 10).lo = ((4861/10000) : ℚ) by rfl, show (Scalars.Block041.entry 10).hi = ((3091/6250) : ℚ) by rfl, show (Scalars.Block041.entry 10).first = ((99618861/100000000) : ℚ) by rfl, show (Scalars.Block041.entry 10).last = ((9994159/10000000) : ℚ) by rfl, show min ((99618861/100000000) : ℚ) ((9994159/10000000) : ℚ) = ((99618861/100000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block006.t8 H]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(0,(4653007447/9253125000)), (1,(4653007447/9253125000)), (2,(4653007447/9253125000)), (3,(4653007447/9253125000)), (4,(4653007447/4626562500)), (5,(4653007447/4626562500)), (6,(4653007447/3084375000)), (7,(4653007447/3084375000)), (8,(-4653007447/3084375000)), (9,(-4653007447/3084375000)), (10,(-4653007447/4626562500)), (11,(-4653007447/4626562500)), (12,(-4653007447/9253125000)), (13,(-4653007447/9253125000)), (58,(48296291/50000000)), (59,(1617619/6250000)), (116,(46983437/50000000))], (1288912672819/92531250000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4653007447/9253125000) : ℚ) : ℝ)*P.X 0+((((4653007447/9253125000) : ℚ) : ℝ)*P.Y 0+((((4653007447/9253125000) : ℚ) : ℝ)*P.X 1+((((4653007447/9253125000) : ℚ) : ℝ)*P.Y 1+((((4653007447/4626562500) : ℚ) : ℝ)*P.X 2+((((4653007447/4626562500) : ℚ) : ℝ)*P.Y 2+((((4653007447/3084375000) : ℚ) : ℝ)*P.X 3+((((4653007447/3084375000) : ℚ) : ℝ)*P.Y 3+((((-4653007447/3084375000) : ℚ) : ℝ)*P.X 4+((((-4653007447/3084375000) : ℚ) : ℝ)*P.Y 4+((((-4653007447/4626562500) : ℚ) : ℝ)*P.X 5+((((-4653007447/4626562500) : ℚ) : ℝ)*P.Y 5+((((-4653007447/9253125000) : ℚ) : ℝ)*P.X 6+((((-4653007447/9253125000) : ℚ) : ℝ)*P.Y 6+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+(((46983437/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))))))))))))))≤(((1288912672819/92531250000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block006.phase8 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 8))∈Set.Icc (4861/10000) (3091/6250) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨24,by decide⟩
  change (Contraction.Ray.rad (P:=P) (.inner 8))∈Set.Icc (((11047/6250) : ℚ) : ℝ) (((5873/3125) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (11047/6250)≤(Contraction.Ray.rad (P:=P) (.inner 8)) := by linarith only [rbox.1]
  have h := Contraction.AngularSector.affine H (.inner 8) (Scalars.Block041.entry 11) (Scalars.Block041.checked 11) zlow (by rw [show (Scalars.Block041.entry 11).lo = ((4861/10000) : ℚ) by rfl, show (Scalars.Block041.entry 11).hi = ((3091/6250) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 8) : Ray).knot = (.site 4) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block041.entry 11).x = ((-48296291/50000000) : ℚ) by rfl, show (Scalars.Block041.entry 11).y = ((-1617619/6250000) : ℚ) by rfl, show (Scalars.Block041.entry 11).lo = ((4861/10000) : ℚ) by rfl, show (Scalars.Block041.entry 11).hi = ((3091/6250) : ℚ) by rfl, show (Scalars.Block041.entry 11).first = ((46983437/50000000) : ℚ) by rfl, show (Scalars.Block041.entry 11).last = ((47825839/50000000) : ℚ) by rfl, show min ((46983437/50000000) : ℚ) ((47825839/50000000) : ℚ) = ((46983437/50000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block006.t8 H]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(10,(32358307/500000)), (21,(22635581/1000000)), (118,-1)], (3571309/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((32358307/500000) : ℚ) : ℝ)*P.X 5+((((22635581/1000000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))≤(((3571309/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 5 false 30
  change (((-3571309/1000000) : ℚ) : ℝ)+(((22635581/1000000) : ℚ) : ℝ)*P.arc 5+(((32358307/500000) : ℚ) : ℝ)*P.X 5≤(Contraction.Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(10,(8362173/200000)), (21,(10042263/500000)), (118,-1)], (37707/20000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 5+((((10042263/500000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 5 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 5+(((8362173/200000) : ℚ) : ℝ)*P.X 5≤(Contraction.Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(10,(65864333/1000000)), (21,(26753721/1000000)), (118,-1)], (479789/125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((65864333/1000000) : ℚ) : ℝ)*P.X 5+((((26753721/1000000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))≤(((479789/125000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 5 false 38
  change (((-479789/125000) : ℚ) : ℝ)+(((26753721/1000000) : ℚ) : ℝ)*P.arc 5+(((65864333/1000000) : ℚ) : ℝ)*P.X 5≤(Contraction.Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(9,(32358307/500000)), (20,(22635581/1000000)), (118,-1)], (3571309/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((32358307/500000) : ℚ) : ℝ)*P.Y 4+((((22635581/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))≤(((3571309/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 5 true 30
  change (((-3571309/1000000) : ℚ) : ℝ)+(((22635581/1000000) : ℚ) : ℝ)*P.arc 4+(((32358307/500000) : ℚ) : ℝ)*P.Y 4≤(Contraction.Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(9,(8362173/200000)), (20,(10042263/500000)), (118,-1)], (37707/20000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.Y 4+((((10042263/500000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 5 true 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 4+(((8362173/200000) : ℚ) : ℝ)*P.Y 4≤(Contraction.Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(62,(35355339/50000000)), (63,(35355339/50000000)), (118,(49979117/50000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+(((49979117/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block006.phase10 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 10))∈Set.Icc (1551/2500) (787/1250) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨26,by decide⟩
  change (Contraction.Ray.rad (P:=P) (.inner 10))∈Set.Icc (((180523/100000) : ℚ) : ℝ) (((96847/50000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (180523/100000)≤(Contraction.Ray.rad (P:=P) (.inner 10)) := by linarith only [rbox.1]
  have h := Contraction.AngularSector.affine H (.inner 10) (Scalars.Block042.entry 0) (Scalars.Block042.checked 0) zlow (by rw [show (Scalars.Block042.entry 0).lo = ((1551/2500) : ℚ) by rfl, show (Scalars.Block042.entry 0).hi = ((787/1250) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 10) : Ray).knot = (.site 5) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block042.entry 0).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block042.entry 0).y = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block042.entry 0).lo = ((1551/2500) : ℚ) by rfl, show (Scalars.Block042.entry 0).hi = ((787/1250) : ℚ) by rfl, show (Scalars.Block042.entry 0).first = ((49979117/50000000) : ℚ) by rfl, show (Scalars.Block042.entry 0).last = ((49979117/50000000) : ℚ) by rfl, show min ((49979117/50000000) : ℚ) ((49979117/50000000) : ℚ) = ((49979117/50000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block006.t10 H]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(12,(104641/4000)), (22,(7812129/500000)), (120,-1)], (321589/500000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((104641/4000) : ℚ) : ℝ)*P.X 6+((((7812129/500000) : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))≤(((321589/500000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 6 false 36
  change (((-321589/500000) : ℚ) : ℝ)+(((7812129/500000) : ℚ) : ℝ)*P.arc 6+(((104641/4000) : ℚ) : ℝ)*P.X 6≤(Contraction.Ray.rad (P:=P) (.inner 12)) at h
  push_cast at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(12,(8362173/200000)), (22,(10042263/500000)), (120,-1)], (37707/20000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 6+((((10042263/500000) : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 6 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 6+(((8362173/200000) : ℚ) : ℝ)*P.X 6≤(Contraction.Ray.rad (P:=P) (.inner 12)) at h
  push_cast at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(11,(8174997/200000)), (21,(16911481/1000000)), (120,-1)], (1677499/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8174997/200000) : ℚ) : ℝ)*P.Y 5+((((16911481/1000000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))≤(((1677499/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 6 true 29
  change (((-1677499/1000000) : ℚ) : ℝ)+(((16911481/1000000) : ℚ) : ℝ)*P.arc 5+(((8174997/200000) : ℚ) : ℝ)*P.Y 5≤(Contraction.Ray.rad (P:=P) (.inner 12)) at h
  push_cast at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(0,(-8271966439/16450000000)), (1,(-8271966439/16450000000)), (2,(-8271966439/16450000000)), (3,(-8271966439/16450000000)), (4,(-8271966439/8225000000)), (5,(-8271966439/8225000000)), (6,(-24815899317/16450000000)), (7,(-24815899317/16450000000)), (8,(-8271966439/4112500000)), (9,(-8271966439/4112500000)), (10,(-8271966439/3290000000)), (11,(-8271966439/3290000000)), (12,(8271966439/16450000000)), (13,(8271966439/16450000000)), (66,(1617619/6250000)), (67,(48296291/50000000)), (120,(46983437/50000000))], (-163147941436397/164500000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-8271966439/16450000000) : ℚ) : ℝ)*P.X 0+((((-8271966439/16450000000) : ℚ) : ℝ)*P.Y 0+((((-8271966439/16450000000) : ℚ) : ℝ)*P.X 1+((((-8271966439/16450000000) : ℚ) : ℝ)*P.Y 1+((((-8271966439/8225000000) : ℚ) : ℝ)*P.X 2+((((-8271966439/8225000000) : ℚ) : ℝ)*P.Y 2+((((-24815899317/16450000000) : ℚ) : ℝ)*P.X 3+((((-24815899317/16450000000) : ℚ) : ℝ)*P.Y 3+((((-8271966439/4112500000) : ℚ) : ℝ)*P.X 4+((((-8271966439/4112500000) : ℚ) : ℝ)*P.Y 4+((((-8271966439/3290000000) : ℚ) : ℝ)*P.X 5+((((-8271966439/3290000000) : ℚ) : ℝ)*P.Y 5+((((8271966439/16450000000) : ℚ) : ℝ)*P.X 6+((((8271966439/16450000000) : ℚ) : ℝ)*P.Y 6+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).2+(((46983437/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))))))))))))))≤(((-163147941436397/164500000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block006.phase12 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 12))∈Set.Icc (9443/12500) (7639/10000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨28,by decide⟩
  change (Contraction.Ray.rad (P:=P) (.inner 12))∈Set.Icc (((176751/100000) : ℚ) : ℝ) (((5873/3125) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (176751/100000)≤(Contraction.Ray.rad (P:=P) (.inner 12)) := by linarith only [rbox.1]
  have h := Contraction.AngularSector.affine H (.inner 12) (Scalars.Block042.entry 1) (Scalars.Block042.checked 1) zlow (by rw [show (Scalars.Block042.entry 1).lo = ((9443/12500) : ℚ) by rfl, show (Scalars.Block042.entry 1).hi = ((7639/10000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 12) : Ray).knot = (.site 6) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block042.entry 1).x = ((-1617619/6250000) : ℚ) by rfl, show (Scalars.Block042.entry 1).y = ((-48296291/50000000) : ℚ) by rfl, show (Scalars.Block042.entry 1).lo = ((9443/12500) : ℚ) by rfl, show (Scalars.Block042.entry 1).hi = ((7639/10000) : ℚ) by rfl, show (Scalars.Block042.entry 1).first = ((47825839/50000000) : ℚ) by rfl, show (Scalars.Block042.entry 1).last = ((46983437/50000000) : ℚ) by rfl, show min ((47825839/50000000) : ℚ) ((46983437/50000000) : ℚ) = ((46983437/50000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block006.t12 H]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(0,(-6338074831/65800000000)), (1,(-6338074831/65800000000)), (2,(-6338074831/65800000000)), (3,(-6338074831/65800000000)), (4,(-6338074831/32900000000)), (5,(-6338074831/32900000000)), (6,(-19014224493/65800000000)), (7,(-19014224493/65800000000)), (8,(-6338074831/16450000000)), (9,(-6338074831/16450000000)), (10,(-6338074831/13160000000)), (11,(-6338074831/13160000000)), (12,(6338074831/65800000000)), (13,(6338074831/65800000000)), (67,(99999999/100000000)), (120,(99618861/100000000))], (-125005639331813/658000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-6338074831/65800000000) : ℚ) : ℝ)*P.X 0+((((-6338074831/65800000000) : ℚ) : ℝ)*P.Y 0+((((-6338074831/65800000000) : ℚ) : ℝ)*P.X 1+((((-6338074831/65800000000) : ℚ) : ℝ)*P.Y 1+((((-6338074831/32900000000) : ℚ) : ℝ)*P.X 2+((((-6338074831/32900000000) : ℚ) : ℝ)*P.Y 2+((((-19014224493/65800000000) : ℚ) : ℝ)*P.X 3+((((-19014224493/65800000000) : ℚ) : ℝ)*P.Y 3+((((-6338074831/16450000000) : ℚ) : ℝ)*P.X 4+((((-6338074831/16450000000) : ℚ) : ℝ)*P.Y 4+((((-6338074831/13160000000) : ℚ) : ℝ)*P.X 5+((((-6338074831/13160000000) : ℚ) : ℝ)*P.Y 5+((((6338074831/65800000000) : ℚ) : ℝ)*P.X 6+((((6338074831/65800000000) : ℚ) : ℝ)*P.Y 6+((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).2+(((99618861/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)))))))))))))))))≤(((-125005639331813/658000000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block006.phase12 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 12))∈Set.Icc (9443/12500) (7639/10000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨28,by decide⟩
  change (Contraction.Ray.rad (P:=P) (.inner 12))∈Set.Icc (((176751/100000) : ℚ) : ℝ) (((5873/3125) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (176751/100000)≤(Contraction.Ray.rad (P:=P) (.inner 12)) := by linarith only [rbox.1]
  have h := Contraction.AngularSector.affine H (.inner 12) (Scalars.Block042.entry 2) (Scalars.Block042.checked 2) zlow (by rw [show (Scalars.Block042.entry 2).lo = ((9443/12500) : ℚ) by rfl, show (Scalars.Block042.entry 2).hi = ((7639/10000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 12) : Ray).knot = (.site 6) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block042.entry 2).x = (0 : ℚ) by rfl, show (Scalars.Block042.entry 2).y = ((-99999999/100000000) : ℚ) by rfl, show (Scalars.Block042.entry 2).lo = ((9443/12500) : ℚ) by rfl, show (Scalars.Block042.entry 2).hi = ((7639/10000) : ℚ) by rfl, show (Scalars.Block042.entry 2).first = ((9994159/10000000) : ℚ) by rfl, show (Scalars.Block042.entry 2).last = ((99618861/100000000) : ℚ) by rfl, show min ((9994159/10000000) : ℚ) ((99618861/100000000) : ℚ) = ((99618861/100000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block006.t12 H]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(14,(62985577/1000000)), (23,(428973/25000)), (122,-1)], (3234813/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((62985577/1000000) : ℚ) : ℝ)*P.X 7+((((428973/25000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))≤(((3234813/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 7 false 22
  change (((-3234813/1000000) : ℚ) : ℝ)+(((428973/25000) : ℚ) : ℝ)*P.arc 7+(((62985577/1000000) : ℚ) : ℝ)*P.X 7≤(Contraction.Ray.rad (P:=P) (.inner 14)) at h
  push_cast at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(13,(8362173/200000)), (22,(10042263/500000)), (122,-1)], (37707/20000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.Y 6+((((10042263/500000) : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 7 true 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 6+(((8362173/200000) : ℚ) : ℝ)*P.Y 6≤(Contraction.Ray.rad (P:=P) (.inner 14)) at h
  push_cast at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(58,(-99999999/100000000)), (74,(99999999/100000000)), (130,-2)], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 8))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-99999999/100000000),0) (by norm_num [sqNorm] : sqNorm ((-99999999/100000000),0)≤1) 4 8
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(62,(-35355339/50000000)), (63,(-35355339/50000000)), (74,(35355339/50000000)), (75,(35355339/50000000)), (132,-2)], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 8))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) 5 8
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(67,(-99999999/100000000)), (75,(99999999/100000000)), (134,-2)], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 8))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H (0,(-99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(-99999999/100000000))≤1) 6 8
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(37,1), (131,1), (133,1)], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 8+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 8))≤((1 : ℚ) : ℝ)
  push_cast
  have h := closed_triangle H (a:=4) (b:=5) (c:=8) (by decide +kernel) (by decide) (by decide) (by decide)
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 8 4] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(39,1), (133,1), (135,1)], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 8+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 8))≤((1 : ℚ) : ℝ)
  push_cast
  have h := closed_triangle H (a:=5) (b:=6) (c:=8) (by decide +kernel) (by decide) (by decide) (by decide)
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 8 5] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(36,1), (37,(-398601/200000))], (212479/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+(((-398601/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5)≤(((212479/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 12 (chord_box H (.central 5) 4 5 (by decide) (by decide))
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-(((398601/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((212479/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(38,1), (39,(-398601/200000))], (212479/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+(((-398601/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6)≤(((212479/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 12 (chord_box H (.central 6) 5 6 (by decide) (by decide))
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-(((398601/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((212479/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Contraction.Replay.pays (coordinates H Frame.Block006.cols) data := by
  classical
  have key : P.row=20 := H.core
  have mark : P.repeats=∅ := H.marked
  have domain : P.Profile [0] none := by
    refine ⟨?_,mark⟩
    intro i hi
    change DiskCovering.N25.Lower.B16.Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Contraction.Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.arc 0+(((-1 : ℚ) : ℝ)*P.arc 1+(((-1 : ℚ) : ℝ)*P.arc 2+(((-1 : ℚ) : ℝ)*P.arc 3+(((-1 : ℚ) : ℝ)*P.arc 4+(((-1 : ℚ) : ℝ)*P.arc 5+(((-1 : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*P.arc 7)))))))≤(((-120331/312500) : ℚ) : ℝ)
    push_cast
    have h : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
      have original := P.all_arc_budget domain.2
      simp only [Fin.sum_univ_eight] at original
      linarith only [original]
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((13/40) : ℚ) : ℝ)*P.arc 0)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 0 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((1/2) : ℚ) : ℝ)*P.arc 0)≤(((96421/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 4 rfl 0 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((13/40) : ℚ) : ℝ)*P.arc 1)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1/2) : ℚ) : ℝ)*P.arc 1)≤(((96421/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 4 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((-1 : ℚ) : ℝ)
    push_cast
    have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
      linarith only [hw]
    linarith only [h]
  · exact row_6 H
  · exact row_7 H
  · exact row_8 H
  · exact row_9 H
  · exact row_10 H
  · exact row_11 H
  · exact row_12 H
  · exact row_13 H
  · exact row_14 H
  · exact row_15 H
  · exact row_16 H
  · exact row_17 H
  · exact row_18 H
  · exact row_19 H
  · exact row_20 H
  · exact row_21 H
  · exact row_22 H
  · exact row_23 H
  · exact row_24 H
  · exact row_25 H
  · exact row_26 H prior
  · exact row_27 H prior
  · exact row_28 H
  · exact row_29 H
  · exact row_30 H
  · exact row_31 H
  · exact row_32 H
  · exact row_33 H prior
  · exact row_34 H
  · exact row_35 H
  · exact row_36 H
  · exact row_37 H prior
  · exact row_38 H prior
  · exact row_39 H
  · exact row_40 H
  · exact row_41 H
  · exact row_42 H
  · exact row_43 H
  · exact row_44 H
  · exact row_45 H
  · exact row_46 H
  · exact row_47 H

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block074
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block075
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block042.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block042.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(0,(775217801/99800000)), (1,(775217801/99800000)), (2,(775217801/99800000)), (3,(775217801/99800000)), (26,-2), (108,(28464263/50000000)), (112,(28464263/50000000))], (7472324383839/4990000000000)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨141, r"0RdA(1ONez2nPlQLn9ms1pres*!BPb!$AUp:@MCn-i#cVf8kCL!(o7c2_7JQtZEh)5C]In%yJkY3uqSw32K8Q)E?~7#uhzExa:4xu&F*v*9N(*]V5#M=$OFGTsgSrewI4MAz]sOy/7j4=PIuH00H];p9jhKv8Z%:IddF@GJgr]-Qu[k!T?2sqIhfT7$b=OtflOF3ae3Ne+[EV1ipX,u$CCeWvr!!1Inr"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block006.before Frame.Block006.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block006.cols Frame.Block006.before Frame.Block006.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Contraction.Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(0,(775217801/99800000)), (1,(775217801/99800000)), (2,(775217801/99800000)), (3,(775217801/99800000)), (26,-2), (108,(28464263/50000000)), (112,(28464263/50000000))], (7472324383839/4990000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((775217801/99800000) : ℚ) : ℝ)*P.X 0+((((775217801/99800000) : ℚ) : ℝ)*P.Y 0+((((775217801/99800000) : ℚ) : ℝ)*P.X 1+((((775217801/99800000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((28464263/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((28464263/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))))))≤(((7472324383839/4990000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 2 (by decide) ⟨(1933/100000),(2949/100000)⟩ ⟨(22051/100000),(23067/100000)⟩ (some ⟨(9639/50000),(831/4000)⟩)
    (Frame.Block006.phase0 H prior) (Frame.Block006.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block006.rad0 H prior
  have radRight := Frame.Block006.rad4 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 2∈Set.Icc (76459/25000) (168501/50000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 2 (by decide) false false (Scalars.Block501.entry 7) (Scalars.Block501.checked 7) angles (76459/25000) (168501/50000) rad
  rw [show Contraction.Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block501.entry 7).lower = ((9639/50000) : ℚ) by rfl, show (Scalars.Block501.entry 7).upper = ((831/4000) : ℚ) by rfl, show (Scalars.Block501.entry 7).left = ((28464263/50000000) : ℚ) by rfl, show (Scalars.Block501.entry 7).right = ((60730651/100000000) : ℚ) by rfl, show min ((28464263/50000000) : ℚ) ((60730651/100000000) : ℚ) = ((28464263/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Contraction.Replay.pays (coordinates H Frame.Block006.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block006.cols Frame.Block006.before Frame.Block006.other
    sectors itemsPayload manualRows prior (Frame.Block006.other_actual H prior)
    sectors_checked items_checked ⟨row_3 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block075
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block076
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1)], (-770479/2500000)⟩,
  ⟨#[(1,1)], (75789/1000000)⟩,
  ⟨#[(1,1), (22,(1/10))], (76823/1000000)⟩,
  ⟨#[(1,1), (22,(21/100))], (80157/1000000)⟩,
  ⟨#[(1,1), (22,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (16,(1/10))], (76823/1000000)⟩,
  ⟨#[(2,1), (16,(21/100))], (80157/1000000)⟩,
  ⟨#[(2,1), (16,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (16,(1/2))], (96421/1000000)⟩,
  ⟨#[(2,1), (16,(3/4))], (7123/62500)⟩,
  ⟨#[(5,1)], (75789/1000000)⟩,
  ⟨#[(5,1), (17,(1/10))], (76823/1000000)⟩,
  ⟨#[(5,1), (17,(21/100))], (80157/1000000)⟩,
  ⟨#[(5,1), (17,(13/40))], (171299/2000000)⟩,
  ⟨#[(6,1)], (75789/1000000)⟩,
  ⟨#[(6,1), (18,(13/40))], (171299/2000000)⟩,
  ⟨#[(7,1)], (75789/1000000)⟩,
  ⟨#[(7,1), (18,(1/10))], (76823/1000000)⟩,
  ⟨#[(7,1), (18,(13/40))], (171299/2000000)⟩,
  ⟨#[(8,1)], (75789/1000000)⟩,
  ⟨#[(8,1), (19,(1/10))], (76823/1000000)⟩,
  ⟨#[(8,1), (19,(21/100))], (80157/1000000)⟩,
  ⟨#[(8,1), (19,(13/40))], (171299/2000000)⟩,
  ⟨#[(9,1)], (75789/1000000)⟩,
  ⟨#[(9,1), (19,(1/10))], (76823/1000000)⟩,
  ⟨#[(9,1), (19,(13/40))], (171299/2000000)⟩,
  ⟨#[(10,1)], (75789/1000000)⟩,
  ⟨#[(10,1), (20,(1/10))], (76823/1000000)⟩,
  ⟨#[(10,1), (20,(21/100))], (80157/1000000)⟩,
  ⟨#[(10,1), (20,(13/40))], (171299/2000000)⟩,
  ⟨#[(11,1)], (75789/1000000)⟩,
  ⟨#[(11,1), (20,(13/40))], (171299/2000000)⟩,
  ⟨#[(12,1)], (75789/1000000)⟩,
  ⟨#[(12,1), (21,(1/10))], (76823/1000000)⟩,
  ⟨#[(12,1), (21,(13/40))], (171299/2000000)⟩,
  ⟨#[(13,1)], (75789/1000000)⟩,
  ⟨#[(13,1), (21,(13/40))], (171299/2000000)⟩,
  ⟨#[(14,1)], (75789/1000000)⟩,
  ⟨#[(14,1), (22,(1/10))], (76823/1000000)⟩,
  ⟨#[(14,1), (22,(21/100))], (80157/1000000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(1/5))], (218313/1000000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(21/50))], (112247/500000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(13/20))], (23469/100000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,1)], (254989/1000000)⟩,
  ⟨#[(25,(125257/125000)), (26,-1)], (553271/1000000)⟩,
  ⟨#[(27,(132629/250000)), (28,-1)], (64623/500000)⟩,
  ⟨#[(31,(222861/500000)), (32,-1)], (6519/100000)⟩,
  ⟨#[(31,(132629/250000)), (32,-1)], (64623/500000)⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  decide +kernel

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (_prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  classical
  have key : P.row=20 := H.core
  have mark : P.repeats={0} := H.marked
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  have domain : P.Profile [0] (some 0) := by
    refine ⟨?_,mark⟩
    intro i hi
    change DiskCovering.N25.Lower.B16.Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have tr01 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=1) (c:=2) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr02 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=2) (c:=1) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr07 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=7) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr12 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=1) (b:=2) (c:=0) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr23 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=2) (b:=3) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr34 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=3) (b:=4) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr45 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=4) (b:=5) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr56 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=5) (b:=6) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr67 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=6) (b:=7) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have rim := (DiskCovering.N25.Lower.B16.Plane.Faces.row20 P key).1.rim
  simp only [Fin.sum_univ_seven] at rim
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 0) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 1) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 2) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 3) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 4) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 5) = (7 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 6) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 0 = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 1 = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 2 = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 3 = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 4 = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 5 = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 6 = (7 : Fin 10) by decide] at rim
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 7 0] at rim
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Contraction.Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.arc 1+(((-1 : ℚ) : ℝ)*P.arc 2+(((-1 : ℚ) : ℝ)*P.arc 3+(((-1 : ℚ) : ℝ)*P.arc 4+(((-1 : ℚ) : ℝ)*P.arc 5+(((-1 : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*P.arc 7))))))≤(((-770479/2500000) : ℚ) : ℝ)
    push_cast
    have h : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
      have original := P.double_arc_budget 0 domain.2
      simp only [Fin.sum_univ_eight] at original
      linarith only [original]
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.Y 0≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+((0 : ℚ) : ℝ)/2*P.arc 0 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((1/10) : ℚ) : ℝ)*P.arc 7)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((21/100) : ℚ) : ℝ)*P.arc 7)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((13/40) : ℚ) : ℝ)*P.arc 7)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1/10) : ℚ) : ℝ)*P.arc 1)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((1/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((21/100) : ℚ) : ℝ)*P.arc 1)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((13/40) : ℚ) : ℝ)*P.arc 1)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1/2) : ℚ) : ℝ)*P.arc 1)≤(((96421/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 4 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((3/4) : ℚ) : ℝ)*P.arc 1)≤(((7123/62500) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
      exact P.half_price 5 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.Y 2≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+((0 : ℚ) : ℝ)/2*P.arc 2 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 2 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 2+(((1/10) : ℚ) : ℝ)*P.arc 2)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 2 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 2+(((21/100) : ℚ) : ℝ)*P.arc 2)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 2 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 2+(((13/40) : ℚ) : ℝ)*P.arc 2)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 2 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.X 3≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 3+((0 : ℚ) : ℝ)/2*P.arc 3 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 3 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((13/40) : ℚ) : ℝ)*P.arc 3)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 3 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.Y 3≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 3+((0 : ℚ) : ℝ)/2*P.arc 3 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 3 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 3+(((1/10) : ℚ) : ℝ)*P.arc 3)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 3 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 3+(((13/40) : ℚ) : ℝ)*P.arc 3)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 3 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.X 4≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 4+((0 : ℚ) : ℝ)/2*P.arc 4 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 4 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1/10) : ℚ) : ℝ)*P.arc 4)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 4 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((21/100) : ℚ) : ℝ)*P.arc 4)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 4 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((13/40) : ℚ) : ℝ)*P.arc 4)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 4 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.Y 4≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 4+((0 : ℚ) : ℝ)/2*P.arc 4 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 4 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 4+(((1/10) : ℚ) : ℝ)*P.arc 4)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 4 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 4+(((13/40) : ℚ) : ℝ)*P.arc 4)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 4 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.X 5≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 5+((0 : ℚ) : ℝ)/2*P.arc 5 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 5 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1/10) : ℚ) : ℝ)*P.arc 5)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 5 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((21/100) : ℚ) : ℝ)*P.arc 5)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 5 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((13/40) : ℚ) : ℝ)*P.arc 5)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 5 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.Y 5≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 5+((0 : ℚ) : ℝ)/2*P.arc 5 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 5 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 5+(((13/40) : ℚ) : ℝ)*P.arc 5)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 5 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.X 6≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 6+((0 : ℚ) : ℝ)/2*P.arc 6 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 6 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1/10) : ℚ) : ℝ)*P.arc 6)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 6 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((13/40) : ℚ) : ℝ)*P.arc 6)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 6 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.Y 6≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 6+((0 : ℚ) : ℝ)/2*P.arc 6 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 6 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 6+(((13/40) : ℚ) : ℝ)*P.arc 6)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 6 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.X 7≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+((0 : ℚ) : ℝ)/2*P.arc 7 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1/10) : ℚ) : ℝ)*P.arc 7)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((21/100) : ℚ) : ℝ)*P.arc 7)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((1/5) : ℚ) : ℝ)*P.arc 7))))≤(((218313/1000000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
      exact P.dual_price 33 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((21/50) : ℚ) : ℝ)*P.arc 7))))≤(((112247/500000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
      exact P.dual_price 34 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((13/20) : ℚ) : ℝ)*P.arc 7))))≤(((23469/100000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
      exact P.dual_price 35 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((1 : ℚ) : ℝ)*P.arc 7))))≤(((254989/1000000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+((1 : ℚ) : ℝ)*P.arc 0 ≤ (((254989/1000000) : ℚ) : ℝ) := by
      exact P.dual_price 36 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((125257/125000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2)≤(((553271/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 5 tr02.2
    change (((125257/125000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((553271/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr07.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr23.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr23.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block076
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block077
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(31,(145959/200000)), (32,-1)], (30039/100000)⟩,
  ⟨#[(33,(222861/500000)), (34,-1)], (6519/100000)⟩,
  ⟨#[(33,(132629/250000)), (34,-1)], (64623/500000)⟩,
  ⟨#[(35,(222861/500000)), (36,-1)], (6519/100000)⟩,
  ⟨#[(35,(132629/250000)), (36,-1)], (64623/500000)⟩,
  ⟨#[(37,(222861/500000)), (38,-1)], (6519/100000)⟩,
  ⟨#[(37,(132629/250000)), (38,-1)], (64623/500000)⟩,
  ⟨#[(39,(222861/500000)), (40,-1)], (6519/100000)⟩,
  ⟨#[(39,(132629/250000)), (40,-1)], (64623/500000)⟩,
  ⟨#[(26,1), (28,1), (32,1), (34,1), (36,1), (38,1), (40,1)], 2⟩,
  ⟨#[(2,1), (3,1), (16,(1/2)), (29,(-9/50))], (10029/250000)⟩,
  ⟨#[(2,1), (3,1), (16,(3/4)), (29,(-7/50))], (72139/1000000)⟩,
  ⟨#[(2,1), (3,1), (16,(11/5)), (29,(-1/10))], (197879/1000000)⟩,
  ⟨#[(4,1), (5,1), (17,(1/4)), (31,(-3/50))], (105431/1000000)⟩,
  ⟨#[(4,1), (5,1), (17,(1/2)), (31,(-3/50))], (56863/500000)⟩,
  ⟨#[(4,1), (5,1), (17,(1/2)), (31,(-1/10))], (84169/1000000)⟩,
  ⟨#[(4,1), (5,1), (17,(3/4)), (31,(-7/50))], (72139/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,(1/4)), (33,(-3/100))], (129893/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,(1/4)), (33,(-3/50))], (105431/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,(1/2)), (33,(-3/50))], (56863/500000)⟩,
  ⟨#[(6,1), (7,1), (18,(1/2)), (33,(-1/10))], (84169/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,(3/4)), (33,(-3/50))], (63141/500000)⟩,
  ⟨#[(6,1), (7,1), (18,(3/4)), (33,(-1/10))], (3017/31250)⟩,
  ⟨#[(6,1), (7,1), (18,(3/4)), (33,(-7/50))], (72139/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,1), (33,(-1/10))], (111709/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(1/4)), (35,(-3/100))], (129893/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(1/4)), (35,(-3/50))], (105431/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(1/2)), (35,(-3/50))], (56863/500000)⟩,
  ⟨#[(8,1), (9,1), (19,(1/2)), (35,(-1/10))], (84169/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(3/4)), (35,(-3/50))], (63141/500000)⟩,
  ⟨#[(8,1), (9,1), (19,(3/4)), (35,(-1/10))], (3017/31250)⟩,
  ⟨#[(8,1), (9,1), (19,(3/4)), (35,(-7/50))], (72139/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,1), (35,(-1/10))], (111709/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,(1/4)), (37,(-3/100))], (129893/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,(1/4)), (37,(-3/50))], (105431/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,(1/2)), (37,(-3/50))], (56863/500000)⟩,
  ⟨#[(10,1), (11,1), (20,(1/2)), (37,(-1/10))], (84169/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,(3/4)), (37,(-3/50))], (63141/500000)⟩,
  ⟨#[(10,1), (11,1), (20,(3/4)), (37,(-1/10))], (3017/31250)⟩,
  ⟨#[(10,1), (11,1), (20,(3/4)), (37,(-7/50))], (72139/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,1), (37,(-1/10))], (111709/1000000)⟩,
  ⟨#[(12,1), (13,1), (21,(1/4)), (39,(-3/50))], (105431/1000000)⟩,
  ⟨#[(12,1), (13,1), (21,(1/2)), (39,(-3/50))], (56863/500000)⟩,
  ⟨#[(12,1), (13,1), (21,(1/2)), (39,(-1/10))], (84169/1000000)⟩,
  ⟨#[(12,1), (13,1), (21,(3/4)), (39,(-3/50))], (63141/500000)⟩,
  ⟨#[(12,1), (13,1), (21,(3/4)), (39,(-1/10))], (3017/31250)⟩,
  ⟨#[(12,1), (13,1), (21,(3/4)), (39,(-7/50))], (72139/1000000)⟩,
  ⟨#[(12,1), (13,1), (21,1), (39,(-1/10))], (111709/1000000)⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  decide +kernel

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (_prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  classical
  have key : P.row=20 := H.core
  have mark : P.repeats={0} := H.marked
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  have domain : P.Profile [0] (some 0) := by
    refine ⟨?_,mark⟩
    intro i hi
    change DiskCovering.N25.Lower.B16.Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have tr01 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=1) (c:=2) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr02 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=2) (c:=1) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr07 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=7) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr12 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=1) (b:=2) (c:=0) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr23 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=2) (b:=3) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr34 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=3) (b:=4) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr45 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=4) (b:=5) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr56 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=5) (b:=6) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr67 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=6) (b:=7) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have rim := (DiskCovering.N25.Lower.B16.Plane.Faces.row20 P key).1.rim
  simp only [Fin.sum_univ_seven] at rim
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 0) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 1) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 2) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 3) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 4) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 5) = (7 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 6) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 0 = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 1 = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 2 = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 3 = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 4 = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 5 = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 6 = (7 : Fin 10) by decide] at rim
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 7 0] at rim
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Contraction.Advance.paid_iff]
    change ((((145959/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3)≤(((30039/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 4 tr23.2
    change (((145959/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((30039/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr34.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr34.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr45.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr45.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr56.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr56.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr67.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr67.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7))))))≤((2 : ℚ) : ℝ)
    push_cast
    linarith only [rim]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((1/2) : ℚ) : ℝ)*P.arc 1+(((-9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2)))≤(((10029/250000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 1
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 1+P.Y 1+(((1/2) : ℚ) : ℝ)*P.arc 1-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2≤(((10029/250000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/4) : ℚ) : ℝ)*P.arc 1+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 1
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 1+P.Y 1+(((3/4) : ℚ) : ℝ)*P.arc 1-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/5) : ℚ) : ℝ)*P.arc 1+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2)))≤(((197879/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 25 1
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 1+P.Y 1+(((11/5) : ℚ) : ℝ)*P.arc 1-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2≤(((197879/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+((((1/4) : ℚ) : ℝ)*P.arc 2+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 2
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 2+P.Y 2+(((1/4) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.arc 2+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 2
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.arc 2+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 10 2
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+((((3/4) : ℚ) : ℝ)*P.arc 2+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 2
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 2+P.Y 2+(((3/4) : ℚ) : ℝ)*P.arc 2-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/4) : ℚ) : ℝ)*P.arc 3+(((-3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((129893/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/4) : ℚ) : ℝ)*P.arc 3-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((129893/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/4) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/2) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/2) : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 10 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+((1 : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/4) : ℚ) : ℝ)*P.arc 4+(((-3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((129893/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/4) : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((129893/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/4) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/2) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/2) : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 10 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+((1 : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/4) : ℚ) : ℝ)*P.arc 5+(((-3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((129893/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/4) : ℚ) : ℝ)*P.arc 5-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((129893/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/4) : ℚ) : ℝ)*P.arc 5+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/4) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/2) : ℚ) : ℝ)*P.arc 5+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/2) : ℚ) : ℝ)*P.arc 5+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 10 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.arc 5+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+((1 : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((1/4) : ℚ) : ℝ)*P.arc 6+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((1/4) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((1/2) : ℚ) : ℝ)*P.arc 6+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((1/2) : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 10 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+((1 : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block077
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block078
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(12,1), (13,1), (21,(3/2)), (39,(-1/10))], (73129/500000)⟩,
  ⟨#[(14,1), (15,1), (22,(1/4)), (27,(-1/10))], (38031/500000)⟩,
  ⟨#[(14,1), (15,1), (22,(3/4)), (27,(-7/50))], (72139/1000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(21/10)), (15,(11/10)), (16,(1/4)), (22,(1/4)), (25,(-257332039/1250000000))], (224082961/1250000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(21/10)), (15,(11/10)), (16,(1/2)), (22,(1/2)), (25,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(9/5)), (15,(4/5)), (16,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(21/10)), (15,(11/10)), (16,(17/20)), (22,(17/20)), (25,(-8207651/50000000))], (12728649/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(5/2)), (15,(3/2)), (16,(17/20)), (22,(17/20)), (25,(-4081637/25000000))], (7615913/25000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(3/2)), (15,(1/2)), (16,(5/4)), (22,(5/4)), (25,(-7857933/50000000))], (12350167/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(9/5)), (15,(4/5)), (16,(5/4)), (22,(5/4)), (25,(-9313911/62500000))], (35093053/125000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(11/10)), (15,(11/10)), (17,(1/2)), (22,(1/2)), (25,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(3/2)), (15,(3/2)), (17,(1/2)), (22,(1/2)), (25,(-18439881/100000000))], (25887019/100000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(4/5)), (15,(4/5)), (17,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(11/10)), (15,(11/10)), (17,(17/20)), (22,(17/20)), (25,(-8207651/50000000))], (12728649/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(3/2)), (15,(3/2)), (17,(17/20)), (22,(17/20)), (25,(-4081637/25000000))], (7615913/25000000)⟩,
  ⟨#[(0,(21/10)), (1,1), (2,1), (3,(21/10)), (16,(1/2)), (22,(1/2)), (25,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,(9/5)), (1,1), (2,1), (3,(9/5)), (16,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(3/2)), (1,1), (2,1), (3,(3/2)), (16,(5/4)), (22,(5/4)), (25,(-7857933/50000000))], (12350167/50000000)⟩,
  ⟨#[(0,(21/10)), (1,1), (2,1), (3,1), (4,(11/10)), (17,(1/2)), (22,(1/2)), (25,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,(9/5)), (1,1), (2,1), (3,1), (4,(4/5)), (17,(17/20)), (22,(17/20)), (25,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(21/10)), (1,1), (2,1), (3,1), (4,(11/10)), (17,(17/20)), (22,(17/20)), (25,(-8207651/50000000))], (12728649/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1), (8,1), (9,1), (10,1), (11,1), (12,1), (13,1), (14,1), (15,1)], 1⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(41,(1617619/6250000)), (42,(-48296291/50000000)), (75,(-1617619/6250000)), (76,(48296291/50000000))], 1⟩,
  ⟨#[(45,(4330127/5000000)), (46,(49999999/100000000)), (75,(-4330127/5000000)), (76,(-49999999/100000000))], 1⟩,
  ⟨#[(49,(-4330127/5000000)), (50,(49999999/100000000)), (75,(4330127/5000000)), (76,(-49999999/100000000))], 1⟩,
  ⟨#[(49,(-48296291/50000000)), (50,(1617619/6250000)), (75,(48296291/50000000)), (76,(-1617619/6250000))], 1⟩,
  ⟨#[(41,(35355339/50000000)), (42,(-35355339/50000000)), (77,(-35355339/50000000)), (78,(35355339/50000000))], 1⟩,
  ⟨#[(41,(4330127/5000000)), (42,(-49999999/100000000)), (77,(-4330127/5000000)), (78,(49999999/100000000))], 1⟩,
  ⟨#[(41,(48296291/50000000)), (42,(-1617619/6250000)), (77,(-48296291/50000000)), (78,(1617619/6250000))], 1⟩,
  ⟨#[(49,(-1617619/6250000)), (50,(48296291/50000000)), (77,(1617619/6250000)), (78,(-48296291/50000000))], 1⟩,
  ⟨#[(49,(-49999999/100000000)), (50,(4330127/5000000)), (77,(49999999/100000000)), (78,(-4330127/5000000))], 1⟩,
  ⟨#[(73,(-4330127/5000000)), (74,(-49999999/100000000)), (77,(4330127/5000000)), (78,(49999999/100000000))], 1⟩,
  ⟨#[(73,(-35355339/50000000)), (74,(-35355339/50000000)), (77,(35355339/50000000)), (78,(35355339/50000000))], 1⟩,
  ⟨#[(73,(-49999999/100000000)), (74,(-4330127/5000000)), (77,(49999999/100000000)), (78,(4330127/5000000))], 1⟩,
  ⟨#[(41,(35355339/50000000)), (42,(35355339/50000000)), (79,(-35355339/50000000)), (80,(-35355339/50000000))], 1⟩,
  ⟨#[(69,(49999999/100000000)), (70,(-4330127/5000000)), (79,(-49999999/100000000)), (80,(4330127/5000000))], 1⟩,
  ⟨#[(73,(-48296291/50000000)), (74,(1617619/6250000)), (79,(48296291/50000000)), (80,(-1617619/6250000))], 1⟩,
  ⟨#[(49,(35355339/50000000)), (50,(35355339/50000000)), (81,(-35355339/50000000)), (82,(-35355339/50000000))], 1⟩,
  ⟨#[(49,(49999999/100000000)), (50,(4330127/5000000)), (81,(-49999999/100000000)), (82,(-4330127/5000000))], 1⟩,
  ⟨#[(53,(-35355339/50000000)), (54,(35355339/50000000)), (81,(35355339/50000000)), (82,(-35355339/50000000))], 1⟩,
  ⟨#[(53,(-4330127/5000000)), (54,(49999999/100000000)), (81,(4330127/5000000)), (82,(-49999999/100000000))], 1⟩,
  ⟨#[(74,(-99999999/100000000)), (82,(99999999/100000000))], 1⟩,
  ⟨#[(73,(1617619/6250000)), (74,(-48296291/50000000)), (81,(-1617619/6250000)), (82,(48296291/50000000))], 1⟩,
  ⟨#[(54,(99999999/100000000)), (84,(-99999999/100000000))], 1⟩,
  ⟨#[(53,(-1617619/6250000)), (54,(48296291/50000000)), (83,(1617619/6250000)), (84,(-48296291/50000000))], 1⟩,
  ⟨#[(57,(-48296291/50000000)), (58,(-1617619/6250000)), (83,(48296291/50000000)), (84,(1617619/6250000))], 1⟩,
  ⟨#[(57,(-4330127/5000000)), (58,(-49999999/100000000)), (83,(4330127/5000000)), (84,(49999999/100000000))], 1⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  decide +kernel

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(41,(1617619/6250000)), (42,(-48296291/50000000)), (75,(-1617619/6250000)), (76,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 0)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 0) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(45,(4330127/5000000)), (46,(49999999/100000000)), (75,(-4330127/5000000)), (76,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 1)) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 0) 1 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(49,(-4330127/5000000)), (50,(49999999/100000000)), (75,(4330127/5000000)), (76,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 2)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 0) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(49,(-48296291/50000000)), (50,(1617619/6250000)), (75,(48296291/50000000)), (76,(-1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 2)) ((48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 0) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(41,(35355339/50000000)), (42,(-35355339/50000000)), (77,(-35355339/50000000)), (78,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(41,(4330127/5000000)), (42,(-49999999/100000000)), (77,(-4330127/5000000)), (78,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(41,(48296291/50000000)), (42,(-1617619/6250000)), (77,(-48296291/50000000)), (78,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(49,(-1617619/6250000)), (50,(48296291/50000000)), (77,(1617619/6250000)), (78,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(49,(-49999999/100000000)), (50,(4330127/5000000)), (77,(49999999/100000000)), (78,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(73,(-4330127/5000000)), (74,(-49999999/100000000)), (77,(4330127/5000000)), (78,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(73,(-35355339/50000000)), (74,(-35355339/50000000)), (77,(35355339/50000000)), (78,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(73,(-49999999/100000000)), (74,(-4330127/5000000)), (77,(49999999/100000000)), (78,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(41,(35355339/50000000)), (42,(35355339/50000000)), (79,(-35355339/50000000)), (80,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 2))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 2))) (point H (.site 0)) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 2) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(69,(49999999/100000000)), (70,(-4330127/5000000)), (79,(-49999999/100000000)), (80,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 7)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 7)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 2))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 2))) (point H (.site 7)) ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) (rod H (.central 2) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(73,(-48296291/50000000)), (74,(1617619/6250000)), (79,(48296291/50000000)), (80,(-1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 2))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 2))) (point H (.site 8)) ((48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 2) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(49,(35355339/50000000)), (50,(35355339/50000000)), (81,(-35355339/50000000)), (82,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 2)) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 3) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(49,(49999999/100000000)), (50,(4330127/5000000)), (81,(-49999999/100000000)), (82,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 2)) ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 3) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(53,(-35355339/50000000)), (54,(35355339/50000000)), (81,(35355339/50000000)), (82,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 3)) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 3) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(53,(-4330127/5000000)), (54,(49999999/100000000)), (81,(4330127/5000000)), (82,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 3)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 3) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(74,(-99999999/100000000)), (82,(99999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+(((99999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 8)) (0,(99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(99999999/100000000))≤1) (rod H (.central 3) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(73,(1617619/6250000)), (74,(-48296291/50000000)), (81,(-1617619/6250000)), (82,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 8)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 3) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(54,(99999999/100000000)), (84,(-99999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+(((-99999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) (0,(-99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(-99999999/100000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(53,(-1617619/6250000)), (54,(48296291/50000000)), (83,(1617619/6250000)), (84,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(57,(-48296291/50000000)), (58,(-1617619/6250000)), (83,(48296291/50000000)), (84,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(57,(-4330127/5000000)), (58,(-49999999/100000000)), (83,(4330127/5000000)), (84,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (_prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  classical
  have key : P.row=20 := H.core
  have mark : P.repeats={0} := H.marked
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  have domain : P.Profile [0] (some 0) := by
    refine ⟨?_,mark⟩
    intro i hi
    change DiskCovering.N25.Lower.B16.Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/2) : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((73129/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 23 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/2) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((73129/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((1/4) : ℚ) : ℝ)*P.arc 7+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7)))≤(((38031/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 5 7
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 7+P.Y 7+(((1/4) : ℚ) : ℝ)*P.arc 7-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((38031/500000) : ℚ) : ℝ) at h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((3/4) : ℚ) : ℝ)*P.arc 7+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 7
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 7+P.Y 7+(((3/4) : ℚ) : ℝ)*P.arc 7-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((72139/1000000) : ℚ) : ℝ) at h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((21/10) : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.Y 7+((((1/4) : ℚ) : ℝ)*P.arc 1+((((1/4) : ℚ) : ℝ)*P.arc 7+(((-257332039/1250000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((224082961/1250000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 0) 2 (224082961/1250000000) (96283/250000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((1/2) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((1/2) : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((224082961/1250000000) : ℚ) : ℝ)-(((96283/250000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((224082961/1250000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((21/10) : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 1+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-92004917/500000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((105168083/500000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((21/10) : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-8207651/50000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((12728649/50000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((5/2) : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-4081637/25000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((7615913/25000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.nine 1) 4 (7615913/25000000) (233951/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+((3 : ℚ) : ℝ)*P.Y 1))/2+((((7615913/25000000) : ℚ) : ℝ)-(((233951/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((7615913/25000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((3/2) : ℚ) : ℝ)*P.Y 1+((((1/2) : ℚ) : ℝ)*P.Y 7+((((5/4) : ℚ) : ℝ)*P.arc 1+((((5/4) : ℚ) : ℝ)*P.arc 7+(((-7857933/50000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((12350167/50000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12350167/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.Y 7+((((5/4) : ℚ) : ℝ)*P.arc 1+((((5/4) : ℚ) : ℝ)*P.arc 7+(((-9313911/62500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((35093053/125000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((11/10) : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 2+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-92004917/500000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))))≤(((105168083/500000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.X 2+((((3/2) : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 2+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-18439881/100000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))))≤(((25887019/100000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 1) 3 (25887019/100000000) (443269/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((25887019/100000000) : ℚ) : ℝ)-(((443269/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((25887019/100000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.X 2+((((4/5) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((11/10) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-8207651/50000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))))≤(((12728649/50000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.X 2+((((3/2) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-4081637/25000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))))≤(((7615913/25000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.nine 1) 4 (7615913/25000000) (233951/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((7615913/25000000) : ℚ) : ℝ)-(((233951/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((7615913/25000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((21/10) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((21/10) : ℚ) : ℝ)*P.Y 1+((((1/2) : ℚ) : ℝ)*P.arc 1+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-92004917/500000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))≤(((105168083/500000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((9/5) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((3/2) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((3/2) : ℚ) : ℝ)*P.Y 1+((((5/4) : ℚ) : ℝ)*P.arc 1+((((5/4) : ℚ) : ℝ)*P.arc 7+(((-7857933/50000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))≤(((12350167/50000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+((1 : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12350167/50000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((21/10) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((1/2) : ℚ) : ℝ)*P.arc 2+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-92004917/500000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((105168083/500000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((9/5) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.X 2+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((21/10) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-8207651/50000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((12728649/50000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((1 : ℚ) : ℝ)
    push_cast
    have h : 1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤1 := by
      linarith only [hw]
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((-1 : ℚ) : ℝ)
    push_cast
    have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
      linarith only [hw]
    linarith only [h]
  · exact row_23 H
  · exact row_24 H
  · exact row_25 H
  · exact row_26 H
  · exact row_27 H
  · exact row_28 H
  · exact row_29 H
  · exact row_30 H
  · exact row_31 H
  · exact row_32 H
  · exact row_33 H
  · exact row_34 H
  · exact row_35 H
  · exact row_36 H
  · exact row_37 H
  · exact row_38 H
  · exact row_39 H
  · exact row_40 H
  · exact row_41 H
  · exact row_42 H
  · exact row_43 H
  · exact row_44 H
  · exact row_45 H
  · exact row_46 H
  · exact row_47 H

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block078
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block079
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨574, r"1p!k,2j~R82LuBE92*!2bz;MDP:2Bq!LAPhy/6]7Y6Nc$+tyh4ER@ZDYKu)_DC?@@#16b6:%shahM*-TVx533:b~Idxr*&G0c.r6FYt6^kp.!evejOPJox_xc-5(0[^H8@$6yOauedx^V!KNEY5]2841f+)x5MawKnElMC.TB907ei-3rblk:-S$%8UR/TpaK-h=cJMG3s@p~?Z-=o8h_?-0iXgFv;YR^#1muyE+A9@Q~:k.fEJXp0-mB*J~RNZf_]=YX:6.^1Gs/KZZ!b0Ws0O38Ds#ouh-?@UwwE#1wbgZ6o3Q*-vfZxwqO.=5(%Q#2C/AVCWHZNBQOPsEC2!kM/fnYONP+?fC~r#U.&]*fGj^y0I:p*0:mb!3lN%?[ojM_FRusr19*rF0)hah1%L(s79j*MScDM3Vhn/,DN^^zTOq@qVhU0Kh$&0~P0gSMhY/t.7SMAXScE[8Vgz#l4%/!0TVd2lVgs=OfCWqeKnnm2Lx^hk;mG?mAb:5v0syfN"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block079
end
