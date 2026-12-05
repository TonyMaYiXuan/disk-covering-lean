module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block033
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block034
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block033
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block034

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block065

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block033.entry ++
  (List.finRange 12).map Scalars.Block034.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block033.checked j
  · rw [← hj]; exact Scalars.Block034.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨410,
    "1c 5 0 7 0 1njchr 1njchs s 16 17 1y 1z 5 1 2 @a,2 0 u 1a 1b 1e 1f 5 2 3 @b,3 w 1e 1f 1i 1j 5 3 4 tro8v @b,1 2kt5b 2z60w y 1i 1j 1m 1n 5 4 5 -yo5v \
      3pyj4 sr5nn tro8w 10 1m 1n 1q 1r 5 5 6 -sr5nn @a,1 yo5v @e,1 12 1q 1r 1u 1v 5 6 7 -2kt5b @y,1 -tro8v @12,1 14 1u 1v 1y 1z 1 0 0 1d 0 0 g 30 @8,3 \
      1e @8,7 1l @8,7 1m @8,7 1t @8,7 21 @8,7 29 @8,6 1 c 0 f n @8,4 i @8,7 j @8,7 k @8,7 q @8,7 r @8,7 s @8,4 8 0 3 1 16 17 30 0 g 0 8 0 4 @a,9 5 \
      @a,9 6 @a,7 2 0 1c 0 g 31 2 0 1k @6,5 1s @6,5 20 @6,5 28 @6,3 8 1 7 1 18 19 31 0 h 1 8 @2,3 @a,6 1 1 0 1q 0 2 h 32 @8,3 1r @8,7 26 @8,6 1 1q 0 1 \
      g @8,4 1r @8,7 1y @8,7 26 @8,4 8 2 9 0 1a 1b 32 0 -1 2 2 1 1c 0 h 33 2 1 1k @6,5 1s @6,5 20 @6,5 28 @6,3 8 3 a 1 1c 1d 33 0 j 3 8 3 b @a,9 c @a,7"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block065
