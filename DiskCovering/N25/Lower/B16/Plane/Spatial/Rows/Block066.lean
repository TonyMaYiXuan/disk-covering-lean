module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block034
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block035
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block034
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block035

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block066

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block034.entry ++
  (List.finRange 12).map Scalars.Block035.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block034.checked j
  · rw [← hj]; exact Scalars.Block035.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨401,
    "1c 8 3 1 1 1c 1d 33 0 j 3 8 3 2 @a,7 1 2 0 c 0 4 i 34 @8,3 i @8,7 j @8,7 k @8,7 q @8,7 r @8,7 s @8,6 1 1d 0 3 h @8,4 1e @8,7 1l @8,7 1m @8,7 1t \
      @8,7 21 @8,7 29 @8,4 8 4 3 1 1e 1f 34 0 k 4 8 4 4 @a,9 5 @a,7 2 2 8 0 i 35 2 2 g @6,5 o @6,3 8 5 6 1 1g 1h 35 0 l 5 8 5 7 @a,9 8 @a,9 9 @a,9 a \
      @a,7 1 3 0 t 0 6 j 36 @8,3 10 @8,7 11 @8,7 18 @8,7 19 @8,6 1 e 0 5 i @8,4 l @8,7 m @8,7 n @8,7 t @8,7 u @8,4 8 6 b 1 1i 1j 36 0 m 6 8 6 c @a,7 2 \
      3 o 0 j 37 2 3 w @6,5 14 @6,3 8 7 d 1 1k 1l 37 0 n 7 8 7 e @a,7 1 4 0 l 0 8 k 38 @8,3 s @8,7 t @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block066
