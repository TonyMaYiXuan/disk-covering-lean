module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block025
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block026
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block025
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block026

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block056

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block025.entry ++
  (List.finRange 12).map Scalars.Block026.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block025.checked j
  · rw [← hj]; exact Scalars.Block026.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨391,
    "1c 2 3 g 0 j 37 2 3 o @6,5 w @6,5 14 @6,5 1c @6,3 8 7 7 1 1k 1l 37 0 n 7 8 7 8 @a,9 9 @a,9 a @a,7 1 4 0 l 0 8 k 38 @8,3 m @8,7 s @8,7 t @8,7 10 \
      @8,7 11 @8,7 18 @8,7 19 @8,7 1g @8,6 1 l 0 7 j @8,4 m @8,7 s @8,7 t @8,7 u @8,7 10 @8,7 11 @8,7 17 @8,7 18 @8,7 19 @8,7 1a @8,7 1f @8,7 1g @8,7 \
      1n @8,7 1o @8,4 8 8 b 1 1m 1n 38 0 o 8 8 8 c @a,9 d @a,9 e @a,7 2 4 g 0 k 39 2 4 o @6,5 w @6,5 14 @6,5 1c @6,3 8 9 f 1 1o 1p 39 0 p 9 8 9 g @a,9 \
      h @a,9 i @a,9 j @a,7 1 5 0 m 0 a l 3a"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block004.before Frame.Block004.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block004.cols Frame.Block004.before Frame.Block004.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.pays (coordinates H Frame.Block004.cols) data := by
  exact Cert.soundWithManual H Frame.Block004.cols Frame.Block004.before Frame.Block004.other
    sectors itemsPayload manualRows prior (Frame.Block004.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block056
