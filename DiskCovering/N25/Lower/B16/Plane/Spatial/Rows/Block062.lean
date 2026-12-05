module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block026
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block027
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block030
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block031
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block032
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block026
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block027
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block030
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block031
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block032

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block062

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block026.entry ++
  (List.finRange 12).map Scalars.Block027.entry ++
  (List.finRange 12).map Scalars.Block030.entry ++
  (List.finRange 12).map Scalars.Block031.entry ++
  (List.finRange 12).map Scalars.Block032.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block026.checked j
  · rw [← hj]; exact Scalars.Block027.checked j
  · rw [← hj]; exact Scalars.Block030.checked j
  · rw [← hj]; exact Scalars.Block031.checked j
  · rw [← hj]; exact Scalars.Block032.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨353,
    "1c 7 8 0 1m 1n 38 4t 8 7 8 w @8,7 1 @8,7 x @8,5 b 9 0 4u b 9 1 4u 9 9 0 39 4u 4v p 9 9 9 1 @8,7 2 @8,5 7 9 3 1o 1p 39 4v @8,3 y @8,7 6 @8,7 z \
      @8,7 10 @8,7 11 @8,7 12 @8,7 13 @8,7 14 @8,5 b a 0 4w 9 a 1 3a 4w 4x q a 7 a 15 1q 1r 3a 4x @8,3 8 @8,7 16 @g,d b b 0 4y b b 1 4y 9 b 1 3b 4y 4z \
      r b 9 b 2 @8,5 7 b 9 1s 1t 3b 4z @8,3 c @8,7 d @8,7 17 @8,7 e @8,7 18 @8,7 19 @8,7 1a @8,7 1b @8,5 b c 0 50 b c 1 50 9 c 1 3c 50 51 s c 9 c 2 \
      @8,5 7 c 1c 1u 1v 3c 51 @8,3 1d @8,7 1e @8,5 b d 0 52 9 d 1 3d 52 53 t d 7 d 1f 1w 1x 3d 53 @8,3 k @8,5"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block062
