module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block016
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block017
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block020
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block021
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block022
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block016
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block017
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block020
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block021
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block022

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block049

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block016.entry ++
  (List.finRange 12).map Scalars.Block017.entry ++
  (List.finRange 12).map Scalars.Block020.entry ++
  (List.finRange 12).map Scalars.Block021.entry ++
  (List.finRange 12).map Scalars.Block022.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block016.checked j
  · rw [← hj]; exact Scalars.Block017.checked j
  · rw [← hj]; exact Scalars.Block020.checked j
  · rw [← hj]; exact Scalars.Block021.checked j
  · rw [← hj]; exact Scalars.Block022.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨349,
    "1c 7 5 q 1g 1h 35 4n 5 7 5 3 @8,7 r @8,5 b 6 0 4o 9 6 1 36 4o 4p m 6 7 6 s 1i 1j 36 4p @8,3 t @8,5 b 7 0 4q 9 7 1 37 4q 4r n 7 7 7 u 1k 1l 37 4r \
      @8,3 8 @8,7 v @8,5 b 8 0 4s 9 8 1 38 4s 4t o 8 7 8 w 1m 1n 38 4t @8,3 x @8,7 y @8,7 z @8,7 10 @8,7 11 @8,7 12 @8,7 13 @8,5 b 9 0 4u b 9 1 4u 9 9 \
      0 39 4u 4v p 9 9 9 1 @8,7 2 @8,5 7 9 e 1o 1p 39 4v @8,3 14 @8,7 15 @8,7 16 @8,7 17 @8,7 18 @8,7 19 @8,5 b a 0 4w b a 1 4w 9 a 1 3a 4w 4x q a 9 a \
      2 @8,5 7 a 1a 1q 1r 3a 4x @8,3 h @8,7 1b @8,7 1c @8,7 1d @8,7 1e @14,d b b 0 4y b b 1 4y 9 b 1 3b 4y 4z r b"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block049
