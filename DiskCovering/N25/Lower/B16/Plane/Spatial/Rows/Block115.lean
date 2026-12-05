module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block053
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block057
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block058
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block059
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block053
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block057
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block058
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block059

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block115

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block053.entry ++
  (List.finRange 12).map Scalars.Block057.entry ++
  (List.finRange 12).map Scalars.Block058.entry ++
  (List.finRange 12).map Scalars.Block059.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block053.checked j
  · rw [← hj]; exact Scalars.Block057.checked j
  · rw [← hj]; exact Scalars.Block058.checked j
  · rw [← hj]; exact Scalars.Block059.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨349,
    "1c 7 8 n 1l 1m 35 4q 8 7 8 o @8,7 p @8,5 b 9 0 4r b 9 1 4r 9 9 0 36 4r 4s p 9 9 9 3 @8,5 7 9 q 1n 1o 36 4s @8,3 1 @8,7 2 @8,7 3 @8,7 r @8,7 s \
      @8,7 t @8,5 b a 0 4t b a 1 4t 9 a 1 37 4t 4u q a 9 a 2 @8,5 7 a u 1p 1q 37 4u @8,3 v @8,7 w @8,7 x @8,5 b b 0 4v b b 1 4v 9 b 0 38 4v 4w r b 9 b \
      1 @8,7 3 @8,5 7 b y 1r 1s 38 4w @8,3 z @8,7 10 @8,7 11 @8,5 b c 1 4x 9 c 2 39 4x 4y s c 7 c 12 1t 1u 39 4y @8,3 13 @8,7 14 @8,7 15 @8,5 b d 0 4z \
      b d 1 4z 9 d 0 3a 4z 50 t d 9 d 1 @8,7 3 @8,5 7 d 9 1v 1w 3a 50 @8,3 16 @8,7 17 @8,7 18 @8,7 a @8,7 19 @8,5"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block115
