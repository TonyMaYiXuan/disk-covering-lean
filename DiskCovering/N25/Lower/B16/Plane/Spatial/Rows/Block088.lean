module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block043
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block044
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block043
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block044

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block088

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block043.entry ++
  (List.finRange 12).map Scalars.Block044.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block043.checked j
  · rw [← hj]; exact Scalars.Block044.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨375,
    "1c 2 5 o 0 k 38 2 5 w @6,5 14 @6,5 1c @6,5 1k @6,5 1s @6,5 20 @6,5 28 @6,5 2g @6,3 8 b b 1 1r 1s 38 0 -1 b 8 b c @a,9 d @a,9 e @a,7 1 6 0 e 0 c l \
      39 @8,3 f @8,7 i @8,7 j @8,7 k @8,7 l @8,7 m @8,7 n @8,7 r @8,7 s @8,7 t @8,7 u @8,7 v @8,7 10 @8,7 11 @8,7 12 @8,7 13 @8,7 18 @8,7 19 @8,7 1a \
      @8,7 1g @8,7 1h @8,7 1n @8,7 1o @8,7 1p @8,7 1v @8,7 1w @8,7 22 @8,7 23 @8,7 24 @8,7 2a @8,7 2b @8,6 1 e 0 b k @8,4 f @8,7 i @8,4"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block088
