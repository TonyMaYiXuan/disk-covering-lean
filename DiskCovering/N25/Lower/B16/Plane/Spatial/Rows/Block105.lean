module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block052
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block052

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block105

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block052.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block052.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨373,
    "1c 1 3 0 2c 0 6 i 33 1 3 1 e 0 5 h @8,4 f @8,7 j @8,7 k @8,7 l @8,7 m @8,7 n @8,7 s @8,7 t @8,7 u @8,7 v @8,7 10 @8,7 11 @8,7 12 @8,7 18 @8,7 19 \
      @8,7 1a @8,7 1g @8,7 1o @8,4 2 3 8 0 i 34 2 3 g @6,5 o @6,5 w @6,5 14 @6,5 1c @6,5 1k @6,5 1s @6,5 20 @6,3 8 7 9 1 1j 1k 34 0 -1 7 8 7 a @a,9 b \
      @a,7 1 4 0 e 0 8 j 35 @8,3 f @8,7 j @8,7 k @8,7 l @8,7 m @8,7 n @8,7 s @8,7 t @8,7 u @8,7 v @8,7 10 @8,7 11 @8,7 12 @8,7 13 @8,7 18 @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block105
