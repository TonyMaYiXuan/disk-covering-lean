module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block016
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block016

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block041

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block016.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block016.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨365,
    "1c 2 2 8 0 i 35 2 2 g @6,5 o @6,5 w @6,5 14 @6,3 8 5 3 1 1g 1h 35 0 -1 5 8 5 4 @a,7 1 3 0 e 0 6 j 36 @8,3 k @8,7 m @8,7 s @8,7 t @8,7 u @8,7 10 \
      @8,7 11 @8,7 12 @8,7 18 @8,7 19 @8,7 1a @8,7 1g @8,7 1h @8,7 1i @8,7 1o @8,7 1w @8,7 1x @8,7 24 @8,6 1 e 0 5 i @8,4 f @8,7 k @8,7 l @8,7 m @8,7 \
      n @8,7 t @8,7 u @8,7 v @8,7 10 @8,7 11 @8,7 12 @8,7 19 @8,4 2 3 8 0 j 37 2 3 g @6,5 o @6,5 w @6,5 14 @6,5 1c @6,5 1k @6,5 1s @6,3 8 7 5 1 1k 1l \
      37 0 n 7"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block041
