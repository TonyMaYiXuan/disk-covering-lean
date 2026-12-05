module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block016
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block016

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block040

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

private def itemsPayload : CompactData.Payload := ⟨383,
    "1c 1 1 0 2b 0 2 h 32 @8,3 2v @8,6 1 19 0 1 g @8,4 1f @8,7 2b @8,7 2v @8,4 2 1 o 0 h 33 2 1 14 @6,5 1k @6,3 8 3 1 1 1c 1d 33 0 j 3 8 3 2 @a,7 1 2 \
      0 c 0 4 i 34 @8,3 d @8,7 i @8,7 j @8,7 k @8,7 l @8,7 q @8,7 r @8,7 s @8,7 t @8,7 y @8,7 z @8,7 15 @8,7 16 @8,7 17 @8,6 1 q 0 3 h @8,4 r @8,7 x \
      @8,7 y @8,7 z @8,7 15 @8,7 16 @8,7 17 @8,7 1d @8,7 1e @8,7 1l @8,7 1m @8,7 1s @8,7 1t @8,7 1u @8,7 20 @8,7 21 @8,7 28 @8,7 29 @8,7 2a @8,7 2h \
      @8,7 2p @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block040
