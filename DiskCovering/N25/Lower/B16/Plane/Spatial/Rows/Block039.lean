module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block016
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block016

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block039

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

private def itemsPayload : CompactData.Payload := ⟨401,
    "1c 5 4 5 -tro8v 1njchs 2kt5b 2z60w 10 1m 1n 1q 1r 5 5 6 -2kt5b @a,1 tro8v @e,1 12 1q 1r 1u 1v @c,3 -sr5nn tro8w yo5v 3pyj4 @c,6 6 7 @c,2 -yo5v \
      @c,1 14 1u 1v 1y 1z @c,3 @10,2 @1e,2 @c,5 1 0 0 q 0 0 g 30 @8,3 r @8,7 x @8,7 y @8,7 z @8,7 15 @8,7 16 @8,7 17 @8,7 1d @8,7 1e @8,7 1l @8,7 1m \
      @8,7 1s @8,7 1t @8,7 1u @8,7 20 @8,7 21 @8,7 28 @8,7 29 @8,7 2a @8,7 2h @8,7 2p @8,6 1 c 0 f n @8,4 d @8,7 i @8,7 j @8,7 k @8,7 l @8,7 q @8,7 r \
      @8,7 s @8,7 t @8,7 y @8,7 z @8,7 15 @8,7 16 @8,7 17 @8,4 2 0 o 0 g 31 2 0 14 @6,5 1k @6,3 8 @r,3 18 19 31 0 h 1 1 1 0 19 0 2 h 32 @8,3 1f @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block039
