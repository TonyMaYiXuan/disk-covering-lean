module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block063
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block064
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block063
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block064

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block127

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block063.entry ++
  (List.finRange 12).map Scalars.Block064.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block063.checked j
  · rw [← hj]; exact Scalars.Block064.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨391,
    "1c 8 b a 1 1r 1s 38 0 r b 8 b b @a,9 c @a,7 1 6 0 e 0 c l 39 @8,3 f @8,7 j @8,7 k @8,7 l @8,7 m @8,7 n @8,7 r @8,7 s @8,7 t @8,7 u @8,7 10 @8,7 \
      11 @8,7 12 @8,7 18 @8,7 19 @8,7 1a @8,7 1b @8,7 1f @8,7 1g @8,7 1h @8,7 1n @8,7 1o @8,7 1v @8,6 1 d 0 b k @8,4 e @8,7 f @8,7 j @8,7 k @8,7 l \
      @8,7 m @8,7 s @8,7 t @8,7 u @8,7 10 @8,7 11 @8,7 12 @8,7 17 @8,7 18 @8,7 19 @8,7 1a @8,7 1f @8,7 1g @8,7 1h @8,7 1i @8,4"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block127
