module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block053
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block054
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block053
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block054

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block110

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block053.entry ++
  (List.finRange 12).map Scalars.Block054.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block053.checked j
  · rw [← hj]; exact Scalars.Block054.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨419,
    "1c 1 7 1 k 0 d l 3b @8,3 l @8,7 m @8,7 s @8,7 t @8,7 u @8,7 10 @8,7 11 @8,7 12 @8,7 18 @8,7 19 @8,7 1a @8,7 1g @8,7 1h @8,7 1n @8,7 1o @8,7 1r \
      @8,7 1v @8,7 1w @8,7 23 @8,7 2c @8,4 2 7 8 0 m 3c 2 7 g @6,5 o @6,5 w @6,5 14 @6,3 8 f b 1 1z 20 3c 0 -1 f 8 f c @a,7 5 0 8 1njchr 1njchs 0 3d \
      15 16 21 22 @b,3 sr5nn tro8w yo5v 3pyj4 @c,5 3 2 0 1 0 8 3d 3e 3 3 @8,6 5 2 8 @q,2 @u,2 3f 1d 1e @14,3 2 8 0 @1g,2 @b,5 @v,4 2 8 3f 3g 3 4 @8,6 \
      5 3 8 -tro8v @q,1 2kt5b 2z60w 3h 1h 1i @13,3 3 8 -l1scr tro8w l1scr @2,1 @c,5 @w,3 3 3 8 3h 3i 5 4 8 -sr5nn @2r,3 3j 1l 1m @w,3 4 8 -1njchr \
      @3e,2 @b,5 @v,3 4 4 8 3j 3k 5 5 @1f,3 @2,2 3l 1p 1q @k,5 @f,3 3l 3m 3 5 @8,6 5 6 8 0 @1c,2 3n 1t 1u @1m,3 6 @3x,3 @20,2 @c,5 3 4 0 6 6 8 3n 3o"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block110
