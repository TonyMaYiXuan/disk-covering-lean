module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block044
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block045
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block044
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block045

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block091

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block044.entry ++
  (List.finRange 12).map Scalars.Block045.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block044.checked j
  · rw [← hj]; exact Scalars.Block045.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨444,
    "1c 2 7 14 0 m 3c 2 7 1c @6,3 8 f 6 1 1z 20 3c 0 -1 f 8 f 7 @a,9 8 @a,9 9 @a,9 a @a,9 b @a,9 c @a,9 d @a,9 e @a,7 5 0 8 1njchr 1njchs 0 3d 15 16 \
      21 22 @b,3 sr5nn tro8w yo5v 3pyj4 @c,5 3 2 0 1 0 8 3d 3e 3 3 @8,6 5 2 8 @q,2 @u,2 3f 1d 1e @14,3 2 8 0 @1g,2 @b,5 @v,4 2 8 3f 3g 3 4 @8,6 5 3 8 \
      -tro8v @q,1 2kt5b 2z60w 3h 1h 1i @13,3 3 8 -l1scr tro8w l1scr @2,1 @c,5 @w,3 3 3 8 3h 3i 3 5 @8,6 5 4 8 -sr5nn @2z,3 3j 1l 1m @14,3 4 8 -1njchr \
      @3m,2 @b,5 3 4 0 4 4 8 3j 3k 5 5 @1n,3 @2,2 3l 1p 1q @v,3 5 @2b,3 -2kt5b 2z60w @c,5 @w,3 @f,3 3l 3m 5 6 8 0 @1g,2 3n 1t 1u @v,3 6 @49,3 @24,2 \
      @c,5 @v,3 6 6 8 3n 3o 5 7 8 @3c,2 @1r,2 3p 1x 1y @w,3 7 8 @40,2 @1t,2 @c,5 @w,3 2 7 8 3p 3q 3 5 @8,6 a 0 2 8 q 3g 3e a 0 7 8 s 3q 3e a 2 3 8 w \
      3i 3g a 3 4 8 y 3k 3i a 4 5 8 10 3m 3k a 5 6 8 12 3o 3m a 6 7 8 14 3q 3o 3 9 0 0 0 1 n o 3 d @8,7 i @8,7 e @8,3 2 p q 3 f @8,6"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block091
