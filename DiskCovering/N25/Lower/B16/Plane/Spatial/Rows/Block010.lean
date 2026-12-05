module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block003

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block010

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block003.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block003.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨429,
    "1c 1 7 1 v 0 d l 3d @8,3 10 @8,7 12 @8,7 13 @8,7 1b @8,7 1j @8,7 1r @8,7 2l @8,7 2m @8,4 2 7 g 0 m 3e 8 f 7 1 21 22 3e 0 -1 f 5 0 8 1njchr 1njchs \
      0 3f 17 18 23 24 @b,3 sr5nn tro8w yo5v 3pyj4 @c,a -yo5v @c,6 3 2 0 1 0 8 3f 3g 5 2 8 @u,2 @m,2 3h 1f 1g @w,3 2 8 0 @1k,2 @b,5 3 3 0 1 2 8 3h 3i \
      3 4 @8,6 5 3 8 -tro8v @q,1 2kt5b 2z60w 3j 1j 1k @13,3 3 8 -l1scr tro8w l1scr @2,1 @c,5 @w,3 4 3 8 3j 3k 5 4 8 -sr5nn @2v,3 3l 1n 1o @w,3 4 8 \
      -1njchr @3i,2 @b,8 @n,2 @36,2 @c,5 3 4 0 @f,3 3l 3m 5 5 @1r,3 @2,2 3n 1r 1s @w,3 5 @2f,3 -2kt5b 2z60w @c,5 @w,3 6 5 8 3n 3o 5 6 8 0 @1s,2 3p 1v \
      1w @v,3 6 @4d,3 @1t,2 @c,5 3 3 0 3 6 8 3p 3q 3 4 @8,6 a 0 1 2 o w q a 0 2 8 q 3i 3g a 0 6 7 s 16 u @7,3 8 s 3q 3g a 2 3 8 y 3k 3i a 3 4 8 10 3m \
      3k a 4 5 8 12 3o 3m a 5 6 8 14 3q 3o 3 9 0 0 0 1 n o 3 a @8,7 b @8,7 e @8,7 g @8,7 h @8,3 2 p q 3 i @8,6"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block010
