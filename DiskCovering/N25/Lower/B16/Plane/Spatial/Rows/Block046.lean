module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block018
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block018

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block046

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block018.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block018.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨420,
    "1c 2 7 g 0 n 3f 2 7 o @6,5 w @6,5 14 @6,3 8 f 1 1 20 21 3f 0 -1 f 5 0 8 1njchr 1njchs 0 3g 16 17 22 23 @b,3 sr5nn tro8w yo5v 3pyj4 @c,5 3 3 0 1 0 \
      8 3g 3h 5 2 8 @i,2 @m,2 3i 1e 1f @w,3 2 8 0 @18,2 @b,5 @v,4 2 8 3i 3j 5 3 8 -tro8v @i,1 2kt5b 2z60w 3k 1i 1j @v,3 3 8 -l1scr tro8w l1scr @2,1 \
      @c,5 3 4 0 3 3 8 3k 3l 3 5 @8,6 5 4 8 -sr5nn @2j,3 3m 1m 1n @14,3 4 8 -1njchr @36,2 @b,5 3 4 0 4 4 8 3m 3n 5 5 @1n,3 @2,2 3o 1q 1r @k,5 @f,3 3o \
      3p 5 6 8 0 @14,2 3q 1u 1v @1e,3 6 @3p,3 @1s,2 @c,5 @v,3 6 6 8 3q 3r 5 7 8 @30,2 @1f,2 3s 1y 1z @w,3 7 8 @3o,2 @3s,2 @c,5 @w,3 2 7 8 3s 3t 3 5 \
      @8,6 a 0 2 8 r 3j 3h a 0 7 8 t 3t 3h a 2 3 8 x 3l 3j a 3 4 8 z 3n 3l a 4 5 8 11 3p 3n a 5 6 8 13 3r 3p a 6 7 8 15 3t 3r 3 e 0 0 0 1 o p 3 f @8,7 \
      h @8,3 2 q r 3 i @8,7 j @8,7 k @8,7 l @8,7 m @8,7 n @8,7 e 0 2 0 7 s t @20,4 1 2 u v @g,3 3 2 3 w x 3 a 0 4 3 4 y z 3 b @8,6"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block046
