module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block012
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block015
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block012
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block015

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block035

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block012.entry ++
  (List.finRange 12).map Scalars.Block015.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block012.checked j
  · rw [← hj]; exact Scalars.Block015.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨813,
    "1c 7 c g 1u 1v 3c 4j c b d 0 4k 9 d 0 3d 4k 4l -1 d 7 d h 1w 1x 3d 4l @8,3 i @8,6 e j 1y 1z 3e 4n e 7 e k @8,7 l @8,7 m @8,6 f n 20 21 3f 4p f 7 \
      f 3 @8,5 6 0 0 0 1 -1njchr 1njchs 0 7 p o p o 16 17 1a 1b 24 25 @j,4 2 l1scr tro8w @2,2 8 h f h q 16 17 1e 1f @k,5 1 2 0 @14,2 @13,4 u 1a 1b \
      @j,6 1 0 2 -l1scr tro8w @2,2 3 5 4 5 @13,5 26 27 @k,9 @1n,9 @k,b @1o,4 @k,g j 51 50 51 @k,b 8 0 1njchr @2r,1 @27,4 3g 16 17 22 23 @j,a @26,4 \
      @j,c -ms81j @i,1 1j0701 @13,f 2 8 @12,2 0 @j,4 3i 1e 1f @j,c @1m,4 @j,c @1k,2 @1o,2 @13,d 2 0 7 @72,3 @13,4 s 16 17 1y 1z 28 29 6 0 3 2 3 @6i,3 \
      @j,4 w 1e 1f 1i 1j 2a 2b 6 0 4 3 4 @1m,4 l t k t y 1i 1j 1m 1n 2c 2d @k,9 @26,4 @k,g @1o,4 @k,b 8 -1j0701 @k,7 3k 1i 1j 22 23 @k,7 @7m,8 @k,a 4 \
      @72,8 3m 1m 1n @j,c @1m,4 @j,9 @v,3 @2q,2 ms81j @3u,5 10 1m 1n 1q 1r 2e 2f @k,9 @1n,4 @k,g @1o,4 @k,b 8 @61,7 @27,5 @j,5 5 @3t,3 @dm,6 3o 1q 1r \
      @k,d @4d,4 @k,9 6 5 6 @25,2 @29,2 @3b,4 12 1q 1r 1u 1v 2g 2h @k,9 @3b,4 @k,g @28,4 @k,b 8 @26,2 @er,6 @28,5 @k,b @2s,9 @k,5 6 8 @az,7 3q 1u 1v \
      @j,6 7 6 7 @do,4 @3b,4 14 1u 1v 1y 1z 2i 2j @k,9 @3b,4 @k,g @1o,4 @k,7"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block035
