module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block027
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block032
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block033
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block027
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block032
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block033

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block063

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block027.entry ++
  (List.finRange 12).map Scalars.Block032.entry ++
  (List.finRange 12).map Scalars.Block033.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block027.checked j
  · rw [← hj]; exact Scalars.Block032.checked j
  · rw [← hj]; exact Scalars.Block033.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨671,
    "1a 7 d g 1w 1x 3d 53 d 7 d h @8,7 9 @8,5 b e 1 54 9 e 2 3e 54 55 u e 7 e i 1y 1z 3e 55 @8,3 j @8,7 k @8,7 l @8,7 m @8,7 n @8,5 b f 0 56 b f 1 56 \
      9 f 1 3f 56 57 v f 9 f 3 @8,7 2 @8,5 7 f o 20 21 3f 57 @8,3 p @8,7 q @8,5 6 0 1 0 2 -l1scr tro8w @2,2 7 p o p q 16 17 1e 1f 26 27 6 0 4 3 4 \
      1j0701 1njchs -ms81j @2,1 l t k t y 1i 1j 1m 1n 2c 2d @k,9 3 5 4 5 @k,b 8 @1o,8 3k 1i 1j 22 23 @k,5 4 8 0 1njchr @13,1 8 h f h 3m 1m 1n @j,6 5 \
      @j,3 -1njchr @j,a 2e 2f @j,3 5 @1m,3 l1scr @2,1 @k,4 3o 1q 1r @k,6 6 5 8 @i,2 @m,2 @k,9 2g 2h @k,3 6 8 @1m,2 0 @j,4 3q 1u 1v @j,6 7 6 7 @3r,2 \
      @3v,2 @4d,4 14 1u 1v 1y 1z 2i 2j @k,9 @4d,4 @k,b 8 @3s,2 @1n,a @j,5 7 @4w,9 3s 1y 1z @k,5 1 0 0 1 @13,7 o 16 17 1a 1b 18 19 6 1 1 1 2 @5f,7 u 1a \
      1b 1e 1f 1c 1d 6 1 2 2 3 @j,3 @38,4 w 1e 1f 1i 1j 1g 1h @j,8 @37,4 @j,9 3 3 4 -1j0701 @i,1 ms81j @8o,a 1k 1l @k,9 @8o,9 @k,4 4 4 5 @k,2 @9s,6 10 \
      1m 1n 1q 1r 1o 1p @k,9 @14,4 @k,9 5 5 6 @i,2 @m,2 @14,4 12 1q 1r 1u 1v 1s 1t @k,9 @14,4 @k,9 6 6 7 @2q,2 @14,6 @73,5 1w 1x @k,9 @7n,9 @k,4 7 7 \
      @4y,3 0 @13,4 s 1y 1z 16 17 20 21 @j,8 @12,4 @j,7"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block004.before Frame.Block004.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block004.cols Frame.Block004.before Frame.Block004.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.pays (coordinates H Frame.Block004.cols) data := by
  exact Cert.soundWithManual H Frame.Block004.cols Frame.Block004.before Frame.Block004.other
    sectors itemsPayload manualRows prior (Frame.Block004.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block063
