module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block003

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block000.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block000.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨483,
    "1c 5 0 1 -tro8v 1njchs -2kt5b 2z60w n 17 18 1b @c,4 -yo5v 3pyj4 -sr5nn tro8w @c,8 0 -1njchr @p,1 @b,7 2 tro8v @z,3 p 17 18 1f 1g @c,3 l1scr @x,1 \
      -l1scr @2,1 @c,7 6 @c,2 @2,2 r 17 18 1v 1w @c,3 @10,2 2kt5b 2z60w @c,7 7 0 1njchr @d,1 t 17 18 1z 20 @b,3 @2a,2 sr5nn @z,1 @c,8 @2y,2 @z,2 @c,6 \
      1 2 @y,2 0 v 1b 1c @1y,3 1 2 @x,2 @11,2 @c,6 2 3 @n,3 x 1f 1g 1j 1k @b,3 @n,2 yo5v @n,1 @c,6 3 4 @2l,4 z 1j 1k 1n 1o @c,3 @m,2 @q,2 @c,6 4 5 \
      @2m,4 11 1n 1o 1r 1s @c,3 @2m,4 @c,6 5 6 @5i,2 @12,2 13 1r 1s @3x,3 5 6 @5j,2 0 @b,6 6 7 @b,3 15 1v 1w @3k,3 6 7 @y,2 @1o,2 @c,5 1 0 0 9 1 0 m \
      2z @8,3 h @8,7 p @8,7 15 @8,7 1d @8,6 1 1 0 f @8,5 9 @8,7 h @8,7 p @8,7 15 @8,7 1d @8,4 8 0 0 0 17 18 2z 0 -1 0 8 0 1 1 @a,8 2 @a,9 3 @a,9 4 \
      @a,9 5 @a,9 6 @a,9 7 @a,7 2 0 g 1 m 30 8 1 8 1 19 1a 30 0 -1 1 1 1 0 j 0 2 g 31 @8,3 r @8,7 u @8,7 v @8,7 10 @8,4"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block003
