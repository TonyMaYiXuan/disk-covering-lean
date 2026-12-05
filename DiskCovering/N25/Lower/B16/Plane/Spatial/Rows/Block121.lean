module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block060
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block061
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block060
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block061

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block121

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block060.entry ++
  (List.finRange 12).map Scalars.Block061.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block060.checked j
  · rw [← hj]; exact Scalars.Block061.checked j

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨492,
    "1c 4 1 6 7 -yo5v 3pyj4 -sr5nn tro8w 1x 1y 1v 1w 4 1 7 7 2kt5b 2z60w tro8v 1njchs 1x 1y 1z 20 @c,4 l1scr @m,1 @2,2 @c,7 0 @m,2 -2kt5b @q,1 15 16 \
      @c,6 @m,2 -l1scr @2,1 @c,8 @1c,2 -tro8v @q,1 @c,4 5 0 1 @9,2 @z,2 n 15 16 19 1a @c,3 @2b,4 @c,8 yo5v @c,a 2 @1z,4 p 15 16 1d 1e @c,3 @1z,4 @c,7 \
      7 0 1njchr @p,1 r 15 16 1x 1y 5 1 2 @a,2 0 t 19 1a @m,3 1 2 @2l,4 @c,8 sr5nn tro8w @2c,2 @c,6 2 3 @z,3 v 1d 1e 1h 1i @b,3 @n,2 @2n,2 @c,6 3 4 \
      @2l,2 @1d,2 x 1h 1i 1l 1m @c,3 @m,2 @q,2 @c,6 4 5 @1l,2 @c,2 z 1l 1m 1p 1q 5 5 6 @3v,2 @q,2 11 1p 1q 1t 1u 5 6 7 @c,2 @q,2 13 1t 1u @3a,3 6 7 \
      @47,2 @2z,2 @c,5 4 1 0 9 @48,2 @4c,2 2v 2w 17 18 @c,4 @p,2 @2f,2 @c,4 1 0 1 a 0 f m 2x @8,3 b @8,7 c @8,7 d @8,7 h @8,7 i @8,7 j @8,7 k @8,7 p \
      @8,7 q @8,7 r @8,7 s @8,7 y @8,4 8 0 b 1 15 16 2x 0 g 0 8 0 c @a,9 d @a,9 e @a,7 2 0 8 1 m 2y 2 0 g @6,3 8 1 f 1 17 18 2y 0 -1 1 8 1 g @a,9 h \
      @a,7 1 1 0 r 0 2 g 2z"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block121
