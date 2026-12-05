module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block051
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block051

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block102

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block051.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block051.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(41,(48296291/50000000)), (42,(1617619/6250000)), (105,-1)], 0⟩]

private def itemsPayload : CompactData.Payload := ⟨426,
    "1c 5 2 3 1njchr 1njchs 0 v 1d 1e 1h 1i @b,3 sr5nn tro8w yo5v 3pyj4 @c,6 3 4 tro8v @n,1 2kt5b 2z60w x 1h 1i 1l 1m @c,3 @m,2 @q,2 @c,6 4 5 -yo5v \
      @c,3 z 1l 1m 1p 1q @c,3 -tro8v @10,3 @c,6 5 6 -2kt5b @a,1 @1e,2 11 1p 1q 1t 1u @c,3 -sr5nn @20,3 @c,6 6 7 @c,2 @1e,2 13 1t 1u 1x 1y @c,3 @10,2 \
      @1e,2 @c,5 4 1 0 9 -l1scr @p,1 l1scr @2,1 2v 2w 17 18 @c,4 @1p,4 @c,4 1 0 1 9 0 f m 2x @8,3 a @8,7 b @8,7 c @8,7 d @8,7 i @8,7 j @8,7 k @8,7 q \
      @8,7 r @8,7 t @8,7 y @8,4 8 0 5 1 15 16 2x 0 g 0 0 0 8 0 6 @c,7 8 0 7 @a,9 8 @a,7 2 @a,3 m 2y 2 0 g @6,5 o @6,3 8 1 9 1 17 18 2y 0 -1 1 8 1 a \
      @a,9 b @a,7 1 1 0 q 0 2 g 2z @8,3 13 @8,7 1j @8,7 1r @8,7 1z @8,7 27 @8,7 2f @8,7 2n @8,6 1 j 1 1 m 2z 2 1 8 0 g 30 2 1 g @6,5 o @6,5 w @6,3"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(41,(48296291/50000000)), (42,(1617619/6250000)), (105,-1)], 0⟩ := by
  rw [Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := direction_radius H (.inner 0) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  dsimp only [dot] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked ⟨row_25 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block102
