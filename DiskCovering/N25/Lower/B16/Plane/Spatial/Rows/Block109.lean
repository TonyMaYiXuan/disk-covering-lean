module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block053
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block053

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block109

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block053.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block053.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(66,(-99999999/100000000)), (117,-1)], 0⟩]

private def itemsPayload : CompactData.Payload := ⟨367,
    "1c 1 6 1 n 0 b k 39 @8,3 s @8,7 t @8,7 u @8,7 10 @8,7 11 @8,7 12 @8,7 18 @8,7 19 @8,7 1a @8,7 1f @8,7 1g @8,7 1h @8,7 1j @8,7 1n @8,7 1o @8,7 1v \
      @8,4 0 0 2 6 8 0 l 3a 2 6 g @6,5 o @6,5 w @6,5 14 @6,5 1c @6,5 1k @6,5 1s @6,5 20 @6,3 8 d 8 1 1v 1w 3a 0 -1 d 8 d 9 @a,9 a @a,7 1 7 0 c 0 e m \
      3b @8,3 d @8,7 e @8,7 f @8,7 k @8,7 l @8,7 m @8,7 n @8,7 s @8,7 t @8,7 u @8,7 10 @8,7 11 @8,7 18 @8,7 1h @8,6 1 e 0 d l @8,4 f @8,7 j @8,4"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(66,(-99999999/100000000)), (117,-1)], 0⟩ := by
  rw [Advance.paid_iff]
  change ((((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).2+((-1 : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12)))≤((0 : ℚ) : ℝ)
  push_cast
  have h := direction_radius H (.inner 12) (0,(-99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(-99999999/100000000))≤1)
  rw [show ((.inner 12) : Ray).knot = (.site 6) by decide] at h
  dsimp only [dot] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked ⟨row_17 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block109
