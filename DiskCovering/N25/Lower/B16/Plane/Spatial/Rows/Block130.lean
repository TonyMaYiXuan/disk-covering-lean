module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block130

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨385,
    "1c 3 j 0 0 1 2 t u 3 b 0 3 2 3 v w 3 c @8,7 e @8,7 a 0 4 3 4 x y @w,3 @8,6 c @8,7 e @8,7 f @w,9 5 4 5 z 10 @w,3 @8,6 d @8,7 e @8,7 f @8,7 b 0 6 5 \
      6 11 12 3 c @8,7 d @8,7 e @8,7 f @8,7 a 0 7 6 7 13 14 3 b @8,7 c @8,7 d @8,7 e @w,9 1 0 8 3d 3e @w,3 @8,6 d @8,7 e @8,7 f @o,a 2 8 3f 3g @o,4 \
      @8,5 @o,3 @8,5 g @8,7 h @o,9 3 3 8 3h 3i @o,3 @8,6 h @8,7 i @8,7 j @8,7 k @8,7 l @8,7 e 0 4 4 8 3j 3k @7k,4 @8,5 g @8,7 h @8,7 i @o,9 5 5 8 3l \
      3m @o,3 @8,5"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block130
