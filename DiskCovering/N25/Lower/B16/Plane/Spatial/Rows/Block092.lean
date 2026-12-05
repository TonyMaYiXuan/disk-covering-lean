module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block092

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨385,
    "1c 3 g 0 0 0 2 p q 3 h @8,7 i @8,7 j @8,7 k @8,7 l @8,7 m @8,7 n @8,7 a 0 2 0 7 r s 3 c @8,7 g @8,7 a 0 3 2 3 v w 3 b @8,7 c @8,7 d @8,7 e @8,7 a \
      0 4 3 4 x y 3 b @8,7 c @8,7 d @8,7 e @w,9 5 4 5 z 10 @w,3 @8,6 d @8,7 e @8,7 i @8,7 a 0 6 5 6 11 12 3 b @8,7 c @8,7 d @8,7 e @8,7 9 0 7 6 7 13 \
      14 3 a @8,7 b @8,7 c @8,7 d @w,9 1 0 8 3d 3e @w,3 @8,6 c @8,7 d @8,7 e @8,7 f @8,7 g @8,7 h @1k,a 2 8 3f 3g @1k,4 @8,5 d @8,7 e @8,6"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block092
