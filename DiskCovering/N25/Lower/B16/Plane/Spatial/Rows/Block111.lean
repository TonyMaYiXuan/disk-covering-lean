module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block111

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨387,
    "1c 5 7 8 l1scr tro8w -l1scr @2,1 3p 1x 1y 21 22 @c,3 2kt5b 2z60w -tro8v 1njchs @c,5 3 4 0 2 7 8 3p 3q 3 5 @8,6 a 0 2 8 q 3g 3e a 2 3 8 w 3i 3g a \
      3 4 8 y 3k 3i a 4 5 8 10 3m 3k a 5 6 8 12 3o 3m a 6 7 8 14 3q 3o 3 c 0 0 0 1 n o 3 f @8,7 e @8,3 2 p q @g,5 @8,4 g @8,7 h @8,7 i @8,7 j @8,7 k \
      @8,7 l @8,7 m @8,7 n @8,7 o @8,7 a 0 2 0 7 r s 3 b @8,7 e @g,9 3 2 3 v w 3 c @8,7 e @8,7 a 0 4 3 4 x y @w,3 @8,6 c @8,7 d @8,7 e @w,9 5 4 5 z 10 \
      @w,3 @8,6 d @8,7 e @8,7 b 0 6 5 6 11 12 @w,3 @8,6 d @8,7 e @8,7 g @8,7 9 0 7 6 7 13 14 3 a @8,7 b @8,7 c @8,7 d @8,6"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block111
