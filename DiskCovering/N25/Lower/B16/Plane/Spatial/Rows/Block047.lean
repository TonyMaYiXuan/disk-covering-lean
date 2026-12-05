module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block047

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := []

private def itemsPayload : CompactData.Payload := ⟨385,
    "1c 3 c 0 4 3 4 y z 3 d @8,7 e @8,7 b 0 5 4 5 10 11 @w,3 @8,6 e @8,7 b 0 6 5 6 12 13 @o,3 @8,6 e @8,7 a 0 7 6 7 14 15 @w,3 @8,6 c @8,7 d @8,7 e \
      @w,9 1 0 8 3g 3h @w,3 @8,6 d @8,7 e @8,7 f @8,7 g @8,7 b 0 1 2 8 3i 3j @1c,4 @8,5 d @8,7 e @8,7 f @8,7 g @8,9 3 3 8 3k 3l 3 h @8,7 i @8,7 j @8,7 \
      k @8,7 l @8,7 f 0 4 4 8 3m 3n 3 g @8,7 h @8,7 i @o,9 5 5 8 3o 3p @o,3 @8,6 i @8,7 j @8,7 f 0 6 6 8 3q 3r 3 g @8,7 h @8,7 i @o,9 2 7 8 3s 3t @o,3 \
      @8,6 i @8,7 j @8,6"⟩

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

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block047
