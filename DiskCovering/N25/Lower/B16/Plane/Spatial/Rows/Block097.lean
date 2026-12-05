module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block097

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(24,1), (26,1), (28,1), (122,1), (259,1)], (3/2)⟩,
  ⟨#[(31,(16/21)), (123,(16/21)), (125,(16/21))], (97/49)⟩]

private def itemsPayload : CompactData.Payload := ⟨876,
    "1c 3 5 1 0 1 9 78 79 a 0 2 8 q 3g 3e a @d,3 o 79 77 0 0 6 0 0 0 1 -l1scr tro8w l1scr @2,1 8 h f h n 15 16 19 1a 23 24 @k,5 -1j0701 1njchs ms81j \
      @2,1 @k,e 1 2 0 -1njchr @j,1 7 p o p t 19 1a 1d 1e @j,4 1 0 2 @1n,2 @2,2 3 5 4 5 p 15 16 1d 1e 25 26 @k,9 @1n,4 @k,g @1o,4 @k,b 8 0 1njchr @27,1 \
      l t k t 3d 15 16 21 22 @j,a @26,4 @j,a 2 8 @i,2 0 @25,4 3f 1d 1e @j,9 1j0701 @j,1 -ms81j @13,5 @k,g @14,d 2 0 7 @4v,2 @1n,5 r 15 16 1x 1y 27 28 \
      6 0 3 2 3 @5f,3 @1m,4 v 1d 1e 1h 1i 29 2a @j,8 @12,4 @j,c @6z,2 @73,2 @k,f 8 @7l,8 @2p,5 @k,5 3 @39,3 @k,6 3h 1h 1i @k,9 @97,2 @99,6 @k,7 0 1 6 \
      0 4 3 4 @4f,4 @6l,4 x 1h 1i 1l 1m 2b 2c @k,9 @3x,4 @k,g @1q,4 @k,b @3e,3 @14,6 @2a,5 @k,b @2u,9 @k,b @9w,4 @k,c @b0,8 @k,g @14,e 4 @ah,8 3j 1l \
      1m @j,c @1m,4 @j,9 @v,3 @6o,4 @5i,4 z 1l 1m 1p 1q 2d 2e @k,9 @1n,4 @k,g @1o,4 @k,b 8 @9z,7 @27,5 @j,5 5 @3t,3 @8b,2 @1n,4 3l 1p 1q @k,d @14,4 \
      @k,g @4x,4 @k,9 6 5 6 @2p,2 @2t,2 @3v,4 11 1p 1q 1t 1u 2f 2g @k,9 @28,4 @k,g @28,4 @k,b @bn,3 @7p,6 @28,5 @k,b @2s,9 @k,5 6 8 @g0,7 3n 1t 1u \
      @j,9 @b0,8 @k,g @14,b"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(24,1), (26,1), (28,1), (122,1), (259,1)], (3/2)⟩ := by
  have key : P.row=20 := H.core
  have mark : P.repeats={0} := H.marked
  rw [Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*Faces.angle P 0 1+(((1 : ℚ) : ℝ)*Faces.angle P 0 2+(((1 : ℚ) : ℝ)*Faces.angle P 0 7+(((1 : ℚ) : ℝ)*Faces.angle P 0 8+((1 : ℚ) : ℝ)*Faces.angle P 0 9))))≤(((3/2) : ℚ) : ℝ)
  push_cast
  have h := ((Faces.row20 P key).2 mark).spokes
  simp only [Fin.sum_univ_five] at h
  rw [show Faces.corner20 0 = (1 : Fin 10) by decide, show Faces.corner20 1 = (2 : Fin 10) by decide, show Faces.corner20 2 = (8 : Fin 10) by decide, show Faces.corner20 3 = (7 : Fin 10) by decide, show Faces.corner20 4 = (9 : Fin 10) by decide] at h
  linarith only [h]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(31,(16/21)), (123,(16/21)), (125,(16/21))], (97/49)⟩ := by
  rw [Advance.paid_iff]
  change ((((16/21) : ℚ) : ℝ)*Faces.chord P 2 3+((((16/21) : ℚ) : ℝ)*Faces.chord P 2 8+(((16/21) : ℚ) : ℝ)*Faces.chord P 3 8))≤(((97/49) : ℚ) : ℝ)
  push_cast
  have h := barycenter H (.central 3) 2 3 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (0,(-99999999/100000000)) 0 (6/7) (by norm_num [sqNorm] : sqNorm (0,(-99999999/100000000))≤1)
  dsimp only [dot,baryOffset] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked ⟨row_3 H, row_22 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block097
