module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block117

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(33,(16/21)), (125,(16/21)), (127,(16/21))], (97/49)⟩,
  ⟨#[(23,(16/21)), (276,(16/21)), (278,(16/21))], (97/49)⟩]

private def itemsPayload : CompactData.Payload := ⟨909,
    "1c 6 0 1 0 8 0 1njchr 1njchs 3 5 4 5 3d 15 16 21 22 25 26 @j,5 -ms81j @i,1 1j0701 @k,f 2 8 @12,2 0 @j,4 3f 1d 1e @j,c 8 h f h @j,c @1k,2 @1o,2 \
      @13,g @k,4 @14,d 2 0 7 -1njchr @26,6 r 15 16 1x 1y 27 28 6 0 3 2 3 0 @k,2 @j,4 v 1d 1e 1h 1i 29 2a @j,8 @1l,4 @j,b 8 -1j0701 @i,1 ms81j @25,a \
      @k,7 @25,3 @j,e 3 8 l1scr tro8w @2,2 @k,4 3h 1h 1i @k,d 7 p o p @k,9 4 3 4 @4c,4 l t k t x 1h 1i 1l 1m 2b 2c @k,9 @3u,4 @k,g @28,4 @k,b 8 -l1scr \
      tro8w @2,2 @2s,9 @k,5 4 @99,8 3j 1l 1m @j,c @12,4 @j,7 0 0 6 0 @x,3 @28,2 @5j,2 @3c,4 z 1l 1m 1p 1q 2d 2e @k,9 @1p,4 @k,g @1q,4 @k,b 8 @7q,7 \
      @29,5 @j,5 5 @3v,3 @6n,6 3l 1p 1q @k,6 6 5 6 @1l,2 @1p,2 @2r,4 11 1p 1q 1t 1u 2f 2g @k,9 @2r,4 @k,g @1o,4 @k,b @8b,3 @63,6 @28,5 @k,b @8v,4 @k,a \
      6 @ai,8 3n 1t 1u @j,6 7 6 7 @fw,4 @3b,4 13 1t 1u 1x 1y 2h 2i @k,9 @3b,4 @k,g @1o,4 @k,b @gh,8 @27,5 @j,5 7 @9x,9 3p 1x 1y @k,d @3u,4 @k,8 1 0 0 \
      1 @bl,8 n 15 16 19 1a 17 18 @k,4 9 @62,8 7o 15 16 2v 2w @k,7 @bl,7 @j,f @12,j @2p,4 @j,c @5g,8 @k,g @1n,e 1 9 @4d,4 j 51 50 51 7q 19 1a @k,4 0 1 \
      6 1 1 1 2 @ah,8 t 19 1a 1d 1e 1b 1c @k,5 @2t,3 @89,4 @j,7"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(33,(16/21)), (125,(16/21)), (127,(16/21))], (97/49)⟩ := by
  rw [Advance.paid_iff]
  change ((((16/21) : ℚ) : ℝ)*Faces.chord P 3 4+((((16/21) : ℚ) : ℝ)*Faces.chord P 3 8+(((16/21) : ℚ) : ℝ)*Faces.chord P 4 8))≤(((97/49) : ℚ) : ℝ)
  push_cast
  have h := barycenter H (.central 4) 3 4 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((-99999999/100000000),0) 0 (6/7) (by norm_num [sqNorm] : sqNorm ((-99999999/100000000),0)≤1)
  dsimp only [dot,baryOffset] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(23,(16/21)), (276,(16/21)), (278,(16/21))], (97/49)⟩ := by
  rw [Advance.paid_iff]
  change ((((16/21) : ℚ) : ℝ)*Faces.chord P 0 1+((((16/21) : ℚ) : ℝ)*Faces.chord P 0 9+(((16/21) : ℚ) : ℝ)*Faces.chord P 1 9))≤(((97/49) : ℚ) : ℝ)
  push_cast
  have h := barycenter H (.outer 0) 0 1 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((92387953/100000000),(38268343/100000000)) 0 (6/7) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(38268343/100000000))≤1)
  dsimp only [dot,baryOffset] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked ⟨row_19 H, row_45 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block117
