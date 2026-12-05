module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block006
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block042
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block501
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block006
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block042
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block501

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block075

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block042.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block042.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(0,(775217801/99800000)), (1,(775217801/99800000)), (2,(775217801/99800000)), (3,(775217801/99800000)), (26,-2), (108,(28464263/50000000)), (112,(28464263/50000000))], (7472324383839/4990000000000)⟩]

private def itemsPayload : CompactData.Payload := ⟨141,
    "f 3 g 0 4 4 8 3m 3n 3 i 0 5 5 8 3o 3p @g,3 6 6 8 3q 3r 0 0 7 0 3 16 17 30 @8,3 4 4 1e 1f 34 0 4 b 6 1 4o 9 6 2 36 4o 4p m 6 7 6 5 1i 1j 36 4p 6 b \
      e 0 54 9 e 1 3e 54 55 u e 7 e 6 1y 1z 3e 55 e 6 0 1 0 2 -l1scr tro8w @2,2 7 p o p q 16 17 1e 1f 26 27 6 @2t,4 0 1njchr 1njchs 8 h f h 3m 1m 1n \
      22 23 2c 2d 6 0 7 6 8 @i,2 0 @j,4 3q 1u 1v 22 23 2i 2j"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block006.before Frame.Block006.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block006.cols Frame.Block006.before Frame.Block006.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Replay.paid (coordinates H Frame.Block006.cols) ⟨#[(0,(775217801/99800000)), (1,(775217801/99800000)), (2,(775217801/99800000)), (3,(775217801/99800000)), (26,-2), (108,(28464263/50000000)), (112,(28464263/50000000))], (7472324383839/4990000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((775217801/99800000) : ℚ) : ℝ)*P.X 0+((((775217801/99800000) : ℚ) : ℝ)*P.Y 0+((((775217801/99800000) : ℚ) : ℝ)*P.X 1+((((775217801/99800000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((28464263/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((28464263/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))))))≤(((7472324383839/4990000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 2 (by decide) ⟨(1933/100000),(2949/100000)⟩ ⟨(22051/100000),(23067/100000)⟩ (some ⟨(9639/50000),(831/4000)⟩)
    (Frame.Block006.phase0 H prior) (Frame.Block006.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block006.rad0 H prior
  have radRight := Frame.Block006.rad4 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 2∈Set.Icc (76459/25000) (168501/50000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 2 (by decide) false false (Scalars.Block501.entry 7) (Scalars.Block501.checked 7) angles (76459/25000) (168501/50000) rad
  rw [show Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block501.entry 7).lower = ((9639/50000) : ℚ) by rfl, show (Scalars.Block501.entry 7).upper = ((831/4000) : ℚ) by rfl, show (Scalars.Block501.entry 7).left = ((28464263/50000000) : ℚ) by rfl, show (Scalars.Block501.entry 7).right = ((60730651/100000000) : ℚ) by rfl, show min ((28464263/50000000) : ℚ) ((60730651/100000000) : ℚ) = ((28464263/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block006.before) :
    Replay.pays (coordinates H Frame.Block006.cols) data := by
  exact Cert.soundWithManual H Frame.Block006.cols Frame.Block006.before Frame.Block006.other
    sectors itemsPayload manualRows prior (Frame.Block006.other_actual H prior)
    sectors_checked items_checked ⟨row_3 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block075
