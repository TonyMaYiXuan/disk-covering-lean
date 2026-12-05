module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block042
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block043
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block045
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block046
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block047
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block700
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block042
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block043
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block045
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block046
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block047
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block700

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block094

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block042.entry ++
  (List.finRange 12).map Scalars.Block043.entry ++
  (List.finRange 12).map Scalars.Block045.entry ++
  (List.finRange 12).map Scalars.Block046.entry ++
  (List.finRange 12).map Scalars.Block047.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block042.checked j
  · rw [← hj]; exact Scalars.Block043.checked j
  · rw [← hj]; exact Scalars.Block045.checked j
  · rw [← hj]; exact Scalars.Block046.checked j
  · rw [← hj]; exact Scalars.Block047.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(45,(99999999/100000000)), (107,(-36465267828822421947427176378090954129493101501714256706841729203244353019085933957673847000184119985305453708456623238361/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (140,(357660023/100000000))], (1/3125000)⟩,
  ⟨#[(45,(49999999/100000000)), (46,(4330127/5000000)), (107,(-64523155927124394223399937395096475938796401902891772500829709892492186061750406119774692760293746557466126918009595239377/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (140,(-26854859/10000000))], (1/3125000)⟩]

private def itemsPayload : CompactData.Payload := ⟨349,
    "1c 9 0 3 2x 3r 3s -1 0 7 0 r 15 16 2x 3s @8,3 s @8,7 7 @8,7 t @8,7 u @8,7 v @8,5 b 1 0 3t 9 1 0 2y 3t 3u -1 1 7 1 w 17 18 2y 3u @8,3 x @8,7 y \
      @8,7 z @8,6 2 10 19 1a 2z 3w 2 0 0 7 2 11 @a,5 7 2 12 @8,7 13 @q,6 1 b 3 0 3x 9 3 0 30 3x 3y -1 3 9 3 1 @8,5 7 3 14 1b 1c 30 3y @8,3 15 @8,7 8 \
      @8,7 16 @8,5 b 4 0 3z 9 4 1 31 3z 40 -1 4 7 4 17 1d 1e 31 40 @8,3 18 @8,7 19 @8,5 b 5 1 41 9 5 3 32 41 42 -1 5 7 5 c 1f 1g 32 42 @8,3 1a @8,7 1b \
      @8,7 1c @8,7 e @8,7 1d @8,7 1e @8,6 6 1f 1h 1i 33 44 6 7 6 1g @8,7 1h @8,7 1i @8,7 1j @8,7 1k @8,5 b 7 0 45 b 7 1 45"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(45,(99999999/100000000)), (107,(-36465267828822421947427176378090954129493101501714256706841729203244353019085933957673847000184119985305453708456623238361/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (140,(357660023/100000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-36465267828822421947427176378090954129493101501714256706841729203244353019085933957673847000184119985305453708456623238361/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 2))+(((357660023/100000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 2))*(Ray.phase H (.inner 2)))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block007.phase2 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 2))∈Set.Icc (5663/100000) (13613/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block700.entry 5) (H:=H) (.inner 2) (Scalars.Block700.checked 5) (by rw [show (Scalars.Block700.entry 5).cert.lower = ((5663/100000) : ℚ) by rfl, show (Scalars.Block700.entry 5).cert.upper = ((13613/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block700.entry 5).x = ((99999999/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 5).y = (0 : ℚ) by rfl, show (Scalars.Block700.entry 5).intercept = ((36465267828822421947427176378090954129493101501714256706841729203244353019085933957673847000184119985305453708456623238361/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 5).slope = ((-357660023/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(45,(49999999/100000000)), (46,(4330127/5000000)), (107,(-64523155927124394223399937395096475938796401902891772500829709892492186061750406119774692760293746557466126918009595239377/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (140,(-26854859/10000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-64523155927124394223399937395096475938796401902891772500829709892492186061750406119774692760293746557466126918009595239377/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 2))+(((-26854859/10000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 2))*(Ray.phase H (.inner 2))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block007.phase2 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 2))∈Set.Icc (5663/100000) (13613/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block700.entry 6) (H:=H) (.inner 2) (Scalars.Block700.checked 6) (by rw [show (Scalars.Block700.entry 6).cert.lower = ((5663/100000) : ℚ) by rfl, show (Scalars.Block700.entry 6).cert.upper = ((13613/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block700.entry 6).x = ((49999999/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 6).y = ((4330127/5000000) : ℚ) by rfl, show (Scalars.Block700.entry 6).intercept = ((64523155927124394223399937395096475938796401902891772500829709892492186061750406119774692760293746557466126918009595239377/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 6).slope = ((26854859/10000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked ⟨row_14 H prior, row_18 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block094
