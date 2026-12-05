module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block063
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block064
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block069
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block070
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block071
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block701
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block063
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block064
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block069
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block070
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block071
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block701

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block134

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block063.entry ++
  (List.finRange 12).map Scalars.Block064.entry ++
  (List.finRange 12).map Scalars.Block069.entry ++
  (List.finRange 12).map Scalars.Block070.entry ++
  (List.finRange 12).map Scalars.Block071.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block063.checked j
  · rw [← hj]; exact Scalars.Block064.checked j
  · rw [← hj]; exact Scalars.Block069.checked j
  · rw [← hj]; exact Scalars.Block070.checked j
  · rw [← hj]; exact Scalars.Block071.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(61,(-4330127/5000000)), (62,(-49999999/100000000)), (115,(-1241671609603147889952091193740863809558444192546984397951578304834534376861576920169428748570498293954378115777391541454611/781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (174,(98901507/100000000))], (1/3125000)⟩,
  ⟨#[(61,(-35355339/50000000)), (62,(-35355339/50000000)), (115,(-1197456715637896937191090780340076285069114936789309607794191064066585978745169462580552121999703184274354643724908047849699/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (174,(-65062031/100000000))], (1/3125000)⟩]

private def itemsPayload : CompactData.Payload := ⟨341,
    "1c b a 0 4t b a 1 4t 9 a 1 37 4t 4u q a 9 a 2 @8,5 7 a q 1p 1q 37 4u @8,3 r @8,7 s @8,5 0 0 7 a t @a,6 1 7 a u @s,7 v @8,7 w @8,7 x @8,7 y @8,7 z \
      @8,5 b b 0 4v b b 1 4v 9 b 1 38 4v 4w r b 9 b 3 @8,7 2 @8,5 7 b 5 1r 1s 38 4w @8,3 6 @8,7 b @8,7 10 @8,5 b c 1 4x 9 c 2 39 4x 4y s c 7 c 11 1t \
      1u 39 4y @8,3 12 @8,7 13 @8,7 14 @8,7 d @8,7 15 @8,7 16 @8,7 17 @8,5 b d 0 4z b d 1 4z 9 d 1 3a 4z 50 t d 9 d 3 @8,7 2 @8,5 7 d 18 1v 1w 3a 50 \
      @8,3 19 @8,7 1a @8,7 1b @8,7 1c @8,7 1d @8,7 1e @8,5 b e 1 51"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(61,(-4330127/5000000)), (62,(-49999999/100000000)), (115,(-1241671609603147889952091193740863809558444192546984397951578304834534376861576920169428748570498293954378115777391541454611/781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (174,(98901507/100000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((-1241671609603147889952091193740863809558444192546984397951578304834534376861576920169428748570498293954378115777391541454611/781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((98901507/100000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 10))*(Ray.phase H (.inner 10))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase10 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 10))∈Set.Icc (60849/100000) (3219/5000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block701.entry 3) (H:=H) (.inner 10) (Scalars.Block701.checked 3) (by rw [show (Scalars.Block701.entry 3).cert.lower = ((60849/100000) : ℚ) by rfl, show (Scalars.Block701.entry 3).cert.upper = ((3219/5000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 10) : Ray).knot = (.site 5) by decide] at h
  rw [show (Scalars.Block701.entry 3).x = ((-4330127/5000000) : ℚ) by rfl, show (Scalars.Block701.entry 3).y = ((-49999999/100000000) : ℚ) by rfl, show (Scalars.Block701.entry 3).intercept = ((1241671609603147889952091193740863809558444192546984397951578304834534376861576920169428748570498293954378115777391541454611/781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 3).slope = ((-98901507/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(61,(-35355339/50000000)), (62,(-35355339/50000000)), (115,(-1197456715637896937191090780340076285069114936789309607794191064066585978745169462580552121999703184274354643724908047849699/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (174,(-65062031/100000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((-1197456715637896937191090780340076285069114936789309607794191064066585978745169462580552121999703184274354643724908047849699/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((-65062031/100000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 10))*(Ray.phase H (.inner 10))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase10 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 10))∈Set.Icc (60849/100000) (3219/5000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block701.entry 4) (H:=H) (.inner 10) (Scalars.Block701.checked 4) (by rw [show (Scalars.Block701.entry 4).cert.lower = ((60849/100000) : ℚ) by rfl, show (Scalars.Block701.entry 4).cert.upper = ((3219/5000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 10) : Ray).knot = (.site 5) by decide] at h
  rw [show (Scalars.Block701.entry 4).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block701.entry 4).y = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block701.entry 4).intercept = ((1197456715637896937191090780340076285069114936789309607794191064066585978745169462580552121999703184274354643724908047849699/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 4).slope = ((65062031/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked ⟨row_7 H prior, row_9 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block134
