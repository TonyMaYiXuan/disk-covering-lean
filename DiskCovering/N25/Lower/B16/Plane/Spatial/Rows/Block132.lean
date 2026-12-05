module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block061
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block062
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block065
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block066
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block700
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block701
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block061
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block062
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block065
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block066
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block700
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block701

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block132

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block061.entry ++
  (List.finRange 12).map Scalars.Block062.entry ++
  (List.finRange 12).map Scalars.Block065.entry ++
  (List.finRange 12).map Scalars.Block066.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block061.checked j
  · rw [← hj]; exact Scalars.Block062.checked j
  · rw [← hj]; exact Scalars.Block065.checked j
  · rw [← hj]; exact Scalars.Block066.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(43,(37681281/100000000)), (44,(-46314471/50000000)), (106,(-37729792466832672642055947715657610971847852112714280107926583795539646679254567601384505702580644530061847864618360201947/97656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (156,(628318531/100000000))], (1/3125000)⟩,
  ⟨#[(45,(48296291/50000000)), (46,(-1617619/6250000)), (107,(-54664562917110676372032959282288170698209812435128692302222651496379286529585364249000051330473208576315121183021098117407/48828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(490202519/100000000))], (1/3125000)⟩,
  ⟨#[(45,(-24247197/50000000)), (46,(87454523/100000000)), (107,(2507756159327113287152622942872509530342667414592380701766853012308100206693362954224467169030504387501164757630787511262593/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(-155817399/25000000))], (1/3125000)⟩,
  ⟨#[(45,(34446583/50000000)), (46,(-7248263/10000000)), (107,(-5895205572475958261175973348238296141160417835305453558329416811443554544873309428932503663822778865368826224152769263311/7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(623269597/100000000))], (1/3125000)⟩]

private def itemsPayload : CompactData.Payload := ⟨333,
    "1c 7 1 q 17 18 2y 4c 1 7 1 4 @8,7 r @8,7 s @8,7 t @8,5 0 0 b 2 0 4d b 2 1 4d 9 2 0 2z 4d 4e i 2 9 2 2 @8,5 7 2 u 19 1a 2z 4e @8,3 v @8,5 0 1 0 \
      @c,3 w @c,6 3 b 3 0 4f b 3 1 4f 9 3 0 30 4f 4g j 3 9 3 1 @8,7 2 @8,5 7 3 x 1b 1c 30 4g @8,3 y @8,7 z @8,7 10 @8,7 7 @8,7 8 @8,7 9 @8,7 11 @8,7 \
      12 @8,5 b 4 0 4h 9 4 1 31 4h 4i k 4 7 4 13 1d 1e 31 4i @8,3 14 @8,7 15 @8,7 a @8,7 16 @8,7 17 @8,7 18 @8,7 19 @8,7 1a @8,5 b 5 0 4j b 5 1 4j 9 5 \
      1 32 4j 4k l 5 9 5 2 @8,5 7 5 b 1f 1g 32 4k @8,3 c @8,7 1b @8,5"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(43,(37681281/100000000)), (44,(-46314471/50000000)), (106,(-37729792466832672642055947715657610971847852112714280107926583795539646679254567601384505702580644530061847864618360201947/97656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (156,(628318531/100000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((37681281/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+((((-46314471/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2+((((-37729792466832672642055947715657610971847852112714280107926583795539646679254567601384505702580644530061847864618360201947/97656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 1))+(((628318531/100000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 1))*(Ray.phase H (.inner 1))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase1 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 1))∈Set.Icc (177/20000) (6149/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block700.entry 11) (H:=H) (.inner 1) (Scalars.Block700.checked 11) (by rw [show (Scalars.Block700.entry 11).cert.lower = ((177/20000) : ℚ) by rfl, show (Scalars.Block700.entry 11).cert.upper = ((6149/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 1) : Ray).knot = (.witness (.outer 0)) by decide] at h
  rw [show (Scalars.Block700.entry 11).x = ((37681281/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 11).y = ((-46314471/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 11).intercept = ((37729792466832672642055947715657610971847852112714280107926583795539646679254567601384505702580644530061847864618360201947/97656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 11).slope = ((-628318531/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(45,(48296291/50000000)), (46,(-1617619/6250000)), (107,(-54664562917110676372032959282288170698209812435128692302222651496379286529585364249000051330473208576315121183021098117407/48828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(490202519/100000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-54664562917110676372032959282288170698209812435128692302222651496379286529585364249000051330473208576315121183021098117407/48828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 2))+(((490202519/100000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 2))*(Ray.phase H (.inner 2))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase2 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 2))∈Set.Icc (4029/50000) (378/3125) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block701.entry 0) (H:=H) (.inner 2) (Scalars.Block701.checked 0) (by rw [show (Scalars.Block701.entry 0).cert.lower = ((4029/50000) : ℚ) by rfl, show (Scalars.Block701.entry 0).cert.upper = ((378/3125) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block701.entry 0).x = ((48296291/50000000) : ℚ) by rfl, show (Scalars.Block701.entry 0).y = ((-1617619/6250000) : ℚ) by rfl, show (Scalars.Block701.entry 0).intercept = ((54664562917110676372032959282288170698209812435128692302222651496379286529585364249000051330473208576315121183021098117407/48828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 0).slope = ((-490202519/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(45,(-24247197/50000000)), (46,(87454523/100000000)), (107,(2507756159327113287152622942872509530342667414592380701766853012308100206693362954224467169030504387501164757630787511262593/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(-155817399/25000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-24247197/50000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((87454523/100000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((2507756159327113287152622942872509530342667414592380701766853012308100206693362954224467169030504387501164757630787511262593/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 2))+(((-155817399/25000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 2))*(Ray.phase H (.inner 2))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase2 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 2))∈Set.Icc (4029/50000) (378/3125) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block701.entry 1) (H:=H) (.inner 2) (Scalars.Block701.checked 1) (by rw [show (Scalars.Block701.entry 1).cert.lower = ((4029/50000) : ℚ) by rfl, show (Scalars.Block701.entry 1).cert.upper = ((378/3125) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block701.entry 1).x = ((-24247197/50000000) : ℚ) by rfl, show (Scalars.Block701.entry 1).y = ((87454523/100000000) : ℚ) by rfl, show (Scalars.Block701.entry 1).intercept = ((-2507756159327113287152622942872509530342667414592380701766853012308100206693362954224467169030504387501164757630787511262593/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 1).slope = ((155817399/25000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(45,(34446583/50000000)), (46,(-7248263/10000000)), (107,(-5895205572475958261175973348238296141160417835305453558329416811443554544873309428932503663822778865368826224152769263311/7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(623269597/100000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((34446583/50000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-7248263/10000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-5895205572475958261175973348238296141160417835305453558329416811443554544873309428932503663822778865368826224152769263311/7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 2))+(((623269597/100000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 2))*(Ray.phase H (.inner 2))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase2 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 2))∈Set.Icc (4029/50000) (378/3125) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block701.entry 2) (H:=H) (.inner 2) (Scalars.Block701.checked 2) (by rw [show (Scalars.Block701.entry 2).cert.lower = ((4029/50000) : ℚ) by rfl, show (Scalars.Block701.entry 2).cert.upper = ((378/3125) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block701.entry 2).x = ((34446583/50000000) : ℚ) by rfl, show (Scalars.Block701.entry 2).y = ((-7248263/10000000) : ℚ) by rfl, show (Scalars.Block701.entry 2).intercept = ((5895205572475958261175973348238296141160417835305453558329416811443554544873309428932503663822778865368826224152769263311/7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 2).slope = ((-623269597/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked ⟨row_5 H prior, row_12 H prior, row_13 H prior, row_15 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block132
