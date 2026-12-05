module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block051
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block054
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block055
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block502
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block700
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block051
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block054
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block055
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block502
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block700

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block113

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block051.entry ++
  (List.finRange 12).map Scalars.Block054.entry ++
  (List.finRange 12).map Scalars.Block055.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block051.checked j
  · rw [← hj]; exact Scalars.Block054.checked j
  · rw [← hj]; exact Scalars.Block055.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(4,(-2977623721/2716000000)), (5,(-2977623721/2716000000)), (6,(-2977623721/2716000000)), (7,(-2977623721/2716000000)), (8,(-2977623721/2716000000)), (9,(-2977623721/2716000000)), (10,(-2977623721/2716000000)), (11,(-2977623721/2716000000)), (109,(96962917/100000000)), (117,(96962917/100000000)), (123,-2), (131,-2)], (-34460039323133/54320000000000)⟩,
  ⟨#[(4,(-131501047837/81480000000)), (5,(-131501047837/81480000000)), (6,(-131501047837/81480000000)), (7,(-131501047837/81480000000)), (8,(-131501047837/81480000000)), (9,(-131501047837/81480000000)), (10,(-131501047837/81480000000)), (11,(-131501047837/81480000000)), (109,(99996047/100000000)), (117,(99996047/100000000)), (123,-2), (131,-2)], (-6537837595312129/8148000000000000)⟩,
  ⟨#[(6,(5086661318613/569180000000)), (7,(5086661318613/569180000000)), (33,-2), (111,(29301923/100000000)), (113,(29301923/100000000))], (24075168020995329/28459000000000000)⟩,
  ⟨#[(6,(959765829141/71147500000)), (7,(959765829141/71147500000)), (33,-2), (111,(229201/500000)), (113,(229201/500000))], (72739692424767249/35573750000000000)⟩,
  ⟨#[(6,(-426634941743/393050000000)), (7,(-426634941743/393050000000)), (8,(-426634941743/393050000000)), (9,(-426634941743/393050000000)), (10,(-426634941743/393050000000)), (11,(-426634941743/393050000000)), (12,(-426634941743/393050000000)), (13,(-426634941743/393050000000)), (111,(97176531/100000000)), (119,(97176531/100000000)), (125,-2), (133,-2)], (-1754749515388959/2807500000000000)⟩,
  ⟨#[(6,(-1292113810139/786100000000)), (7,(-1292113810139/786100000000)), (8,(-1292113810139/786100000000)), (9,(-1292113810139/786100000000)), (10,(-1292113810139/786100000000)), (11,(-1292113810139/786100000000)), (12,(-1292113810139/786100000000)), (13,(-1292113810139/786100000000)), (111,(49998079/50000000)), (119,(49998079/50000000)), (125,-2), (133,-2)], (-9177884393417317/11230000000000000)⟩,
  ⟨#[(8,(629049955941/69897500000)), (9,(629049955941/69897500000)), (35,-2), (113,(7400537/25000000)), (115,(7400537/25000000))], (3008745939265803/3494875000000000)⟩,
  ⟨#[(8,(189940553757/13979500000)), (9,(189940553757/13979500000)), (35,-2), (113,(229201/500000)), (115,(229201/500000))], (14395404628689273/6989750000000000)⟩,
  ⟨#[(10,(986079578609/110916000000)), (11,(986079578609/110916000000)), (37,-2), (115,(29740153/100000000)), (117,(29740153/100000000))], (87761082496201/102700000000000)⟩,
  ⟨#[(10,(1865721746501/138645000000)), (11,(1865721746501/138645000000)), (37,-2), (115,(229201/500000)), (117,(229201/500000))], (5237080942428307/2567500000000000)⟩,
  ⟨#[(12,(2483401998501/284990000000)), (13,(2483401998501/284990000000)), (39,-2), (117,(29277893/100000000)), (119,(29277893/100000000))], (11744008050911229/14249500000000000)⟩,
  ⟨#[(12,(7522252030953/569980000000)), (13,(7522252030953/569980000000)), (39,-2), (117,(229201/500000)), (119,(229201/500000))], (570103959173896917/284990000000000000)⟩,
  ⟨#[(41,(12620589/100000000)), (42,(49600203/50000000)), (105,(-79337185585956814697965672756120503833875790493323471228682428636218559830717876616271530877520065257165052406403134062639/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (154,(-613766599/100000000))], (1/3125000)⟩,
  ⟨#[(45,(4330127/5000000)), (46,(49999999/100000000)), (107,(-165347032813626677564367858622694203177526795758247388388270183342264802670906094698689429664230499169430770223727433962347/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(12738821/20000000))], (1/3125000)⟩,
  ⟨#[(45,(71285887/100000000)), (46,(-280523/400000)), (107,(-153110517440394436819408115721284358530900070593391069776290978543036316265083304005443423060242900115146608749284002615403/195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(38714267/6250000))], (1/3125000)⟩]

private def itemsPayload : CompactData.Payload := ⟨271,
    "1c 0 0 0 1 0 2 0 3 0 4 0 5 0 6 0 7 0 8 0 9 0 a 0 b b 0 0 49 b 0 1 49 9 0 1 2x 49 4a g @l,3 3 @8,7 2 @8,5 7 0 d 15 16 2x 4a @8,3 6 @8,7 e @8,7 f \
      @8,7 8 @8,5 0 c 7 0 g @i,7 h @8,5 b 1 0 4b 9 1 0 2y 4b 4c h 1 7 1 i 17 18 2y 4c @8,3 j @8,7 9 @8,7 k @8,7 l @8,7 m @8,5 b 2 0 4d 9 2 0 2z 4d 4e \
      i 2 7 2 n 19 1a 2z 4e @8,3 o @8,5 0 d 7 2 p @i,7 q @8,7 r @q,6 e 7 2 s @a,5 b 3 0 4f b 3 1 4f 9 3 0 30 4f 4g j 3 9 3 1 @8,7 2 @8,5"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_0 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(4,(-2977623721/2716000000)), (5,(-2977623721/2716000000)), (6,(-2977623721/2716000000)), (7,(-2977623721/2716000000)), (8,(-2977623721/2716000000)), (9,(-2977623721/2716000000)), (10,(-2977623721/2716000000)), (11,(-2977623721/2716000000)), (109,(96962917/100000000)), (117,(96962917/100000000)), (123,-2), (131,-2)], (-34460039323133/54320000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-2977623721/2716000000) : ℚ) : ℝ)*P.X 2+((((-2977623721/2716000000) : ℚ) : ℝ)*P.Y 2+((((-2977623721/2716000000) : ℚ) : ℝ)*P.X 3+((((-2977623721/2716000000) : ℚ) : ℝ)*P.Y 3+((((-2977623721/2716000000) : ℚ) : ℝ)*P.X 4+((((-2977623721/2716000000) : ℚ) : ℝ)*P.Y 4+((((-2977623721/2716000000) : ℚ) : ℝ)*P.X 5+((((-2977623721/2716000000) : ℚ) : ℝ)*P.Y 5+((((96962917/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+((((96962917/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*Faces.chord P 2 8+((-2 : ℚ) : ℝ)*Faces.chord P 6 8)))))))))))≤(((-34460039323133/54320000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 4 (by decide) ⟨(19989/100000),(25211/100000)⟩ ⟨(2949/4000),(15733/20000)⟩ (some ⟨(49717/100000),(11573/20000)⟩)
    (Frame.Block008.phase4 H prior) (Frame.Block008.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad4 H prior
  have radRight := Frame.Block008.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 6∈Set.Icc (29451/10000) (433549/100000) := by
    change Short.radiusAt P 4 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 4 (by decide) true false (Scalars.Block502.entry 4) (Scalars.Block502.checked 4) angles (29451/10000) (433549/100000) rad
  rw [show Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block502.entry 4).lower = ((49717/100000) : ℚ) by rfl, show (Scalars.Block502.entry 4).upper = ((11573/20000) : ℚ) by rfl, show (Scalars.Block502.entry 4).left = ((99996047/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 4).right = ((96962917/100000000) : ℚ) by rfl, show min ((99996047/100000000) : ℚ) ((96962917/100000000) : ℚ) = ((96962917/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(4,(-131501047837/81480000000)), (5,(-131501047837/81480000000)), (6,(-131501047837/81480000000)), (7,(-131501047837/81480000000)), (8,(-131501047837/81480000000)), (9,(-131501047837/81480000000)), (10,(-131501047837/81480000000)), (11,(-131501047837/81480000000)), (109,(99996047/100000000)), (117,(99996047/100000000)), (123,-2), (131,-2)], (-6537837595312129/8148000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-131501047837/81480000000) : ℚ) : ℝ)*P.X 2+((((-131501047837/81480000000) : ℚ) : ℝ)*P.Y 2+((((-131501047837/81480000000) : ℚ) : ℝ)*P.X 3+((((-131501047837/81480000000) : ℚ) : ℝ)*P.Y 3+((((-131501047837/81480000000) : ℚ) : ℝ)*P.X 4+((((-131501047837/81480000000) : ℚ) : ℝ)*P.Y 4+((((-131501047837/81480000000) : ℚ) : ℝ)*P.X 5+((((-131501047837/81480000000) : ℚ) : ℝ)*P.Y 5+((((99996047/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+((((99996047/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*Faces.chord P 2 8+((-2 : ℚ) : ℝ)*Faces.chord P 6 8)))))))))))≤(((-6537837595312129/8148000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 4 (by decide) ⟨(19989/100000),(25211/100000)⟩ ⟨(2949/4000),(15733/20000)⟩ (some ⟨(49717/100000),(11573/20000)⟩)
    (Frame.Block008.phase4 H prior) (Frame.Block008.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad4 H prior
  have radRight := Frame.Block008.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 6∈Set.Icc (29451/10000) (433549/100000) := by
    change Short.radiusAt P 4 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 4 (by decide) true true (Scalars.Block502.entry 4) (Scalars.Block502.checked 4) angles (29451/10000) (433549/100000) rad
  rw [show Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block502.entry 4).lower = ((49717/100000) : ℚ) by rfl, show (Scalars.Block502.entry 4).upper = ((11573/20000) : ℚ) by rfl, show (Scalars.Block502.entry 4).left = ((99996047/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 4).right = ((96962917/100000000) : ℚ) by rfl, show max ((99996047/100000000) : ℚ) ((96962917/100000000) : ℚ) = ((99996047/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(6,(5086661318613/569180000000)), (7,(5086661318613/569180000000)), (33,-2), (111,(29301923/100000000)), (113,(29301923/100000000))], (24075168020995329/28459000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((5086661318613/569180000000) : ℚ) : ℝ)*P.X 3+((((5086661318613/569180000000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*Faces.chord P 3 4+((((29301923/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+(((29301923/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))≤(((24075168020995329/28459000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 1 (by decide) ⟨(33521/100000),(1541/4000)⟩ ⟨(23419/50000),(51879/100000)⟩ (some ⟨(4733/50000),(7579/50000)⟩)
    (Frame.Block008.phase6 H prior) (Frame.Block008.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad6 H prior
  have radRight := Frame.Block008.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 4∈Set.Icc (307569/100000) (58033/12500) := by
    change Short.radiusAt P 6 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 1 (by decide) false false (Scalars.Block502.entry 5) (Scalars.Block502.checked 5) angles (307569/100000) (58033/12500) rad
  rw [show Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block502.entry 5).lower = ((4733/50000) : ℚ) by rfl, show (Scalars.Block502.entry 5).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 5).left = ((29301923/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 5).right = ((229201/500000) : ℚ) by rfl, show min ((29301923/100000000) : ℚ) ((229201/500000) : ℚ) = ((29301923/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(6,(959765829141/71147500000)), (7,(959765829141/71147500000)), (33,-2), (111,(229201/500000)), (113,(229201/500000))], (72739692424767249/35573750000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((959765829141/71147500000) : ℚ) : ℝ)*P.X 3+((((959765829141/71147500000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*Faces.chord P 3 4+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))≤(((72739692424767249/35573750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 1 (by decide) ⟨(33521/100000),(1541/4000)⟩ ⟨(23419/50000),(51879/100000)⟩ (some ⟨(4733/50000),(7579/50000)⟩)
    (Frame.Block008.phase6 H prior) (Frame.Block008.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad6 H prior
  have radRight := Frame.Block008.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 4∈Set.Icc (307569/100000) (58033/12500) := by
    change Short.radiusAt P 6 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 1 (by decide) false true (Scalars.Block502.entry 5) (Scalars.Block502.checked 5) angles (307569/100000) (58033/12500) rad
  rw [show Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block502.entry 5).lower = ((4733/50000) : ℚ) by rfl, show (Scalars.Block502.entry 5).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 5).left = ((29301923/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 5).right = ((229201/500000) : ℚ) by rfl, show max ((29301923/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(6,(-426634941743/393050000000)), (7,(-426634941743/393050000000)), (8,(-426634941743/393050000000)), (9,(-426634941743/393050000000)), (10,(-426634941743/393050000000)), (11,(-426634941743/393050000000)), (12,(-426634941743/393050000000)), (13,(-426634941743/393050000000)), (111,(97176531/100000000)), (119,(97176531/100000000)), (125,-2), (133,-2)], (-1754749515388959/2807500000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-426634941743/393050000000) : ℚ) : ℝ)*P.X 3+((((-426634941743/393050000000) : ℚ) : ℝ)*P.Y 3+((((-426634941743/393050000000) : ℚ) : ℝ)*P.X 4+((((-426634941743/393050000000) : ℚ) : ℝ)*P.Y 4+((((-426634941743/393050000000) : ℚ) : ℝ)*P.X 5+((((-426634941743/393050000000) : ℚ) : ℝ)*P.Y 5+((((-426634941743/393050000000) : ℚ) : ℝ)*P.X 6+((((-426634941743/393050000000) : ℚ) : ℝ)*P.Y 6+((((97176531/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+((((97176531/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*Faces.chord P 3 8+((-2 : ℚ) : ℝ)*Faces.chord P 7 8)))))))))))≤(((-1754749515388959/2807500000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 4 (by decide) ⟨(33521/100000),(1541/4000)⟩ ⟨(87137/100000),(45919/50000)⟩ (some ⟨(49721/100000),(28791/50000)⟩)
    (Frame.Block008.phase6 H prior) (Frame.Block008.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad6 H prior
  have radRight := Frame.Block008.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 7∈Set.Icc (151309/50000) (458257/100000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 4 (by decide) true false (Scalars.Block502.entry 6) (Scalars.Block502.checked 6) angles (151309/50000) (458257/100000) rad
  rw [show Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block502.entry 6).lower = ((49721/100000) : ℚ) by rfl, show (Scalars.Block502.entry 6).upper = ((28791/50000) : ℚ) by rfl, show (Scalars.Block502.entry 6).left = ((49998079/50000000) : ℚ) by rfl, show (Scalars.Block502.entry 6).right = ((97176531/100000000) : ℚ) by rfl, show min ((49998079/50000000) : ℚ) ((97176531/100000000) : ℚ) = ((97176531/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(6,(-1292113810139/786100000000)), (7,(-1292113810139/786100000000)), (8,(-1292113810139/786100000000)), (9,(-1292113810139/786100000000)), (10,(-1292113810139/786100000000)), (11,(-1292113810139/786100000000)), (12,(-1292113810139/786100000000)), (13,(-1292113810139/786100000000)), (111,(49998079/50000000)), (119,(49998079/50000000)), (125,-2), (133,-2)], (-9177884393417317/11230000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-1292113810139/786100000000) : ℚ) : ℝ)*P.X 3+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.Y 3+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.X 4+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.Y 4+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.X 5+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.Y 5+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.X 6+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.Y 6+((((49998079/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+((((49998079/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*Faces.chord P 3 8+((-2 : ℚ) : ℝ)*Faces.chord P 7 8)))))))))))≤(((-9177884393417317/11230000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 4 (by decide) ⟨(33521/100000),(1541/4000)⟩ ⟨(87137/100000),(45919/50000)⟩ (some ⟨(49721/100000),(28791/50000)⟩)
    (Frame.Block008.phase6 H prior) (Frame.Block008.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad6 H prior
  have radRight := Frame.Block008.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 7∈Set.Icc (151309/50000) (458257/100000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 4 (by decide) true true (Scalars.Block502.entry 6) (Scalars.Block502.checked 6) angles (151309/50000) (458257/100000) rad
  rw [show Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block502.entry 6).lower = ((49721/100000) : ℚ) by rfl, show (Scalars.Block502.entry 6).upper = ((28791/50000) : ℚ) by rfl, show (Scalars.Block502.entry 6).left = ((49998079/50000000) : ℚ) by rfl, show (Scalars.Block502.entry 6).right = ((97176531/100000000) : ℚ) by rfl, show max ((49998079/50000000) : ℚ) ((97176531/100000000) : ℚ) = ((49998079/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(8,(629049955941/69897500000)), (9,(629049955941/69897500000)), (35,-2), (113,(7400537/25000000)), (115,(7400537/25000000))], (3008745939265803/3494875000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((629049955941/69897500000) : ℚ) : ℝ)*P.X 4+((((629049955941/69897500000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((7400537/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((7400537/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))))≤(((3008745939265803/3494875000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 4 1 (by decide) ⟨(23419/50000),(51879/100000)⟩ ⟨(60273/100000),(32607/50000)⟩ (some ⟨(4783/50000),(7579/50000)⟩)
    (Frame.Block008.phase8 H prior) (Frame.Block008.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad8 H prior
  have radRight := Frame.Block008.rad10 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 4 5∈Set.Icc (154957/50000) (46789/10000) := by
    change Short.radiusAt P 8 + Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 4 1 (by decide) false false (Scalars.Block502.entry 7) (Scalars.Block502.checked 7) angles (154957/50000) (46789/10000) rad
  rw [show Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block502.entry 7).lower = ((4783/50000) : ℚ) by rfl, show (Scalars.Block502.entry 7).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 7).left = ((7400537/25000000) : ℚ) by rfl, show (Scalars.Block502.entry 7).right = ((229201/500000) : ℚ) by rfl, show min ((7400537/25000000) : ℚ) ((229201/500000) : ℚ) = ((7400537/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(8,(189940553757/13979500000)), (9,(189940553757/13979500000)), (35,-2), (113,(229201/500000)), (115,(229201/500000))], (14395404628689273/6989750000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((189940553757/13979500000) : ℚ) : ℝ)*P.X 4+((((189940553757/13979500000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))))≤(((14395404628689273/6989750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 4 1 (by decide) ⟨(23419/50000),(51879/100000)⟩ ⟨(60273/100000),(32607/50000)⟩ (some ⟨(4783/50000),(7579/50000)⟩)
    (Frame.Block008.phase8 H prior) (Frame.Block008.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad8 H prior
  have radRight := Frame.Block008.rad10 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 4 5∈Set.Icc (154957/50000) (46789/10000) := by
    change Short.radiusAt P 8 + Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 4 1 (by decide) false true (Scalars.Block502.entry 7) (Scalars.Block502.checked 7) angles (154957/50000) (46789/10000) rad
  rw [show Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block502.entry 7).lower = ((4783/50000) : ℚ) by rfl, show (Scalars.Block502.entry 7).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 7).left = ((7400537/25000000) : ℚ) by rfl, show (Scalars.Block502.entry 7).right = ((229201/500000) : ℚ) by rfl, show max ((7400537/25000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(10,(986079578609/110916000000)), (11,(986079578609/110916000000)), (37,-2), (115,(29740153/100000000)), (117,(29740153/100000000))], (87761082496201/102700000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((986079578609/110916000000) : ℚ) : ℝ)*P.X 5+((((986079578609/110916000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((29740153/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((29740153/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))≤(((87761082496201/102700000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 5 1 (by decide) ⟨(60273/100000),(32607/50000)⟩ ⟨(2949/4000),(15733/20000)⟩ (some ⟨(2403/25000),(7579/50000)⟩)
    (Frame.Block008.phase10 H prior) (Frame.Block008.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad10 H prior
  have radRight := Frame.Block008.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 5 6∈Set.Icc (61247/20000) (115883/25000) := by
    change Short.radiusAt P 10 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 5 1 (by decide) false false (Scalars.Block502.entry 8) (Scalars.Block502.checked 8) angles (61247/20000) (115883/25000) rad
  rw [show Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block502.entry 8).lower = ((2403/25000) : ℚ) by rfl, show (Scalars.Block502.entry 8).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 8).left = ((29740153/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 8).right = ((229201/500000) : ℚ) by rfl, show min ((29740153/100000000) : ℚ) ((229201/500000) : ℚ) = ((29740153/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(10,(1865721746501/138645000000)), (11,(1865721746501/138645000000)), (37,-2), (115,(229201/500000)), (117,(229201/500000))], (5237080942428307/2567500000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((1865721746501/138645000000) : ℚ) : ℝ)*P.X 5+((((1865721746501/138645000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))≤(((5237080942428307/2567500000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 5 1 (by decide) ⟨(60273/100000),(32607/50000)⟩ ⟨(2949/4000),(15733/20000)⟩ (some ⟨(2403/25000),(7579/50000)⟩)
    (Frame.Block008.phase10 H prior) (Frame.Block008.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad10 H prior
  have radRight := Frame.Block008.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 5 6∈Set.Icc (61247/20000) (115883/25000) := by
    change Short.radiusAt P 10 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 5 1 (by decide) false true (Scalars.Block502.entry 8) (Scalars.Block502.checked 8) angles (61247/20000) (115883/25000) rad
  rw [show Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block502.entry 8).lower = ((2403/25000) : ℚ) by rfl, show (Scalars.Block502.entry 8).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 8).left = ((29740153/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 8).right = ((229201/500000) : ℚ) by rfl, show max ((29740153/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(12,(2483401998501/284990000000)), (13,(2483401998501/284990000000)), (39,-2), (117,(29277893/100000000)), (119,(29277893/100000000))], (11744008050911229/14249500000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((2483401998501/284990000000) : ℚ) : ℝ)*P.X 6+((((2483401998501/284990000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((29277893/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((29277893/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((11744008050911229/14249500000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 6 1 (by decide) ⟨(2949/4000),(15733/20000)⟩ ⟨(87137/100000),(45919/50000)⟩ (some ⟨(4729/50000),(7579/50000)⟩)
    (Frame.Block008.phase12 H prior) (Frame.Block008.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 9)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad12 H prior
  have radRight := Frame.Block008.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 6 7∈Set.Icc (149943/50000) (454179/100000) := by
    change Short.radiusAt P 12 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 6 1 (by decide) false false (Scalars.Block502.entry 9) (Scalars.Block502.checked 9) angles (149943/50000) (454179/100000) rad
  rw [show Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block502.entry 9).lower = ((4729/50000) : ℚ) by rfl, show (Scalars.Block502.entry 9).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 9).left = ((29277893/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 9).right = ((229201/500000) : ℚ) by rfl, show min ((29277893/100000000) : ℚ) ((229201/500000) : ℚ) = ((29277893/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(12,(7522252030953/569980000000)), (13,(7522252030953/569980000000)), (39,-2), (117,(229201/500000)), (119,(229201/500000))], (570103959173896917/284990000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((7522252030953/569980000000) : ℚ) : ℝ)*P.X 6+((((7522252030953/569980000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((570103959173896917/284990000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 6 1 (by decide) ⟨(2949/4000),(15733/20000)⟩ ⟨(87137/100000),(45919/50000)⟩ (some ⟨(4729/50000),(7579/50000)⟩)
    (Frame.Block008.phase12 H prior) (Frame.Block008.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 9)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad12 H prior
  have radRight := Frame.Block008.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 6 7∈Set.Icc (149943/50000) (454179/100000) := by
    change Short.radiusAt P 12 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 6 1 (by decide) false true (Scalars.Block502.entry 9) (Scalars.Block502.checked 9) angles (149943/50000) (454179/100000) rad
  rw [show Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block502.entry 9).lower = ((4729/50000) : ℚ) by rfl, show (Scalars.Block502.entry 9).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 9).left = ((29277893/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 9).right = ((229201/500000) : ℚ) by rfl, show max ((29277893/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(41,(12620589/100000000)), (42,(49600203/50000000)), (105,(-79337185585956814697965672756120503833875790493323471228682428636218559830717876616271530877520065257165052406403134062639/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (154,(-613766599/100000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((12620589/100000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((49600203/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-79337185585956814697965672756120503833875790493323471228682428636218559830717876616271530877520065257165052406403134062639/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((-613766599/100000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 0))*(Ray.phase H (.inner 0))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block008.phase0 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 0))∈Set.Icc (-1007/50000) (97/2000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block700.entry 7) (H:=H) (.inner 0) (Scalars.Block700.checked 7) (by rw [show (Scalars.Block700.entry 7).cert.lower = ((-1007/50000) : ℚ) by rfl, show (Scalars.Block700.entry 7).cert.upper = ((97/2000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  rw [show (Scalars.Block700.entry 7).x = ((12620589/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 7).y = ((49600203/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 7).intercept = ((79337185585956814697965672756120503833875790493323471228682428636218559830717876616271530877520065257165052406403134062639/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 7).slope = ((613766599/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(45,(4330127/5000000)), (46,(49999999/100000000)), (107,(-165347032813626677564367858622694203177526795758247388388270183342264802670906094698689429664230499169430770223727433962347/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(12738821/20000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-165347032813626677564367858622694203177526795758247388388270183342264802670906094698689429664230499169430770223727433962347/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 2))+(((12738821/20000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 2))*(Ray.phase H (.inner 2))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block008.phase2 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 2))∈Set.Icc (7269/100000) (1263/10000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block700.entry 8) (H:=H) (.inner 2) (Scalars.Block700.checked 8) (by rw [show (Scalars.Block700.entry 8).cert.lower = ((7269/100000) : ℚ) by rfl, show (Scalars.Block700.entry 8).cert.upper = ((1263/10000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block700.entry 8).x = ((4330127/5000000) : ℚ) by rfl, show (Scalars.Block700.entry 8).y = ((49999999/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 8).intercept = ((165347032813626677564367858622694203177526795758247388388270183342264802670906094698689429664230499169430770223727433962347/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 8).slope = ((-12738821/20000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(45,(71285887/100000000)), (46,(-280523/400000)), (107,(-153110517440394436819408115721284358530900070593391069776290978543036316265083304005443423060242900115146608749284002615403/195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(38714267/6250000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((71285887/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-280523/400000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-153110517440394436819408115721284358530900070593391069776290978543036316265083304005443423060242900115146608749284002615403/195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 2))+(((38714267/6250000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 2))*(Ray.phase H (.inner 2))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block008.phase2 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 2))∈Set.Icc (7269/100000) (1263/10000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block700.entry 9) (H:=H) (.inner 2) (Scalars.Block700.checked 9) (by rw [show (Scalars.Block700.entry 9).cert.lower = ((7269/100000) : ℚ) by rfl, show (Scalars.Block700.entry 9).cert.upper = ((1263/10000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block700.entry 9).x = ((71285887/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 9).y = ((-280523/400000) : ℚ) by rfl, show (Scalars.Block700.entry 9).intercept = ((153110517440394436819408115721284358530900070593391069776290978543036316265083304005443423060242900115146608749284002615403/195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 9).slope = ((-38714267/6250000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked ⟨row_0 H prior, row_1 H prior, row_2 H prior, row_3 H prior, row_4 H prior, row_5 H prior, row_6 H prior, row_7 H prior, row_8 H prior, row_9 H prior, row_10 H prior, row_11 H prior, row_22 H prior, row_37 H prior, row_41 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block113
