module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block012
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block500
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block012
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block500

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block033

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block009.entry ++
  (List.finRange 12).map Scalars.Block012.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block009.checked j
  · rw [← hj]; exact Scalars.Block012.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(14,(393391/13284)), (15,(393391/13284)), (28,-2), (108,(229201/500000)), (122,(229201/500000))], (1104248537/246000000)⟩,
  ⟨#[(4,(393391/13284)), (5,(393391/13284)), (32,-2), (112,(229201/500000)), (114,(229201/500000))], (1104248537/246000000)⟩,
  ⟨#[(6,(11649931/396040)), (7,(11649931/396040)), (34,-2), (114,(229201/500000)), (116,(229201/500000))], (882936620559/198020000000)⟩,
  ⟨#[(8,(23455989/797180)), (9,(23455989/797180)), (36,-2), (116,(229201/500000)), (118,(229201/500000))], (1777705950321/398590000000)⟩,
  ⟨#[(10,(23455989/797180)), (11,(23455989/797180)), (38,-2), (118,(229201/500000)), (120,(229201/500000))], (1777705950321/398590000000)⟩,
  ⟨#[(12,(11649931/396040)), (13,(11649931/396040)), (40,-2), (120,(229201/500000)), (122,(229201/500000))], (882936620559/198020000000)⟩]

private def itemsPayload : CompactData.Payload := ⟨345,
    "1c 3 g 0 1 2 8 3i 3j 3 f 0 3 3 8 3k 3l @g,3 @8,6 h @8,7 i @8,7 j @8,7 k @8,7 l @8,7 e 0 4 4 8 3m 3n 3 f @8,7 g @8,7 h @8,7 i @8,7 j @14,9 5 5 8 \
      3o 3p 3 g @8,7 h @8,7 i @8,7 j @8,7 e 0 6 6 8 3q 3r 3 f @8,7 g @8,7 h @8,7 i @8,7 j @14,9 2 7 8 3s 3t 3 g @8,7 h @8,7 i @8,7 j @8,7 k @8,7 l \
      @8,6 0 0 0 1 0 2 0 3 0 4 0 5 7 0 5 16 17 30 3v 0 7 0 g @8,7 h @8,7 i @8,5 b 1 1 3w 9 1 3 31 3w 3x -1 1 7 1 j 18 19 31 3x @8,3 k @8,7 l @8,6 2 8 \
      1a 1b 32 0 2"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(14,(393391/13284)), (15,(393391/13284)), (28,-2), (108,(229201/500000)), (122,(229201/500000))], (1104248537/246000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((393391/13284) : ℚ) : ℝ)*P.X 7+((((393391/13284) : ℚ) : ℝ)*P.Y 7+(((-2 : ℚ) : ℝ)*Faces.chord P 0 7+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((1104248537/246000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 7 1 (by decide) ⟨(2153/2500),(92253/100000)⟩ ⟨(-59/3125),(173/3125)⟩ none
    (Frame.Block002.phase14 H prior) (Frame.Block002.phase0 H prior) True.intro
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block002.rad14 H prior
  have radRight := Frame.Block002.rad0 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 7 0∈Set.Icc (56512212957134/23914631173811) 10 := by
    change Short.radiusAt P 14 + Short.radiusAt P 0 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 7 1 (by decide) false true (Scalars.Block500.entry 0) (Scalars.Block500.checked 0) angles (56512212957134/23914631173811) 10 rad
  rw [show Diameter.finish 7 1 = (0 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show 2 * (7 : Fin 8).val = 14 by decide, show 2 * (0 : Fin 8).val = 0 by decide] at h
  rw [show (Scalars.Block500.entry 0).lower = ((5859/100000) : ℚ) by rfl, show (Scalars.Block500.entry 0).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block500.entry 0).left = ((1830283/10000000) : ℚ) by rfl, show (Scalars.Block500.entry 0).right = ((229201/500000) : ℚ) by rfl, show max ((1830283/10000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  rw [Faces.chord_swap P 7 0] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(4,(393391/13284)), (5,(393391/13284)), (32,-2), (112,(229201/500000)), (114,(229201/500000))], (1104248537/246000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((393391/13284) : ℚ) : ℝ)*P.X 2+((((393391/13284) : ℚ) : ℝ)*P.Y 2+(((-2 : ℚ) : ℝ)*Faces.chord P 2 3+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))))≤(((1104248537/246000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 1 (by decide) ⟨(2433/12500),(3361/12500)⟩ ⟨(32747/100000),(243/625)⟩ none
    (Frame.Block002.phase4 H prior) (Frame.Block002.phase6 H prior) True.intro
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block002.rad4 H prior
  have radRight := Frame.Block002.rad6 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 3∈Set.Icc (56512212957134/23914631173811) 10 := by
    change Short.radiusAt P 4 + Short.radiusAt P 6 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 1 (by decide) false true (Scalars.Block500.entry 0) (Scalars.Block500.checked 0) angles (56512212957134/23914631173811) 10 rad
  rw [show Diameter.finish 2 1 = (3 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (3 : Fin 8).val = 6 by decide] at h
  rw [show (Scalars.Block500.entry 0).lower = ((5859/100000) : ℚ) by rfl, show (Scalars.Block500.entry 0).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block500.entry 0).left = ((1830283/10000000) : ℚ) by rfl, show (Scalars.Block500.entry 0).right = ((229201/500000) : ℚ) by rfl, show max ((1830283/10000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(6,(11649931/396040)), (7,(11649931/396040)), (34,-2), (114,(229201/500000)), (116,(229201/500000))], (882936620559/198020000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((11649931/396040) : ℚ) : ℝ)*P.X 3+((((11649931/396040) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*Faces.chord P 3 4+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))≤(((882936620559/198020000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 1 (by decide) ⟨(32747/100000),(243/625)⟩ ⟨(46117/100000),(2089/4000)⟩ none
    (Frame.Block002.phase6 H prior) (Frame.Block002.phase8 H prior) True.intro
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block002.rad6 H prior
  have radRight := Frame.Block002.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 4∈Set.Icc (56512212957134/23914631173811) 10 := by
    change Short.radiusAt P 6 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 1 (by decide) false true (Scalars.Block500.entry 1) (Scalars.Block500.checked 1) angles (56512212957134/23914631173811) 10 rad
  rw [show Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 1).lower = ((7237/100000) : ℚ) by rfl, show (Scalars.Block500.entry 1).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block500.entry 1).left = ((11270169/50000000) : ℚ) by rfl, show (Scalars.Block500.entry 1).right = ((229201/500000) : ℚ) by rfl, show max ((11270169/50000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(8,(23455989/797180)), (9,(23455989/797180)), (36,-2), (116,(229201/500000)), (118,(229201/500000))], (1777705950321/398590000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((23455989/797180) : ℚ) : ℝ)*P.X 4+((((23455989/797180) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))))≤(((1777705950321/398590000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 4 1 (by decide) ⟨(46117/100000),(2089/4000)⟩ ⟨(59411/100000),(65589/100000)⟩ none
    (Frame.Block002.phase8 H prior) (Frame.Block002.phase10 H prior) True.intro
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block002.rad8 H prior
  have radRight := Frame.Block002.rad10 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 4 5∈Set.Icc (56512212957134/23914631173811) 10 := by
    change Short.radiusAt P 8 + Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 4 1 (by decide) false true (Scalars.Block500.entry 2) (Scalars.Block500.checked 2) angles (56512212957134/23914631173811) 10 rad
  rw [show Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block500.entry 2).lower = ((3593/50000) : ℚ) by rfl, show (Scalars.Block500.entry 2).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block500.entry 2).left = ((22384211/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 2).right = ((229201/500000) : ℚ) by rfl, show max ((22384211/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(10,(23455989/797180)), (11,(23455989/797180)), (38,-2), (118,(229201/500000)), (120,(229201/500000))], (1777705950321/398590000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((23455989/797180) : ℚ) : ℝ)*P.X 5+((((23455989/797180) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))≤(((1777705950321/398590000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 5 1 (by decide) ⟨(59411/100000),(65589/100000)⟩ ⟨(2911/4000),(78883/100000)⟩ none
    (Frame.Block002.phase10 H prior) (Frame.Block002.phase12 H prior) True.intro
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block002.rad10 H prior
  have radRight := Frame.Block002.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 5 6∈Set.Icc (56512212957134/23914631173811) 10 := by
    change Short.radiusAt P 10 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 5 1 (by decide) false true (Scalars.Block500.entry 2) (Scalars.Block500.checked 2) angles (56512212957134/23914631173811) 10 rad
  rw [show Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 2).lower = ((3593/50000) : ℚ) by rfl, show (Scalars.Block500.entry 2).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block500.entry 2).left = ((22384211/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 2).right = ((229201/500000) : ℚ) by rfl, show max ((22384211/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(12,(11649931/396040)), (13,(11649931/396040)), (40,-2), (120,(229201/500000)), (122,(229201/500000))], (882936620559/198020000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((11649931/396040) : ℚ) : ℝ)*P.X 6+((((11649931/396040) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((882936620559/198020000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 6 1 (by decide) ⟨(2911/4000),(78883/100000)⟩ ⟨(2153/2500),(92253/100000)⟩ none
    (Frame.Block002.phase12 H prior) (Frame.Block002.phase14 H prior) True.intro
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block002.rad12 H prior
  have radRight := Frame.Block002.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 6 7∈Set.Icc (56512212957134/23914631173811) 10 := by
    change Short.radiusAt P 12 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 6 1 (by decide) false true (Scalars.Block500.entry 1) (Scalars.Block500.checked 1) angles (56512212957134/23914631173811) 10 rad
  rw [show Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block500.entry 1).lower = ((7237/100000) : ℚ) by rfl, show (Scalars.Block500.entry 1).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block500.entry 1).left = ((11270169/50000000) : ℚ) by rfl, show (Scalars.Block500.entry 1).right = ((229201/500000) : ℚ) by rfl, show max ((11270169/50000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked ⟨row_32 H prior, row_33 H prior, row_34 H prior, row_35 H prior, row_36 H prior, row_37 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block033
