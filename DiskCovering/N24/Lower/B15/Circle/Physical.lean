module

public import DiskCovering.N24.Lower.B15.Circle.CoreCatalogue
public import DiskCovering.Geometry.Basic.PrincipalAngleLift
meta import DiskCovering.N24.Lower.B15.Circle.CoreCatalogue
meta import DiskCovering.Geometry.Basic.PrincipalAngleLift

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.SignedAngle
open DiskCovering.N24.Lower.B15.Circle.CoreLabels DiskCovering.N24.Lower.B15.Circle.CoreCatalogue
open scoped BigOperators Classical

abbrev Site := Fin 9
abbrev Port := Fin 8
abbrev Core := Fin 39
abbrev Action := Fin 16
abbrev Rod := Fin 40
abbrev V := Fin 25
def bits (i : Core) (f : Port) : Finset Site :=
  Finset.univ.filter (fun v => (masks.getD (8*i.val+f.val) 0).toNat.testBit v.val)
def corners (i : Core) (f : Port) :=
  (List.finRange 9).filter (fun v => (masks.getD (8*i.val+f.val) 0).toNat.testBit v.val)
def corner (i : Core) (f : Port) (k : Fin 3) : Site := (corners i f).getD k.val 0
theorem corner_mem : ∀ i f k,corner i f k∈bits i f := by native_decide

def siteIx (i : Site) : V := ⟨8+i.val,by omega⟩
def faceIx (f : Port) : V := ⟨17+f.val,by omega⟩
def anchor (i : Port) : V := ⟨i.val,by omega⟩
def rod (i : Core) (n : Rod) : V × V :=
  if h : n.val<24 then
    let f : Port := ⟨n.val/3,by omega⟩
    (faceIx f,siteIx (corner i f ⟨n.val%3,by omega⟩))
  else
    let j : Port := ⟨(n.val-24)/2,by omega⟩
    (anchor j,siteIx (Fin.castAdd 1 (if n.val%2=0 then j else finRotate 8 j)))

def sitePort (a : Action) (j : Port) : Port :=
  ⟨(a.val%8+(if a.val<8 then j.val else 8-j.val))%8,by omega⟩
def edgePort (a : Action) (j : Port) : Port :=
  sitePort a (if a.val<8 then j else finRotate 8 j)
def gapPort (a : Action) (j : Port) : Port :=
  edgePort a (if a.val<8 then j else finRotate 8 j)

theorem site_act (a : Action) (j : Port) :
    act a (Fin.castAdd 1 j)=Fin.castAdd 1 (sitePort a j) := by
  apply Fin.ext
  simp [act,sitePort,j.isLt]
theorem forward_step (a : Action) (h : a.val<8) (j : Port) :
    sitePort a (finRotate 8 j)=finRotate 8 (sitePort a j) := by
  apply Fin.ext
  simp only [sitePort,ite_eq_left h,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  omega
theorem backward_step (a : Action) (h : ¬a.val<8) (j : Port) :
    sitePort a j=finRotate 8 (sitePort a (finRotate 8 j)) := by
  apply Fin.ext
  simp only [sitePort,ite_eq_right h,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  omega

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B14.CentralGeometry D)
variable (H : ActualLayer D C) (L : Labels D C) (i : Core) (a : Action)
variable (familyEq : (family D C L).image vertices=pattern i a)

include familyEq in
theorem original_faces (f : Port) :
    ∃ F∈original D C,∀ k : Fin 3,L.site (act a (corner i f k))∈F.val := by
  have hf : (bits i f).image (act a)∈pattern i a :=
    Finset.mem_image_of_mem _ (Finset.mem_univ f)
  rw [←familyEq] at hf
  obtain ⟨e,he,eq⟩:=Finset.mem_image.mp hf
  obtain ⟨F,hF,rfl⟩:=Finset.mem_image.mp he
  refine ⟨F,hF,fun k => (CoreIncidence.occurs D C L hF _).mp ?_⟩
  change act a (corner i f k)∈vertices (encoded D C L F)
  rw [eq]
  exact Finset.mem_image_of_mem _ (corner_mem i f k)

variable (proj : Point → Point)
variable {T : ℝ} (contract : ∀ {p q : Point}, sqDist p q≤D.rho^2 → sqDist (proj p) (proj q)≤T)
noncomputable def positionBy (F : Port → VoronoiFace D.center) (v : V) : Point :=
  if h : v.val<8 then
    proj (DiskCovering.N24.Lower.B15.Radial.witness D C.rim (Fin.cast H.shells.symm (edgePort a ⟨v.val,h⟩)))
  else if h' : v.val<17 then
    proj (D.center (L.site (act a ⟨v.val-8,by omega⟩)))
  else proj (F ⟨v.val-17,by omega⟩).witness

theorem positionBy_anchor (F : Port → VoronoiFace D.center) (j : Port) :
    positionBy D C H L a proj F (anchor j)=
      proj (DiskCovering.N24.Lower.B15.Radial.witness D C.rim (Fin.cast H.shells.symm (edgePort a j))) := by
  simp [positionBy,anchor,j.isLt]

theorem positionBy_site (F : Port → VoronoiFace D.center) (v : Site) :
    positionBy D C H L a proj F (siteIx v)=proj (D.center (L.site (act a v))) := by
  have lo : ¬8+v.val<8 := by omega
  have hi : 8+v.val<17 := by omega
  simp [positionBy,siteIx,lo,hi]

theorem positionBy_face (F : Port → VoronoiFace D.center) (j : Port) :
    positionBy D C H L a proj F (faceIx j)=proj (F j).witness := by
  have lo : ¬17+j.val<8 := by omega
  have hi : ¬17+j.val<17 := by omega
  simp [positionBy,faceIx,lo,hi]

include contract in
theorem outside_pair_by (F : Port → VoronoiFace D.center) (j : Port) :
    let z:=positionBy D C H L a proj F
    sqDist (z (anchor j)) (z (siteIx (Fin.castAdd 1 j)))≤T ∧
    sqDist (z (anchor j)) (z (siteIx (Fin.castAdd 1 (finRotate 8 j))))≤T := by
  dsimp only
  rw [positionBy_anchor,positionBy_site,positionBy_site,site_act,site_act,shell_cast D C L H.shells,
    shell_cast D C L H.shells]
  have h:=DiskCovering.N24.Lower.B15.Radial.outside_rods D C.rim (Fin.cast H.shells.symm (edgePort a j))
  change sqDist _ (D.center _)≤_ ∧ sqDist _ (D.center _)≤_ ∧ _ at h
  by_cases dir : a.val<8
  · rw [edgePort,ite_eq_left dir,←transport_step D C H.shells,←forward_step a dir] at h
    simp only [edgePort,ite_eq_left dir]
    exact ⟨contract h.1,contract h.2.1⟩
  · rw [edgePort,ite_eq_right dir,←transport_step D C H.shells,←backward_step a dir] at h
    simp only [edgePort,ite_eq_right dir]
    exact ⟨contract h.2.1,contract h.1⟩

include familyEq contract in
theorem forty_rods_by :
    ∃ F : Port → VoronoiFace D.center,
      (∀ f,F f∈original D C ∧ ∀ k,L.site (act a (corner i f k))∈(F f).val) ∧
      ∀ n : Rod,let z:=positionBy D C H L a proj F
                sqDist (z (rod i n).1) (z (rod i n).2)≤T := by
  choose F orig faces using original_faces D C L i a familyEq
  refine ⟨F,fun f=>⟨orig f,faces f⟩,?_⟩
  intro n
  by_cases h : n.val<24
  · simp only [rod,dite_eq_left h,positionBy_face,positionBy_site]
    exact contract (cell_distance_le D.covering ((F _).witness_mem D.normalizedCover.no_three_collinear _ (faces _ _)))
  · simp only [rod,dite_eq_right h]
    by_cases ev : n.val%2=0
    · simp only [ite_eq_left ev]; exact (outside_pair_by D C H L a proj contract F _).1
    · simp only [ite_eq_right ev]; exact (outside_pair_by D C H L a proj contract F _).2


noncomputable abbrev position := positionBy D C H L a DiskCovering.N24.Lower.B15.Radial.project
theorem position_anchor (F : Port → VoronoiFace D.center) (j : Port) :
    position D C H L a F (anchor j)=
      DiskCovering.N24.Lower.B15.Radial.project (DiskCovering.N24.Lower.B15.Radial.witness D C.rim (Fin.cast H.shells.symm (edgePort a j))) :=
  positionBy_anchor D C H L a DiskCovering.N24.Lower.B15.Radial.project F j

include familyEq in
theorem forty_rods (hu : D.rho≤comparisonRadius) :
    ∃ F : Port → VoronoiFace D.center,
      (∀ f,F f∈original D C ∧ ∀ k,L.site (act a (corner i f k))∈(F f).val) ∧
      ∀ n : Rod,let z:=position D C H L a F
                sqDist (z (rod i n).1) (z (rod i n).2)≤DiskCovering.N24.Lower.B15.Radial.tau^2 :=
  forty_rods_by D C H L i a familyEq DiskCovering.N24.Lower.B15.Radial.project (DiskCovering.N24.Lower.B15.Radial.project_rod D hu)

end DiskCovering.N24.Lower.B15.Circle
