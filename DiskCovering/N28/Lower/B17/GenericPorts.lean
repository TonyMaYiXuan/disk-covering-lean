module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B17.MarkedGeometry
public import DiskCovering.N28.Lower.Classification.OwnerJensen
meta import DiskCovering.N28.Lower.B17.MarkedGeometry

@[expose] public section

namespace DiskCovering.N28.Lower.B17.MarkedBase
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (circumcenter length length_sq sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N28.Lower.Energy.Area.Network ClippedNinePorts.PortLinks
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
open DiskCovering.N28.Lower.Energy.Area.BandWords Classification.AnnularReading
open scoped BigOperators Classical

/-- The 26 unmarked DDS sources carry the signed boundary rod pairs, 26
circumcenter faces, and two charged polygon caps. Other upper-area expressions
occur with exact multiplier zero. -/
def genericShape (w : Word) (r : Row) : Charge → Bool
  | .equalPair h a b .. => decide (h.val<17 ∧ a.val=17+h.val ∧ b.val=17+(h.val+1)%17)
  | .face a b c .. => (faces w).any (fun f=>vertices w f == [a.val,b.val,c.val])
  | .diagonal a _ => decide (a.val<17)
  | .winding as _ => decide (as=cycle 0 17)
  | .lowerNorm a _ c => decide (17≤a.val ∧ a.val<34 ∧ c=(1-U)^2)
  | .upperNorm a _ c => decide (17≤a.val ∧ a.val<34 ∧ c=(1-U^2)/U^2)
  | .upperArea as t c => decide (t=0 ∨ (as=retained (tip w) ∧ c=capAt r 0) ∨ (as=cycle 34 9 ∧ c=capAt r 1))
  | _ => false

def genericSuffix (k : Nat) := B18.K9.Shell.NineShell.Links.suffix k ":0:None_None:::0"

private theorem strip_generic (k : Nat) : genericSuffix k/256^16=k := by
  change (256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*(256*k+58)+48)+58)+78)+111)+110)+101)+95)+78)+111)+110)+101)+58)+58)+58)+48)/256^16=k
  omega

def genericChecked (r : Row) :=
  let w:=DiskCovering.N28.Lower.B17.OrientedPorts.unpack 9 (r.key/256^16)
  if r.key=genericSuffix (appendDigits "" w) then r.charges.all (genericShape w r) else true

private theorem generic_indices : entries.all (fun e=>decide (e.kind=1 → e.labelIndex=0))=true := by native_decide

theorem read_generic {e : Entry} (he : e∈entries) {s : Shape} (fit : Fits e s) (kind : e.kind=1)
    (w : Word) (hlen : w.length=9) (digits : ∀a∈w,a≤6) {r : Row}
    (key : r.key=originalKey w e) (check : genericChecked r=true) : r.charges.all (genericShape w r)=true := by
  have hi:e.labelIndex=0:=(of_decide_eq_true (List.all_eq_true.mp generic_indices e he)) kind
  have spec:e.debt=0 ∧ e.yes=0 ∧ e.no=0 := by
    rcases fit.2 with h|⟨_,q⟩|⟨h,_⟩ <;> first | exact q | omega
  have hk:r.key=genericSuffix (appendDigits "" w) := by
    rw [key]; simp [originalKey,kind,hi,spec.1,spec.2.1,spec.2.2,tipText,genericSuffix]
    congr 1
    native_decide
  have eq:DiskCovering.N28.Lower.B17.OrientedPorts.unpack 9 (r.key/256^16)=w := by rw [hk,strip_generic,←hlen,DiskCovering.N28.Lower.B17.OrientedPorts.recover w digits]
  simpa only [genericChecked,eq,ite_eq_left hk] using check

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d} {w : Word}

namespace Chart

variable (L : Chart A hQ E w)

theorem switch_pair (hc : NormalizedCover d upperRadius) (i : Fin 17) :
    let a:=C.switch (L.ownerMap.edge i)
    let x:=d (C.owner (L.ownerMap.map i))
    let y:=d (C.owner (L.ownerMap.map (finRotate 17 i)))
    sqDist a x=sqDist a y ∧ sqDist a x≤upperRadius^2 := by
  dsimp only
  have hh:=C.switch_cells (L.ownerMap.edge i)
  have eq:=le_antisymm (hh.1.2 (C.owner (C.next (L.ownerMap.edge i)))) (hh.2.2 (C.owner (L.ownerMap.edge i)))
  have st:=L.ownerMap.step i
  have rod:=cell_distance_le hc.covering hh.1
  have rod':=cell_distance_le hc.covering hh.2
  rw [(boundary_next_eq_finRotate C)] at eq rod'
  by_cases hr : L.reverse = true
  · simp only [Classification.AnnularReading.Reading.edge,hr,ite_true] at eq rod' st ⊢
    rw [st] at eq rod'
    exact ⟨eq.symm,rod'⟩
  · simp only [Classification.AnnularReading.Reading.edge,hr] at eq rod st ⊢
    rw [st]
    exact ⟨eq,rod⟩

theorem circumcenter (hc : NormalizedCover d upperRadius) {a b c : Site} (f : Face) (hf : f∈faces w)
    (vs : vertices w f=[a.val,b.val,c.val]) :
    ∃ p : Point,sqDist p (L.point a)=sqDist p (L.point b) ∧ sqDist p (L.point a)=sqDist p (L.point c) ∧
      sqDist p (L.point a)≤upperRadius^2 := by
  obtain ⟨F,mem⟩:=L.real_face f hf
  have ha : a.val∈vertices w f := by simp [vs]
  have hb : b.val∈vertices w f := by simp [vs]
  have hc' : c.val∈vertices w f := by simp [vs]
  have A':=F.witness_mem hc.no_three_collinear _ (mem _ ha)
  have B':=F.witness_mem hc.no_three_collinear _ (mem _ hb)
  have C':=F.witness_mem hc.no_three_collinear _ (mem _ hc')
  have loc (i : Site) (hi:i.val∈vertices w f) : L.point i=reflected L.reverse (d (L.label i.val)) :=
    (congrArg L.point (index i)).symm.trans (L.center (vertex_bounds f hi).1 (vertex_bounds f hi).2)
  refine ⟨reflected L.reverse F.witness,?_⟩
  rw [loc _ ha,loc _ hb,loc _ hc']
  simp only [reflected_distance]
  exact ⟨le_antisymm (A'.2 _) (B'.2 _),le_antisymm (A'.2 _) (C'.2 _),cell_distance_le hc.covering A'⟩

theorem owner_norm (hc : NormalizedCover d upperRadius) {a : Site} (lo : 17≤a.val) (hi : a.val<34) :
    (((1-U)^2:ℚ):ℝ)≤sqNorm (L.point a) ∧ sqNorm (L.point a)≤(((1-U^2)/U^2:ℚ):ℝ)*(U:ℝ)^2 := by
  let i:Fin 17:=⟨a.val-17,by omega⟩
  have loc : a=siteAt (owner i) := (index a).symm.trans (congrArg siteAt (by dsimp [owner,i]; omega))
  rw [loc,L.owner_point,reflected_norm]
  let k:=C.owner (L.ownerMap.map i)
  have low : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have half : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have h:=Classification.OwnerJensen.owner_bounds C hc low half (L.ownerMap.map i)
  have h1 : 1-upperRadius≤Geometry.Basic.length (d k) := by
    have lower := (abs_le.mp h.2).1
    change -upperRadius ≤ Geometry.Basic.length (d k) - 1 at lower
    linarith only [lower]
  have sq:=sq_le_sq' (show -Geometry.Basic.length (d k)≤1-upperRadius by
    have pos : 0 < Geometry.Basic.length (d k) := h.1
    linarith only [half,pos]) h1
  rw [Geometry.Basic.length_sq] at sq
  have u : (U:ℝ)=upperRadius := by norm_num [U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]
  constructor
  · push_cast; rw [u]; exact sq
  · push_cast; rw [u]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 low.ne')]
    linarith only [hc.radial_wall k]

theorem generic_paid (hc : NormalizedCover d upperRadius) (r : Row)
    (P : DiskCovering.N28.Lower.B17.TwoDeep.clippedPolygon C E≤(capAt r 0:ℝ)*upperRadius^2)
    (S : B16.LowDegree.DeepPayment.outerArea A≤(capAt r 1:ℝ)*upperRadius^2)
    (q : Charge) (h : genericShape w r q=true) (ok : q.lowerOK=true) :
    energy q.terms L.point≤4*(q.budget:ℝ) := by
  by_cases zero : ∃ as c,q=Charge.upperArea as 0 c
  · obtain ⟨as,c,rfl⟩:=zero; exact zero_area_paid as c L.point
  apply q.paid L.point _ ok
  apply q.of_physical L.point _ ok
  cases q with
  | equalPair a b c x y f =>
    obtain ⟨ha,hb,hc'⟩:=of_decide_eq_true h
    let i:Fin 17:=⟨a.val,ha⟩
    have A' : a=siteAt i.val := (index a).symm
    have B' : b=siteAt (owner i) := (index b).symm.trans (congrArg siteAt hb)
    have C' : c=siteAt (owner (finRotate 17 i)) := (index c).symm.trans (congrArg siteAt (by
      simpa only [owner,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,i] using hc'))
    change sqDist _ _=sqDist _ _ ∧ sqDist _ _≤(U:ℝ)^2
    rw [A',B',C',L.anchor,L.owner_point,L.owner_point,show (U:ℝ)=upperRadius by norm_num [U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]]
    simpa only [reflected_distance] using L.switch_pair hc i
  | face a b c x y z n =>
    obtain ⟨f,hf,v⟩:=List.any_eq_true.mp h
    exact L.circumcenter hc f hf (eq_of_beq v)
  | winding as t =>
    have eq:as=cycle 0 17:=of_decide_eq_true h
    subst as; exact boundary_winding L.ownerMap L.point L.anchor hc
  | diagonal a t =>
    exact L.physical hc r P S (.diagonal a t) h
  | lowerNorm a t c =>
    obtain ⟨lo,hi,rfl⟩:=of_decide_eq_true h
    exact (L.owner_norm hc lo hi).1
  | upperNorm a t c =>
    obtain ⟨lo,hi,rfl⟩:=of_decide_eq_true h
    exact (L.owner_norm hc lo hi).2
  | upperArea as t c =>
    rcases of_decide_eq_true h with hz|hs
    · exact False.elim (zero ⟨as,c,hz ▸ rfl⟩)
    · exact L.physical hc r P S _ (decide_eq_true hs)
  | _ => simp [genericShape] at h

end Chart
end
end DiskCovering.N28.Lower.B17.MarkedBase
