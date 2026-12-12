module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePlacement

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchMesh
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDispatch DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRingExit DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreChart
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePlacement
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
structure Readout (k : Fin 4) (r : Bool) (w : Word) (back : Bool) (ps : List Pick) : Prop where
  good : (patch k ps)∈bank
  lo : 34≤(exteriorSource (patch k ps)).witnessStart
  endAt : (exteriorSource (patch k ps)).witnessStart+(selected (patch k ps)).length≤88
  unique : ((selected (patch k ps)).map (vertices (physical k ps back))).Nodup
  uniqueStar : ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.star (patch k ps)).map (vertices (physical k ps back))).Nodup
  uniqueAll : ((unionFaces (patch k ps)).map (vertices (physical k ps back))).Nodup
  wingLen : (wing (patch k ps)).length=2
  separated : vertices (physical k ps back) (bridges k).1≠vertices (physical k ps back) (bridges k).2
  ends : vertices (physical k ps back) ((wing (patch k ps)).getD 0 default)≠vertices (physical k ps back) ((wing (patch k ps)).getD 1 default)
  left : (vertices (physical k ps back) (bridges k).1).erase 43⊆vertices (physical k ps back) ((wing (patch k ps)).getD 0 default)
  right : (vertices (physical k ps back) (bridges k).2).erase 43⊆vertices (physical k ps back) ((wing (patch k ps)).getD 1 default)
  outerLeft : 43∉vertices (physical k ps back) ((wing (patch k ps)).getD 0 default)
  outerRight : 43∉vertices (physical k ps back) ((wing (patch k ps)).getD 1 default)
  leafLeft : 43∈vertices (physical k ps back) (bridges k).1
  leafRight : 43∈vertices (physical k ps back) (bridges k).2
  degree : (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.star (patch k ps)).length=2+(allocation k r).getD 1 0-(if leafMask k r=0 then 0 else 1)
  used : ∀t∈[(bridges k).1,(bridges k).2,((wing (patch k ps)).getD 0 default),((wing (patch k ps)).getD 1 default)]++DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.star (patch k ps)++unionFaces (patch k ps),t∈(selected (patch k ps))
  starOn : ∀t∈DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.star (patch k ps),43∈vertices (physical k ps back) t
  rows : ∀t∈(selected (patch k ps)),(∀n∈slots t,17≤n ∧ n<(exteriorSource (patch k ps)).witnessStart ∧ 17≤(physical k ps back) n ∧ (physical k ps back) n<44) ∧
    (∃n∈slots t,(physical k ps back) n<34) ∧
    ∃v∈rawExterior 9 (allocation k r) (leafMask k r) w,cyclic (image (physical k ps back) back t) v

  restored : tailChecks k r w back ps=true

theorem decode {k : Fin 4} {r back : Bool} {w : Word} {ps : List Pick}
    (checked : certified k r w back ps=true) : Readout k r w back ps := by
  simp only [certified,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,and_assoc] at checked
  rcases checked with ⟨a,b,c,d,e,g,h,j,l,m,n,o,q,s,z,degree,used,star,rows,restored⟩
  exact ⟨a,b,c,d,e,g,h,j,l,m,n,o,q,s,z,degree,used,star,rows,restored⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (V : Roles M.diagram (p:=p) (x:=x)) (i : Fin P.size) (B : Band M P V 8 i)
variable (hb : M.diagram.B=17) (k : Fin 4) (r back : Bool) (ps : List Pick)
local notation "W" => word M P V i B
local notation "T" => patch k ps
local notation "G" => selected T
local notation "f" => physical k ps back
local notation "u" => name M P V i
local notation "Crs" => bridges k

variable (kind : allocation k r=[V.l,V.q,V.r]) (mark : leafMask k r=B.leafMask)
variable (H : Readout k r (word M P V i B) back ps)

def oriented (t : Triangle) : Prop:=
  let n:=u ∘ f
  if back then paid M (n t.2.1) (n t.1) (n t.2.2) else paid M (n t.1) (n t.2.1) (n t.2.2)

include H kind mark hb in
theorem actual (t : Triangle) (h : t∈G) : oriented M P V i k back ps t:=by
  obtain ⟨v,vr,eq⟩:=(H.rows t h).2.2
  rw [kind,mark] at vr
  have orig:=all_raw_faces M P V i hb B v vr
  let a:=image f back t
  have paidAt : paid M (u a.1) (u a.2.1) (u a.2.2):=by
    rcases eq with eq|eq|eq
    · change a=v at eq;rw [eq];exact orig
    · change a=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.turn v at eq;rw [eq];exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreChart.rotate M orig
    · change a=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.turn (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.turn v) at eq;rw [eq];exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreChart.rotate M (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreChart.rotate M orig)
  cases back <;> exact paidAt

structure RealFace (s : ℕ→Fin M.diagram.m) (b : Bool) (t : Triangle) where
  F : M.diagram.Face
  labels : F.val={s t.1,s t.2.1,s t.2.2}
  directed : (if b then (s t.2.1,s t.1) else (s t.1,s t.2.1))∈directedEdges (positiveTriangle F)

include H kind mark hb in
theorem face_data (t : Triangle) (h : t∈G) : Nonempty (RealFace M (u ∘ f) back t) := by
  have v:=actual M P V i B hb k r back ps kind mark H t h
  cases back
  · obtain ⟨C⟩:=v;exact ⟨⟨C.face,C.labels,C.oriented⟩⟩
  · obtain ⟨C⟩:=v
    exact ⟨⟨C.face,by rw [C.labels];ext a;simp [or_left_comm],C.oriented⟩⟩

def actualFace (t : Triangle) : M.diagram.Face:=
  if h:t∈G then (Classical.choice (face_data M P V i B hb k r back ps kind mark H t h)).F else P.outsideFace i

local notation "F" => actualFace M P V i B hb k r back ps kind mark H

theorem face_at (t : Triangle) (h : t∈G) : (F t).val=(vertices f t).image u ∧
    (if back then (u (f t.2.1),u (f t.1)) else (u (f t.1),u (f t.2.1)))∈directedEdges (positiveTriangle (F t)):=by
  let q:=Classical.choice (face_data M P V i B hb k r back ps kind mark H t h)
  have eq : F t=q.F:=by simp [actualFace,h,q]
  rw [eq]
  exact ⟨by simpa [vertices] using q.labels,q.directed⟩

private theorem own_label (j : Fin 17) : localName k ps (17+j.val)=17+j.val:=by
  have jlim:=j.isLt
  simp [localName,show 17+j.val<35 by omega]

def base : Fin 17 := if back then (Classification.ShortSeparator.path D V.a (role k).sum).cast hb else V.a.cast hb

theorem owners (j : Fin 17) : u (f (17+j.val))=M.diagram.boundary.owner (ownerIndex D hb (base M V hb k back) back j):=by
  cases back
  · simpa [physical,own_label,base] using DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineForward.alignment M P V i hb j
  · simpa [physical,own_label,base] using DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.owners M P V i hb (role k).sum j

def chart : Chart D hb (exteriorSource T) where
  start:=base M V hb k back
  back:=back
  first:=H.lo
  last:=H.endAt
  site:=u ∘ f
  owner:=owners M P V i hb k back ps
  face:=fun j=>F (((selected (patch k ps)).getD) j default)
  corners:=by
    intro t j atJ a av
    have e:=List.mk_mem_zipIdx_iff_getElem?.mp atJ
    change G[j]?=some t at e
    have hit:=List.mem_of_getElem? e
    have bounds:=(H.rows t hit).1 a av
    have found : ((selected (patch k ps)).getD) j default=t:=by simp [List.getD_eq_getElem?_getD,e]
    rw [found,(face_at M P V i B hb k r back ps kind mark H t hit).1]
    refine ⟨bounds.1,bounds.2.1,Finset.mem_image.mpr ⟨f a,?_,rfl⟩⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at av
    rcases av with rfl|rfl|rfl <;> simp [vertices]

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchMesh
