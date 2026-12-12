module

public import DiskCovering.N28.Lower.B17.ActualRoutes
public import DiskCovering.N28.Lower.B18.K9.Shell.Links
public import DiskCovering.N28.Lower.B16.LowDegree.PortBalance
public import DiskCovering.N28.Lower.Classification.ManyPatch
meta import DiskCovering.N28.Lower.B17.ActualRoutes
meta import DiskCovering.N28.Lower.B18.K9.Shell.Links
meta import DiskCovering.N28.Lower.B16.LowDegree.PortBalance
meta import DiskCovering.N28.Lower.Classification.ManyPatch

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K9.NineBodies
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open B18.K9.Shell.NineShell.Links (Mask neighbor)
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt triangleCap)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Classification.AnnularReading
open Classification.OneDeepPatch (label)
open scoped BigOperators
structure Shape where
  a : Fin 9
  b : Fin 9
  tips : Mask
  deriving DecidableEq, Inhabited

def between (s : Shape) (i : Fin 9) : Prop := s.a < i ∧ i < s.b
instance (s : Shape) (i : Fin 9) : Decidable (between s i) := by unfold between; infer_instance
def tipsOn (s : Shape) (inside : Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin 9 =>
    neighbor s.tips i=true ∧ decide (between s i)=inside)).card
def leftDegree (s : Shape) := 2+(s.b.val-s.a.val)-tipsOn s true
def rightDegree (s : Shape) := 11-(s.b.val-s.a.val)-tipsOn s false
abbrev degreeLoss := DiskCovering.N28.Lower.B17.StarLoss.units
def loss (s : Shape) := max (degreeLoss (leftDegree s)) (degreeLoss (rightDegree s))

/-- Two non-ear tips bound the common deep edge. Consecutive ear tips share a
shell edge and cannot both occur. Degree counts include the opposite deep and both endpoints. -/
def allowed (s : Shape) : Prop :=
  s.a.val+2≤s.b.val ∧ s.b.val≤s.a.val+7 ∧ neighbor s.tips s.a=false ∧
  neighbor s.tips s.b=false ∧ (∀ i : Fin 9,neighbor s.tips i=true →
    neighbor s.tips (Fin.ofNat 9 (i.val+1))=false) ∧
  4≤leftDegree s ∧ leftDegree s≤9 ∧ 4≤rightDegree s ∧ rightDegree s≤9
instance (s : Shape) : Decidable (allowed s) := by unfold allowed; infer_instance

def consistent (w : List Nat) (s : Shape) : Prop := ∀ i : Fin 9,
  neighbor s.tips i=true → w.getD i.val 0≠0
instance (w : List Nat) (s : Shape) : Decidable (consistent w s) := by unfold consistent; infer_instance

def shapes := ((List.finRange 9).flatMap fun a => (List.finRange 9).flatMap fun b =>
  (List.finRange 512).map fun m => Shape.mk a b m).filter (fun s => decide (allowed s))

inductive Vertex where
  | rim (i : Fin 9)
  | deep (right : Bool)
  deriving DecidableEq

def Vertex.site : Vertex → Site
  | .rim i => siteAt (34+i.val)
  | .deep right => siteAt (if right then 44 else 43)

inductive Triangle where
  | ear (middle : Fin 9)
  | pair (right : Bool) (u v : Fin 9)
  | port (right : Bool) (i : Fin 9)
  deriving DecidableEq

def Triangle.vertices : Triangle → Vertex × Vertex × Vertex
  | .ear i => (.rim (i-1),.rim i,.rim (i+1))
  | .pair side u v => (.rim u,.rim v,.deep side)
  | .port side i => (.deep side,.deep (!side),.rim i)

def tri (f : Triangle) : List Arc :=
  let (u,v,z):=f.vertices
  [⟨u.site,v.site,1⟩,⟨v.site,z.site,1⟩,⟨z.site,u.site,1⟩]

def span (s : Shape) (right : Bool) : Nat :=
  if right then s.a.val+9-s.b.val else s.b.val-s.a.val

def slot (s : Shape) (right : Bool) (j : Nat) : Fin 9 :=
  Fin.ofNat 9 ((if right then s.b.val else s.a.val)+j)

def sideVertices (s : Shape) (right : Bool) : List Vertex :=
  .deep right::(List.range (span s right+1)).map (fun j=>.rim (slot s right j))

def arcs (s : Shape) (right : Bool) : List Arc :=
  let vs:=(sideVertices s right).map Vertex.site
  (vs.zip (vs.rotate 1)).map fun (i,j)=>⟨i,j,1⟩

def atStep (s : Shape) (right : Bool) (j : Nat) : Triangle :=
  let u:=slot s right j
  if neighbor s.tips (u+1) then .ear (u+1)
  else if neighbor s.tips u then .pair right (u-1) (u+1) else .pair right u (u+1)

def cells (s : Shape) (right : Bool) := (List.range (span s right)).map (atStep s right)

def onSide (s : Shape) (right : Bool) (i : Fin 9) : Prop :=
  i=s.a ∨ i=s.b ∨ decide (between s i) != right
instance (s : Shape) (right : Bool) (i : Fin 9) : Decidable (onSide s right i) := by
  unfold onSide; infer_instance

def sound (s : Shape) : Triangle → Prop
  | .ear u => neighbor s.tips u=true
  | .port _ i => i=s.a ∨ i=s.b
  | .pair side u v => onSide s side u ∧ onSide s side v ∧
      neighbor s.tips u=false ∧ neighbor s.tips v=false ∧
       (v=u+1 ∨ (v=u+2 ∧ neighbor s.tips (u+1)=true))
instance (s : Shape) (f : Triangle) : Decidable (sound s f) := by cases f <;> unfold sound <;> infer_instance

theorem mem_shapes (s : Shape) (hs : allowed s) : s∈shapes := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨s.a,List.mem_finRange _,List.mem_flatMap.mpr ⟨s.b,List.mem_finRange _,
    List.mem_map.mpr ⟨s.tips,List.mem_finRange _,rfl⟩⟩⟩,decide_eq_true hs⟩

def triangles : List Triangle := (List.finRange 9).map Triangle.ear ++
  [false,true].flatMap fun b => (List.finRange 9).flatMap fun i =>
    Triangle.port b i :: (List.finRange 9).map (Triangle.pair b i)

abbrev Node := Classification.ManyPatch.Node 10
abbrev Tile := Classification.ManyPatch.Tile 10
def nidx (side : Bool) : Node := if side then 10 else 9
def node (flip : Bool) : Vertex → Node
  | .rim i => Classification.ManyPatch.sh 10 i
  | .deep b => nidx (flip.xor b)
def corners (flip : Bool) (t : Triangle) : Tile :=
  {node flip t.vertices.1,node flip t.vertices.2.1,node flip t.vertices.2.2}
def readBody (X : Finset Tile) : Shape :=
  let ends:=(List.finRange 9).filter fun i => decide (corners false (.port false i)∈X)
  let mask:=(List.finRange 9).foldl (fun n i=>if corners false (.ear i)∈X then n+2^i.val else n) 0
  ⟨ends.getD 0 0,ends.getD 1 0,Fin.ofNat 512 mask⟩
def Compatible (X : Finset Tile) (s : Shape) (flip : Bool) : Prop :=
  (∀ t∈triangles,sound s t → corners flip t∈X) ∧
  Classification.OneDeepPatch.internal X (node flip (.deep false))=leftDegree s ∧
  Classification.OneDeepPatch.internal X (node flip (.deep true))=rightDegree s ∧
  ∀ i : Fin 9,neighbor s.tips i=true → Classification.OneDeepPatch.internal X (Classification.ManyPatch.sh 10 i)≤2
instance (X : Finset Tile) (s : Shape) (flip : Bool) : Decidable (Compatible X s flip) := by
  unfold Compatible; infer_instance
theorem listed (t : Triangle) : t∈triangles := by
  have side (b : Bool) : b∈[false,true] := by cases b <;> simp
  cases t with
  | ear i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  | port b i => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,side b,
      List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_cons_self⟩⟩)
  | pair b i j => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,side b,
      List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)⟩⟩)
def valid (X : Finset Tile) := let s:=readBody X
  decide (allowed s) && [false,true].any (fun b=>decide (Compatible X s b))
def space := Classification.ManyPatch.space 10 9
def checkBody (X : Finset Tile) := !(space.closed X && [false,true].all
  (fun b=>let m:=Classification.OneDeepPatch.internal X (nidx b); decide (4≤m ∧ m≤9))) || valid X
set_option maxRecDepth 200000 in
private theorem complete : let p:=Classification.OneDeepPatch.Fast.build space
    Classification.OneDeepPatch.Fast.run space p checkBody 11 ∅ ⟨p.waiting,p.free⟩=true := by native_decide

def checkFan (s : Shape) (side : Bool) := B16.LowDegree.PortBalance.agrees (arcs s side) ((cells s side).flatMap tri) &&
    (cells s side).all (fun t=>decide (sound s t))
private theorem fan_partitions : shapes.all (fun s=>checkFan s false && checkFan s true)=true := by native_decide
theorem partition {s : Shape} (hs : s∈shapes) (side : Bool) : checkFan s side=true := by
  have h:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp fan_partitions s hs)
  cases side <;> first | exact h.1 | exact h.2

noncomputable section
open scoped Classical
variable {d : Fin 28→Point} {C : BoundaryCycle d} {σ : ℝ} {A : Frame d σ C} {r : Bool}
variable (S : Reading 9 A.rim.size r)
structure Chart (S : Reading 9 A.rim.size r) where
  shape : Shape
  deep : Bool→Fin 28
  admissible : shape∈shapes
  positive : consistent (word A S) shape
  face : ∀ t,sound shape t → ∃ f : VoronoiFace d,
    f.val={ (match t.vertices.1 with | .rim i=>label A S i | .deep b=>deep b),
            (match t.vertices.2.1 with | .rim i=>label A S i | .deep b=>deep b),
            (match t.vertices.2.2 with | .rim i=>label A S i | .deep b=>deep b)}
  payment : (loss shape:ℝ)/10000*upperRadius^2≤DiskCovering.N28.Lower.B17.AnnularDeficit.deficit A

theorem chart (hb : C.count=17) (hk : A.rim.size=9) (Q : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (stars : ∀ z∈deepSites d,4≤(neighbors d z).card ∧ (neighbors d z).card≤9 ∧
      (DiskCovering.N28.Lower.B17.StarLoss.units (neighbors d z).card:ℝ)/10000*upperRadius^2≤DiskCovering.N28.Lower.B17.AnnularDeficit.deficit A) :
    Nonempty (Chart S) := by
  have hi := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,hb] at hi
  let L : Classification.ManyPatch.FrameSites 10 S := Classification.ManyPatch.chart S hk Q (by rw [Q]; omega)
  let X := L.T.patch
  let s := readBody X
  have hz (b : Bool) : L.T.node (nidx b)∈deepSites d := L.inDeep _ (by cases b <;> decide)
  have degree (b : Bool) : Classification.OneDeepPatch.internal X (nidx b)=(neighbors d (L.T.node (nidx b))).card :=
    (L.T.degree_inside _).trans (B16.LowDegree.InsideDegree.deep_count A _ (hz b))
  have range : [false,true].all (fun b=>let m:=Classification.OneDeepPatch.internal X (nidx b); decide (4≤m ∧ m≤9))=true := by
    apply List.all_eq_true.mpr
    intro b _
    rw [degree]
    exact decide_eq_true ⟨(stars _ (hz b)).1,(stars _ (hz b)).2.1⟩
  have R:=Classification.ManyPatch.represents S L hk hu hn
  have ok:=Classification.OneDeepPatch.Fast.sound space R checkBody (by rw [Classification.ManyPatch.count S L hk]; exact complete)
  have use : valid X=true := by
    have closed : space.closed X = true := space.closed_of_represents R
    change checkBody X = true at ok
    unfold checkBody at ok
    rw [closed, range] at ok
    exact ok
  obtain ⟨hs,rel⟩:=Bool.and_eq_true_iff.mp use
  obtain ⟨flip,_,h⟩:=List.any_eq_true.mp rel
  obtain ⟨faces,dl,dr,rim⟩:=of_decide_eq_true (p:=Compatible X s flip) h
  let deep (b : Bool) := L.T.node (node flip (.deep b))
  have pay (b : Bool) := (stars _ (hz (flip.xor b))).2.2
  have shell (i : Fin 9) := L.onShell i
  refine ⟨⟨s,deep,mem_shapes s (of_decide_eq_true hs),?_,?_,?_⟩⟩
  · intro i tip zero
    have a:=rim i tip
    have bound:=L.T.degree_inside (Classification.ManyPatch.sh 10 i)
    rw [shell] at bound
    have mem : label A S i∈shellSites d := (Finset.mem_inter.mp (A.rim.vertex_mem (S.map i))).2
    have ext:=B16.LowDegree.InsideDegree.fan_count A Q (S.map i)
    have ge:=interior_degree_at_least_four A.diagram.normalized hp (label A S i)
      (mem_interiorSites.mp (Finset.mem_filter.mp mem).1)
    have z : A.advance (S.map i)=0 := by
      unfold word at zero
      have hi : i.val < (List.ofFn (fun j : Fin 9 => A.advance (S.map j))).length := by simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        List.getElem_ofFn] at zero
      exact zero
    change Classification.OneDeepPatch.internal X (Classification.ManyPatch.sh 10 i)=B16.LowDegree.InsideDegree.inside A (label A S i) at bound
    change B16.LowDegree.InsideDegree.inside A (label A S i)+(A.advance (S.map i)+1)=(neighbors d (label A S i)).card at ext
    omega
  · intro t ht
    have hf:=faces t (listed t) ht
    let f : VoronoiFace d:=⟨L.T.push (corners flip t),(Finset.mem_filter.mp (Finset.mem_filter.mp hf).2).1⟩
    have atNode (v : Vertex) : L.T.node (node flip v)=(match v with | .rim i=>label A S i | .deep b=>deep b) := by
      cases v with
      | rim i=>exact shell i
      | deep b=>rfl
    exact ⟨f,by simp [f,Classification.OneDeepPatch.Chart.push,corners,atNode]⟩
  · change Classification.OneDeepPatch.internal X (nidx (flip.xor false))=leftDegree s at dl
    change Classification.OneDeepPatch.internal X (nidx (flip.xor true))=rightDegree s at dr
    rw [degree] at dl dr
    rw [loss,←dl,←dr]
    rcases le_total (degreeLoss (neighbors d (L.T.node (nidx (flip.xor false)))).card)
        (degreeLoss (neighbors d (L.T.node (nidx (flip.xor true)))).card) with le|ge
    · rw [max_eq_right le]; exact pay true
    · rw [max_eq_left ge]; exact pay false

end
end DiskCovering.N28.Lower.B17.K9.NineBodies
