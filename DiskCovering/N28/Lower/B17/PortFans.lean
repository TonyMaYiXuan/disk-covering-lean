module

public import DiskCovering.N28.Lower.Energy.FacePatch
public import DiskCovering.N28.Lower.B17.GenericPorts
meta import DiskCovering.N28.Lower.Energy.FacePatch
meta import DiskCovering.N28.Lower.B17.GenericPorts

@[expose] public section

namespace DiskCovering.N28.Lower.B17.PortFans
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.FacePatch ClippedNinePorts.PortLinks
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
open B18.K9.Shell.NineShell.Links (Mask neighbor)
open scoped BigOperators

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

def Triangle.face (f : Triangle) : DiskCovering.N28.Lower.Energy.Area.FacePatch.Face :=
  let (u,v,z):=f.vertices
  ⟨u.site,v.site,z.site⟩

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

def internal (s : Shape) (right : Bool) : List DiskCovering.N28.Lower.Energy.Area.FacePatch.Edge :=
  (List.range (span s right-1)).map fun j=>
    let u:=slot s right (j+1)
    if neighbor s.tips u then ((Vertex.rim (u-1)).site,(Vertex.rim (u+1)).site)
    else ((Vertex.deep right).site,(Vertex.rim u).site)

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

def checkFan (s : Shape) (right : Bool) : Bool :=
  let fs:=(cells s right).map Triangle.face
  let es:=internal s right
  decide ((fs.flatMap DiskCovering.N28.Lower.Energy.Area.FacePatch.Face.edges).Perm
    (((arcs s right).map directed ++ es) ++ es.map Prod.swap)) &&
    (cells s right).all (fun t=>decide (sound s t))

/-- Inspect only the nine rim labels and local directed edge cancellations.
Each true interior ear replaces two consecutive sector triangles by the
opposite diagonal. No angle or matrix computation occurs here. -/
theorem partition_checked : ∀(a b : Fin 9)(m : Mask), allowed ⟨a,b,m⟩ →
    checkFan ⟨a,b,m⟩ false=true ∧ checkFan ⟨a,b,m⟩ true=true := by native_decide

theorem check_of_allowed (s : Shape) (h : allowed s) (side : Bool) : checkFan s side=true := by
  obtain ⟨a,b,m⟩:=s
  have p:=partition_checked a b m h
  cases side <;> first | exact p.1 | exact p.2

def filling (s : Shape) (h : allowed s) (side : Bool) : Filling (arcs s side) where
  faces := (cells s side).map Triangle.face
  internal := internal s side
  signs := by
    intro a ha
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp ha
    left; rfl
  edges := of_decide_eq_true (Bool.and_eq_true_iff.mp (check_of_allowed s h side)).1

theorem area_bound (s : Shape) (h : allowed s) (side : Bool) (z : Site → Point) {r : ℝ}
    (hs : ∀t,sound s t → ∃ p : Point,sqDist p (z t.face.a)≤r^2 ∧
      sqDist p (z t.face.b)≤r^2 ∧ sqDist p (z t.face.c)≤r^2) :
    area (arcs s side) z≤(span s side:ℝ)*(triangleCap:ℝ)*r^2 := by
  have rod (f : Face) (hf : f∈(filling s h side).faces) :
      ∃ p : Point, sqDist p (z f.a)≤r^2 ∧ sqDist p (z f.b)≤r^2 ∧ sqDist p (z f.c)≤r^2 := by
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hf
    exact hs t (of_decide_eq_true (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (check_of_allowed s h side)).2 t ht))
  have p:=witness_bound (filling s h side) z rod
  simpa only [filling,cells,List.length_map,List.length_range] using p

end DiskCovering.N28.Lower.B17.PortFans
