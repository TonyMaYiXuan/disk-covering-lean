module

public import DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation
public import DiskCovering.N30.Lower.B17.Base16.Geometry000
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Leaf
open DiskCovering.N30.Lower.B16.Leaf (Cell Collar EdgeIn frame frame_order off ownerAt)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Classification.ShortCaps Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section

abbrev GraphFace := ℕ × ℕ × ℕ

def frameGrid (k : ℕ) : List GraphFace :=
  [(0,1,17),(1,2,17),(16,0,17),(17,2,16),(18+(k-1),0,16),(16,2,18)]

def shellGrid (w : List ℕ) (j : ℕ) : List GraphFace :=
  let u:=2+B15.Annulus.countBefore w j
  let h:=(w[j]?).getD 0
  (List.range h).map (fun a=>((u+a)%16,(u+a+1)%16,18+j)) ++
    (if j+1<w.length then [(18+j,(u+h)%16,18+(j+1))] else [])

def grid (w : List ℕ) := frameGrid w.length ++ (List.range w.length).flatMap (shellGrid w)

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {p x : Fin D.m}
variable {k : ℕ} {t : Fin k→ℕ} (C : Collar D p x k t)

def name (v : ℕ) : Fin D.m :=
  if v<16 then ownerAt D C.frame.start v else if v=16 then p else if v=17 then x
  else if h : v-18<k then C.shell ⟨v-18,h⟩ else p

theorem name_owner (hb : D.B=16) (v : ℕ) : name D C (v%16)=ownerAt D C.frame.start v := by
  rw [name,ite_eq_left (Nat.mod_lt _ (by decide))]
  apply congrArg D.boundary.owner
  apply Fin.ext
  simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb,Nat.add_mod_mod]

theorem name_parent : name D C 16=p:=by simp [name]
theorem name_leaf : name D C 17=x:=by simp [name]
theorem name_shell (j : Fin k) : name D C (18+j.val)=C.shell j:=by
  have small:=j.isLt
  simp [name,show ¬18+j.val<16 by omega,show 18+j.val≠16 by omega,
    show 18+j.val≠17 by omega,small]

theorem name_inj (hb : D.B=16) {a b : ℕ} (ha : a<18+k) (hb' : b<18+k)
    (same : name D C a=name D C b) : a=b := by
  have si (i : ℕ) : ownerAt D C.frame.start i∈unitBoundaryCells D.center:=D.boundary.owner_boundary _
  have ni (v : ℕ) (hv : 16≤v) (bound : v<18+k) : name D C v∈D.interiorSites:=by
    by_cases p' : v=16
    · subst v;rw [name_parent];exact C.frame.leaf.parent_mem
    by_cases x' : v=17
    · subst v;rw [name_leaf];exact C.frame.leaf.leaf_mem
    let j : Fin k:=⟨v-18,by omega⟩
    have eq : v=18+j.val:=by dsimp [j];omega
    rw [eq,name_shell];exact C.inside _
  by_cases ua : a<16
  · by_cases ub : b<16
    · simp only [name,ite_eq_left ua,ite_eq_left ub] at same
      have v:=congrArg Fin.val (D.boundary.owner_injective same)
      simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb] at v
      have sh : C.frame.start.val<16:=lt_of_lt_of_eq C.frame.start.isLt hb
      omega
    · have raw : name D C a∈unitBoundaryCells D.center:=by simpa [name,ua] using si a
      exact False.elim ((mem_interiorSites.mp (ni b (by omega) hb')) (same ▸ raw))
  by_cases ub : b<16
  · have raw : name D C b∈unitBoundaryCells D.center:=by simpa [name,ub] using si b
    exact False.elim ((mem_interiorSites.mp (ni a (by omega) ha)) (same.symm ▸ raw))
  have px:=C.frame.leaf.spoke.1
  have cases' (v : ℕ) (hv : ¬v<16) (h : v<18+k) : v=16 ∨ v=17 ∨ ∃ j : Fin k,v=18+j.val:=by
    by_cases m : 18≤v
    · exact Or.inr (Or.inr ⟨⟨v-18,by omega⟩,by change v=18+(v-18);omega⟩)
    · omega
  rcases cases' a ua ha with h|h|⟨i,h⟩ <;> subst a <;>
    rcases cases' b ub hb' with h|h|⟨j,h⟩ <;> subst b <;>
    simp only [name_parent,name_leaf,name_shell] at same <;> first
    | rfl
    | exact False.elim (px same)
    | exact False.elim (px same.symm)
    | exact False.elim ((C.separate _).1 same)
    | exact False.elim ((C.separate _).2 same)
    | exact False.elim ((C.separate _).1 same.symm)
    | exact False.elim ((C.separate _).2 same.symm)
    | exact congrArg (fun z : Fin k=>18+z.val) (C.shell.injective same)

theorem cell_rotate {a b c : Fin D.m} (h : Cell D a b c) : Cell D c a b := by
  obtain ⟨f,e,hf⟩:=h
  obtain ⟨z,hz,_,_,_,bz,az,_⟩:=directed_edge_owners D.normalizedCover f e
  have same : z=c:=by rw [hf] at hz;simpa [az.symm,bz.symm] using hz
  have edge:=(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover f) e
    (positiveTriangle_vertices f ▸ hz) az.symm bz.symm).2
  exact ⟨f,same ▸ edge,by rw [hf];ext y;simp [or_comm,or_left_comm]⟩

theorem cell_positive {a b c : Fin D.m} (h : Cell D a b c) :
    0<orient (D.center a) (D.center b) (D.center c) := by
  obtain ⟨f,e,hf⟩:=h
  obtain ⟨z,hz,_,_,_,bz,az,o⟩:=directed_edge_owners D.normalizedCover f e
  have same : z=c:=by rw [hf] at hz;simpa [az.symm,bz.symm] using hz
  exact same ▸ o

private theorem frame_cell (pos : 0<k) {f : GraphFace} (hf : f∈frameGrid k) :
    Cell D (name D C f.1) (name D C f.2.1) (name D C f.2.2) := by
  let F:=C.frame
  let O:=ownerAt D F.start
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=F.vertices
  obtain ⟨e0,e1,e2,e3,e4,e5⟩:=frame_order F
  have nm (v : ℕ) (hv : v<16) : name D C v=O v:=by simp [name,hv,O,F]
  let j : Fin k:=⟨k-1,by omega⟩
  let z : Fin k:=⟨0,pos⟩
  have last : name D C (18+(k-1))=F.wing 0:=(name_shell D C j).trans (C.last j (by dsimp [j];omega))
  have fst : name D C 18=F.wing 1:=(name_shell D C z).trans (C.first z rfl)
  have settle (g : D.Face) (a b c : Fin D.m) (e : EdgeIn g a b) (eq : g.val={a,b,c}) : Cell D a b c:=⟨g,e,eq⟩
  simp only [frameGrid,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [nm 0 (by decide),nm 1 (by decide),nm 2 (by decide),name_parent,name_leaf,last,fst]
  · exact settle _ _ _ _ e0 (by rw [h0];ext y;simp [O,or_left_comm,or_comm])
  · exact settle _ _ _ _ e1 (by rw [h1];ext y;simp [O,or_left_comm,or_comm])
  · exact settle _ _ _ _ e2 (by rw [h2];ext y;simp [O,or_comm])
  · apply cell_rotate D
    exact settle _ _ _ _ e3 (by rw [h3];ext y;simp [O,or_assoc,or_comm])
  · apply cell_rotate D
    exact settle _ _ _ _ e4 (by rw [h4];ext y;simp [O,or_left_comm])
  · exact settle _ _ _ _ e5 h5

theorem grid_cell (hb : D.B=16) (hk : 9≤k ∧ k≤11) (f : GraphFace)
    (hf : f∈grid (List.ofFn t)) :
    Cell D (name D C f.1) (name D C f.2.1) (name D C f.2.2) := by
  rcases List.mem_append.mp hf with cap|band
  · apply frame_cell D C (by omega)
    simpa only [List.length_ofFn] using cap
  obtain ⟨j,hj,member⟩:=List.mem_flatMap.mp band
  have bound : j<k:=by simpa only [List.mem_range,List.length_ofFn] using hj
  let i : Fin k:=⟨j,bound⟩
  have digit : ((List.ofFn t)[j]?).getD 0=t i:=by
    simp [List.getElem?_eq_getElem (show j<(List.ofFn t).length by simpa using bound),i]
  simp only [shellGrid,digit,List.length_ofFn,List.mem_append] at member
  rcases member with left|right
  · obtain ⟨a,ha,eq⟩:=List.mem_map.mp left
    subst f
    have hit:=C.soo i a (List.mem_range.mp ha)
    change Cell D (name D C ((2+off t i+a)%16)) (name D C ((2+off t i+a+1)%16)) (name D C (18+i.val))
    rw [name_owner D C hb,name_owner D C hb,name_shell D C i]
    exact hit
  · split at right
    next join =>
      have eq:=List.mem_singleton.mp right
      subst f
      let l : Fin k:=⟨j+1,join⟩
      have hit:=C.sso i l rfl
      change Cell D (name D C (18+i.val)) (name D C ((2+off t i+t i)%16)) (name D C (18+l.val))
      rw [name_owner D C hb,name_shell D C i,name_shell D C l]
      exact hit
    next => simp at right

theorem grid_positive (hb : D.B=16) (hk : 9≤k ∧ k≤11) (f : GraphFace)
    (hf : f∈grid (List.ofFn t)) :
    0<orient (D.center (name D C f.1)) (D.center (name D C f.2.1)) (D.center (name D C f.2.2)) :=
  cell_positive D (grid_cell D C hb hk f hf)

def originalGrid (hb : D.B=16) (hk : 9≤k ∧ k≤11)
    (f : {f : GraphFace // f∈grid (List.ofFn t)}) : D.Face :=
  (grid_cell D C hb hk f.val f.property).choose

theorem originalGrid_cell (hb : D.B=16) (hk : 9≤k ∧ k≤11)
    (f : {f : GraphFace // f∈grid (List.ofFn t)}) :
    EdgeIn (originalGrid D C hb hk f) (name D C f.val.1) (name D C f.val.2.1) ∧
    (originalGrid D C hb hk f).val={name D C f.val.1,name D C f.val.2.1,name D C f.val.2.2} :=
  (grid_cell D C hb hk f.val f.property).choose_spec

end
end DiskCovering.N30.Lower.B17.Base16.B16.Leaf
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Circle (mirror)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram
open scoped Classical

/-- The root of each cap carries its original free witness, its oriented kernel
triangle and the third vertex of the opposite cap face. -/
structure RootFace where
  w : ℕ
  tri : Tri
  opposite : ℕ
  deriving Inhabited

structure Cap where
  chain : List ℕ
  faces : List Tri
  roots : List RootFace
  loose : List ℕ
  ends : List (ℕ×ℕ)
  radial : List (ℕ×ℕ)

def four (i n : ℕ) : Cap :=
  let a:=16+i
  let b:=a+2
  ⟨[i,a,n,b,(i+3)%16],[(a,a+1,b)],[⟨n,(a,b,n+1),a+1⟩],
    [i+1,i+2],[(a,3),(b,3)],[(n,4)]⟩

def six (i n : ℕ) (ear : Bool) : Cap :=
  let a:=16+i
  let b:=a+3
  let faces:=if ear then [(a,a+1,a+2),(a,a+2,n),(a+2,b,n)]
    else [(a,a+1,n),(a+1,a+2,n),(a+2,b,n)]
  ⟨[i,a,n+1,n,n+2,b,(i+4)%16],faces,
    [⟨n+1,(a,n,n+3),if ear then a+2 else a+1⟩,⟨n+2,(n,b,n+4),a+2⟩],
    [i+1,i+2,i+3],[(a,5),(b,5)],[(n,9),(n+1,8),(n+2,8)]⟩

structure Charge where
  form : QForm
  bias : ℚ
  rate : ℚ
  equality : Bool

def distVec (a b : ℕ) := leg (node a) (node b)
def neg (s : QForm) : QForm:=scale (-1) s

def faceRods (w : ℕ) (f : Tri) : List Vec := (corners f).map (distVec w)

def pinRods : List (ℕ×Vec) := (List.range 16).flatMap fun i=>
  [(i,distVec i (16+i)),((i+1)%16,distVec ((i+1)%16) (16+i))]

def cornersOfChain : List ℕ → List Tri
  | a::b::c::xs => (a,b,c)::cornersOfChain (b::c::xs)
  | _ => []

def chargeRod (v : Vec) : Charge:=⟨formRod v,0,1,false⟩
def chargePin (i : ℕ) : Charge:=⟨diag (pin i),1,0,true⟩

namespace Layout

def first (s : ℕ) := if s=0 then four 0 32 else six 0 32 (decide (s=1))
def second (s u : ℕ) := six u (if s=0 then 34 else 37) false
def base (s : ℕ) : ℕ:=if s=0 then 39 else 42
def caps (s u : ℕ) := (first s).faces++(second s u).faces
def roots (s u : ℕ) := (first s).roots++(second s u).roots
def selected (s u : ℕ) := caps s u++(roots s u).map DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.RootFace.tri
def loose (s u : ℕ) := (first s).loose++(second s u).loose
def equalPins (s u : ℕ) := (pinRods.drop 1).filter (fun p=>!(loose s u).contains p.1)
def incidence (s u : ℕ) := (roots s u).flatMap (fun f=>faceRods f.w f.tri)
def mirror (f : RootFace) : Vec := [(node f.opposite,1),(node f.tri.1,-1),(node f.tri.2.1,-1),(node f.w,1)]
def legs (s u : ℕ) := incidence s u++((caps s u).zipIdx.flatMap (fun p=>faceRods (base s+p.2) p.1))++
  (roots s u).map mirror
def fixed (s u : ℕ) := (equalPins s u).map Prod.snd++incidence s u
def outerRates (s u : ℕ) : List (ℕ×ℕ) :=
  let ends:=(first s).ends++(second s u).ends
  (List.range 16).map (fun i=>(16+i,((ends.find? fun v=>decide (v.1=16+i)).map Prod.snd).getD 1))
def power (s u : ℕ) := outerRates s u++(first s).radial++(second s u).radial
def bends (s u : ℕ) := cornersOfChain (first s).chain++cornersOfChain (second s u).chain
def support (f : RootFace) : List Tri :=
  [(f.tri.1,f.tri.2.1,f.w),(f.tri.2.1,f.tri.2.2,f.w),(f.tri.2.2,f.tri.1,f.w)]
def positive (s u : ℕ) := caps s u++(roots s u).flatMap support

end Layout

def localCharges (shape shift : ℕ) : List Charge×List Charge :=
  let selected:=Layout.selected shape shift
  let cut:=cycle own++neg (selected.flatMap triangle)
  let radial:=(Layout.power shape shift).map (fun v=>
    (⟨diag (node v.1)++neg (diag (pin 0)),0,-(v.2:ℚ),false⟩ : Charge))
  let equal:=(Layout.fixed shape shift).map (fun v=>
    (⟨formRod v++neg (formRod (distVec 0 16)),0,0,true⟩ : Charge))
  let turns:=(Layout.bends shape shift).map (fun f=>(⟨triangle f,0,0,false⟩ : Charge))
  let positive:=(Layout.positive shape shift).map (fun f=>(⟨neg (triangle f),0,0,false⟩ : Charge))
  ((Layout.legs shape shift).map chargeRod,[⟨cut,0,(42-(selected.length:ℚ))*triCap,false⟩]++radial++equal++turns++positive)

def charges (shape shift : ℕ) : List Charge :=
  let (legs,faces):=localCharges shape shift
  (((pinRods.map (fun p=>chargeRod p.2))++legs)++((List.range 16).map chargePin))++faces

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.ElevenLow.Star
open K11.Star.ElevenLow (Key coefficient degree polygon)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross length_sq vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {c : Fin n→Point} {r : ℝ} {z : Fin n}

theorem opposite {a b : Fin n} (f : IncidentFace c z) (corners : f.val.val={z,a,b}) :
    oppositeLength f^2=sqDist (c a) (c b):=by
  have other {i : Fin 2} : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other f i=a ∨ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.other f i=b:=by
    have e:=other_mem f i;rw [corners] at e
    simpa only [Finset.mem_insert,Finset.mem_singleton,other_ne f i,false_or] using e
  rcases other (i:=0) with h|h <;> rcases other (i:=1) with e|e
  · exact ((other_distinct f) (h.trans e.symm)).elim
  · rw [oppositeLength,length_sq,h,e]; rfl
  · rw [oppositeLength,length_sq,h,e]; exact sqDist_swap _ _
  · exact ((other_distinct f) (h.trans e.symm)).elim

private theorem on_cycle (C : Circuit c z) (k : Key) (size : C.size=degree k) (U : ℝ) (positive : 0<U) :
    (∑f : IncidentFace c z,area f.val U)≤
      ((coefficient k:ℝ)/100000)*(∑f : IncidentFace c z,oppositeLength f^2)/U^2:=by
  let q (i : Fin C.size):=vsub (c (C.vertex i).val) (c z)
  have period (m : ℕ) (hm : m=degree k) (v : Fin m→Point) :
      (∑i,cross (v i) (v (finRotate _ i)))/2≤
      ((coefficient k:ℝ)/100000)*∑i,sqDist (v i) (v (finRotate _ i)):=by
    subst m;exact polygon k v
  have geometric:=period _ size q
  have one (i : Fin C.size) :
      area (C.faces i).val U*U^2=cross (q i) (q (finRotate _ i))/2:=by
    let a:=(C.vertex i).val;let b:=(C.vertex (finRotate _ i)).val
    have za : z≠a:=(C.vertex i).property.1
    have zb : z≠b:=(C.vertex (finRotate _ i)).property.1
    have ab : a≠b:=by
      intro same
      have hp : 0<orient (c z) (c a) (c b):=C.positive i
      rw [same] at hp;simp [orient,cross] at hp;linarith only [hp]
    have corners : (C.faces i).val.val={z,a,b}:=C.corners i
    rw [named_area (C.faces i).property (show a∈(C.faces i).val.val by rw [corners];simp)
      (show b∈(C.faces i).val.val by rw [corners];simp) za zb ab,abs_of_pos (C.positive i)]
    change orient (c z) (c a) (c b)/(2*U^2)*U^2=orient (c z) (c a) (c b)/2
    field_simp [positive.ne']
  have side (i : Fin C.size) : sqDist (q i) (q (finRotate _ i))=oppositeLength (C.faces i)^2:=by
    rw [opposite (C.faces i) (C.corners i)];dsimp [q,sqDist,vsub];ring
  rw [←C.faces.sum_comp (fun f=>area f.val U),←C.faces.sum_comp (fun f=>oppositeLength f^2)]
  apply (le_div_iff₀ (sq_pos_of_pos positive)).mpr
  rw [Finset.sum_mul];simp_rw [one];rw [←Finset.sum_div];simp_rw [side] at geometric
  exact geometric

/-- The opposite-edge squares and the areas come from the same complete
Voronoi star, numbered with the positive cyclic successor of its true faces. -/
theorem physical (h : NormalizedCover c r) (hz : z∉unitBoundaryCells c) (k : Key)
    (card : (neighbors c z).card=degree k) (U : ℝ) (positive : 0<U) :
    (∑f : IncidentFace c z,area f.val U)≤
      ((coefficient k:ℝ)/100000)*(∑f : IncidentFace c z,oppositeLength f^2)/U^2:=by
  obtain ⟨C⟩:=full_cycle h hz
  have len:=Fintype.card_congr C.faces
  rw [Fintype.card_fin,incident_card_eq_neighbor_card h hz,card] at len
  exact on_cycle C k len U positive

end
end DiskCovering.N30.Lower.B17.Base16.ElevenLow.Star
end

section
namespace DiskCovering.N30.Lower.B17.Base16.Separator
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open Classification.ShortSeparator (path)
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

structure ShellSide where
  i : Fin D.B
  k : ℕ
  C : Classification.ThreeEdge.Cut D i (path D i k)
  left_shell : C.p∈shellSites D.center
  right_shell : C.s∈shellSites D.center
  small : (Classification.ThreeEdge.insideSites D C).card≤2
  empty_deep : Disjoint (Classification.ThreeEdge.insideSites D C) (deepSites D.center)

abbrev ShortCapacity := ∀ {i : Fin D.B} {k : ℕ} (C : Classification.ThreeEdge.Cut D i (path D i k)),
  0<k → k+10≤D.B → (Classification.ThreeEdge.insideSites D C).card≤2

variable {D} (W : ShellSide D)
def ShellSide.base := edgeOfAdjacent W.C.middle.symm
def ShellSide.contains (f : D.Face) := f∈Classification.ThreeEdge.capFaces D W.C

theorem ShellSide.excludes {f : D.Face} (hf : W.contains f) {x : Fin D.m} (xf : x∈f.val) :
    x∉deepSites D.center:=by
  intro dx
  obtain ⟨inner,ns⟩:=Finset.mem_sdiff.mp dx
  exact Finset.disjoint_left.mp W.empty_deep
    (Finset.mem_filter.mpr ⟨inner,(fun h=>ns (h.symm ▸ W.left_shell)),
      (fun h=>ns (h.symm ▸ W.right_shell)),f,hf,xf⟩) dx

variable (D)
theorem two_touch {e : Edge D.center} {f g : D.Face} (ne : f≠g) (hf : touch f e) (hg : touch g e) :
    Finset.univ.filter (fun u : D.Face=>touch u e)={f,g}:=by
  apply (Finset.eq_of_subset_of_card_le _ _).symm
  · exact Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩))
  · rw [Finset.card_pair ne];exact touching_faces_card_le_two D.normalizedCover e

variable {D}
theorem ShellSide.across (e : Edge D.center) (iq : e.val⊆Q D) (off : e≠W.base) {f g : D.Face}
    (tf : touch f e) (tg : touch g e) (hf : W.contains f) : W.contains g:=by
  have z : edgeCoefficient (Classification.ThreeEdge.coefficients D W.C) e=0:=by
    rw [Classification.ThreeEdge.cap_edge,Classification.ThreeEdge.interior_chain D W.C e iq];exact ite_eq_right off
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonzero_across_edge D.normalizedCover _ e z tf tg (Finset.mem_filter.mp hf).2⟩

theorem ShellSide.opposite {f g : D.Face} (ne : f≠g) (hf : touch f W.base) (hg : touch g W.base)
    (fn : ¬W.contains f) : W.contains g:=by
  have iq : W.base.val⊆Q D:=Finset.insert_subset_iff.mpr ⟨W.C.s_inside,Finset.singleton_subset_iff.mpr W.C.p_inside⟩
  have coef:=Classification.ThreeEdge.cap_edge D W.C W.base
  rw [Classification.ThreeEdge.interior_chain D W.C _ iq,edgeCoefficient_eq_filter,two_touch D ne hf hg,Finset.sum_pair ne] at coef
  have z : Classification.ThreeEdge.coefficients D W.C f=0:=by by_contra hn;exact fn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
  intro gz
  rw [z,gz,zero_add,atom,ShellSide.base,ite_eq_left rfl] at coef
  exact zero_ne_one coef

variable (D)
theorem shell_side (upper : D.B≤18) (cap : ShortCapacity D) (hU : D.rho<upperRadius)
    {x y : Fin D.m} (sx : x∈shellSites D.center) (sy : y∈shellSites D.center)
    (xy : VoronoiAdjacent D.center x y) {f g : D.Face} (ne : f≠g)
    (cf : f.val⊆Q D) (cg : g.val⊆Q D) (tf : touch f (edgeOfAdjacent xy)) (tg : touch g (edgeOfAdjacent xy)) :
    ∃ W : ShellSide D,W.base=edgeOfAdjacent xy:=by
  have owner {z : Fin D.m} (sh : z∈shellSites D.center) : ∃i : Fin D.B,VoronoiAdjacent D.center z (O D i):=by
    obtain ⟨o,ho,adj⟩:=(Finset.mem_filter.mp sh).2
    obtain ⟨i,eq⟩:=(D.boundary.owner_range o).mp ho
    exact ⟨i,by change VoronoiAdjacent D.center z (D.boundary.owner i); rw [eq]; exact adj⟩
  obtain ⟨a,xa⟩:=owner sx
  obtain ⟨b,yb⟩:=owner sy
  have ab : a≠b:=by
    rintro rfl
    obtain ⟨t,eq⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points xy yb xa.symm
    have tt : touch t (edgeOfAdjacent xy):=by change ({x,y}:Finset _)⊆t.val;rw [eq];simp
    have v : t∈Finset.univ.filter (fun u : D.Face=>touch u (edgeOfAdjacent xy)):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,tt⟩
    rw [two_touch D ne tf tg,Finset.mem_insert,Finset.mem_singleton] at v
    have ct : t.val⊆Q D:=v.elim (fun h=>h.symm ▸ cf) (fun h=>h.symm ▸ cg)
    exact out D a (ct (by rw [eq];simp))
  have left:=(Finset.mem_filter.mp sx).1
  have right:=(Finset.mem_filter.mp sy).1
  rcases Classification.ShortCaps.shorter_order D a b ab upper with ⟨k,k0,k9,kB,e⟩|⟨k,k0,k9,kB,e⟩
  · subst b
    let C : Classification.ThreeEdge.Cut D a (path D a k):=⟨⟨x,y,xa.symm,xy,yb⟩,left,right⟩
    have long:=ten_edges D (b:=D.B-k) (by omega) hU C.toChain
    exact ⟨⟨a,k,C,sx,sy,cap C k0 (by omega),deep_free D C (cap C k0 (by omega))⟩,Subtype.ext (Finset.pair_comm y x)⟩
  · subst a
    let C : Classification.ThreeEdge.Cut D b (path D b k):=⟨⟨y,x,yb.symm,xy.symm,xa⟩,right,left⟩
    have long:=ten_edges D (b:=D.B-k) (by omega) hU C.toChain
    exact ⟨⟨b,k,C,sy,sx,cap C k0 (by omega),deep_free D C (cap C k0 (by omega))⟩,rfl⟩

end
end DiskCovering.N30.Lower.B17.Base16.Separator
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B18.CappedArc

abbrev Reader (α : Type) := StateT DiskCovering.Exact.Certificate.CompactStream.Cursor Option α

def readQ : Reader ℚ := do
  let n ← DiskCovering.Exact.Certificate.CompactStream.readInt
  let d ← DiskCovering.Exact.Certificate.CompactStream.readNat
  guard (0 < d)
  return (n : ℚ)/d

def readCharge : Reader Charge := do
  let tag ← DiskCovering.Exact.Certificate.CompactStream.readNat
  match tag with
  | 0 => return .rod (←DiskCovering.Exact.Certificate.CompactStream.readNat) (←DiskCovering.Exact.Certificate.CompactStream.readNat) (←DiskCovering.Exact.Certificate.CompactStream.readNat)
  | 1 => return .tie (←DiskCovering.Exact.Certificate.CompactStream.readNat) (←DiskCovering.Exact.Certificate.CompactStream.readNat) (←DiskCovering.Exact.Certificate.CompactStream.readNat) (←DiskCovering.Exact.Certificate.CompactStream.readInt)
  | 2 => return .unit (←DiskCovering.Exact.Certificate.CompactStream.readNat) (←DiskCovering.Exact.Certificate.CompactStream.readInt)
  | 3 =>
    let i ← DiskCovering.Exact.Certificate.CompactStream.readNat
    let j ← DiskCovering.Exact.Certificate.CompactStream.readNat
    let s : Sector := ⟨←readQ,←readQ,←readQ,←readQ,←readQ⟩
    return .sector i j s (←DiskCovering.Exact.Certificate.CompactStream.readNat)
  | _ => failure

def readRow : Reader Row := do
  return ⟨←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat,←DiskCovering.Exact.Certificate.CompactStream.readNat,←readQ,←readQ,←readQ,
    ←DiskCovering.Exact.Certificate.CompactStream.readList readCharge⟩

end DiskCovering.N30.Lower.B17.Base16.B18.CappedArc
end
