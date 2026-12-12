module

public import DiskCovering.N30.Lower.B17.Rings.RingMesh
public import DiskCovering.N30.Lower.B17.FourDeep.Anchor

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Rings.RingRows
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.N30.Lower.B17.Rings.RingMesh DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Fin.NatCast

inductive Row (k : ℕ) where
  | outer (j : Fin k) (t : ℕ)
  | rim (j : Fin k)
  | ear (j : Fin k) (a : Fin 3)
  | core (a b c : Fin 13)
  deriving Inhabited, DecidableEq

def ownerId (i : Fin 17) : Fin 30 := ⟨i.val,by omega⟩
def innerId (i : Fin 13) : Fin 30 := ⟨17+i.val,by omega⟩
def shellLabel {k : ℕ} (i : Fin k) : Fin 13 := (i.val:Fin 13)
def pinNode (j : Fin 17) : Fin 88 := ⟨71+j.val,by omega⟩
def centerNode (j : Fin 30) : Fin 88 := ⟨70-j.val,by omega⟩
def faceNode (j : Fin 41) : Fin 88 := ⟨40-j.val,by omega⟩

variable {k : ℕ} [NeZero k]
def Row.corners (w : Code k) : Row k→Fin 3→Fin 30
  | .outer j t=>![innerId (shellLabel j),ownerId (location w j t),ownerId (location w j (t+1))]
  | .rim j=>![innerId (shellLabel j),innerId (shellLabel (j+1)),ownerId (walked w (j.val+1))]
  | .ear j a=>let v:=location w j a.val;![ownerId v,ownerId (v+1),ownerId (v+2)]
  | .core a b c=>![innerId a,innerId b,innerId c]

def Row.good (w : Code k) (ts : Finset (Finset (Fin 13))) : Row k→Bool
  | .outer j t=>decide (t<widthAt w j)
  | .rim _=>true
  | .ear j a=>decide (w.ear=some (j,a))
  | .core a b c=>decide (({a,b,c}:Finset (Fin 13))∈ts)

def allRows (w : Code k) (ts : Finset (Finset (Fin 13))) : List (Row k) :=
  let actual:=List.finRange k
  let nn:=List.finRange 13
  let core:=nn.flatMap fun a=>nn.flatMap fun b=>nn.filterMap fun c=>
    if a<b ∧ b<c ∧ ({a,b,c}:Finset _)∈ts then some (.core a b c) else none
  (actual.flatMap fun j=>(List.range (widthAt w j)).map (Row.outer j)) ++
    actual.map Row.rim ++ (w.ear.toList.map fun (j,a)=>Row.ear j a) ++ core

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=k) (hb : M.diagram.B=17) (p : Motion k)
local notation "D" => M.diagram
variable (inside : Fin 13→Fin M.diagram.m)
def siteName (j : Fin 30) : Fin M.diagram.m :=
  if h:j.val<17 then owner M P hk hb p ⟨j.val,h⟩ else inside ⟨j.val-17,by omega⟩

theorem outer_name (i : Fin 17) :
    siteName M P hk hb p inside (ownerId i)=owner M P hk hb p i := by
  simp [siteName,ownerId,i.isLt]
theorem inner_name (i : Fin 13) : siteName M P hk hb p inside (innerId i)=inside i := by
  simp [siteName,innerId]

private theorem ports (j : Fin k) :
    ({p.site j,p.site (j+1)}:Finset _)={portEquiv p j,portEquiv p j+1} := by
  cases b:p.back
  · simp [portEquiv,b,site_equiv,RingMesh.Motion.site,add_assoc]
  · have a : p.start-(j+1)+1=p.start-j:=by abel
    simp [portEquiv,b,site_equiv,RingMesh.Motion.site,a,Finset.pair_comm]

theorem actual_face_by (ts : Finset (Finset (Fin 13)))
    (core : ∀t∈ts,∃f:M.diagram.Face,f.val=t.image inside)
    (shell : ∀j : Fin k,inside (shellLabel j)=P.vertex (receiver hk p j))
    (w : Code k) (net : Mesh M P hk hb p w) (r : Row k) (good : r.good w ts=true) :
    ∃f : M.diagram.Face,∀j : Fin 3,siteName M P hk hb p inside (r.corners w j)∈f.val := by
  cases r with
  | core a b c=>
    have hit : ({a,b,c}:Finset _)∈ts:=of_decide_eq_true good
    obtain ⟨f,eq⟩:=core _ hit
    refine ⟨f,?_⟩;intro j;rw [eq]
    change _∈({a,b,c}:Finset _).image inside
    fin_cases j <;> simp [Row.corners,inner_name]
  | outer j t=>
    obtain ⟨f,eq,_⟩:=net.exterior j t (of_decide_eq_true good)
    refine ⟨f,?_⟩;intro d;rw [eq]
    fin_cases d <;> simp [Row.corners,inner_name,outer_name,shell]
  | ear j a=>
    obtain ⟨f,eq,_⟩:=net.ear j a (of_decide_eq_true good)
    refine ⟨f,?_⟩;intro d;rw [eq]
    fin_cases d <;> simp [Row.corners,outer_name]
  | rim j=>
    let u:=portEquiv p j
    let f:=P.outsideFace (u.cast hk.symm)
    let name (i : Fin k):=P.vertex (i.cast hk.symm)
    have pair:=congrArg (Finset.image name) (ports p j)
    simp only [Finset.image_insert,Finset.image_singleton] at pair
    have add:=congrArg (fun t:Finset (Fin M.diagram.m)=>t∪{P.support (u.cast hk.symm)}) pair
    have eq:{P.vertex (receiver hk p j),P.vertex (receiver hk p (j+1)),P.support (u.cast hk.symm)}=f.val:=by
      rw [show f=P.outsideFace (u.cast hk.symm) by rfl,P.outside_vertices]
      simpa only [u,name,receiver,rim_step M P hk,Finset.insert_union,Finset.singleton_union] using add
    refine ⟨f,?_⟩;intro d;rw [←eq]
    fin_cases d <;> simp [Row.corners,inner_name,outer_name,shell,net.support,u]

theorem actual_face (ts : Finset (Finset (Fin 13)))
    (core : ts.image (Finset.image inside)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D))
    (shell : ∀j : Fin k,inside (shellLabel j)=P.vertex (receiver hk p j))
    (w : Code k) (net : Mesh M P hk hb p w) (r : Row k) (good : r.good w ts=true) :
    ∃f : M.diagram.Face,∀j : Fin 3,siteName M P hk hb p inside (r.corners w j)∈f.val := by
  apply actual_face_by M P hk hb p inside ts _ shell w net r good
  intro t ht
  have mem:=core ▸ Finset.mem_image_of_mem (Finset.image inside) ht
  exact ⟨⟨_,(Finset.mem_filter.mp mem).1⟩,rfl⟩

def mirror (b : Bool) (x : Point) : Point := if b then (x.1,-x.2) else x
theorem mirror_dist (b : Bool) (x y : Point) : sqDist (mirror b x) (mirror b y)=sqDist x y:=by
  cases b
  · rfl
  · dsimp [mirror,sqDist];ring
theorem mirror_unit (b : Bool) (x : Point) : sqNorm (mirror b x)=sqNorm x:=by
  cases b
  · rfl
  · dsimp [mirror,sqNorm];ring

def pinPoint (j : Fin 17) := mirror p.back (M.diagram.boundary.switch (pinIndex M P hk hb p j))

theorem pin_area : (DiskCovering.N30.Lower.B17.FourDeep.anchorFloor:ℝ)≤(1/2)*∑i : Fin 17,
    cross (pinPoint M P hk hb p i) (pinPoint M P hk hb p (i+1)) := by
  let a:=entry M P hk hb p 0
  let V:=fun i : Fin 17=>M.diagram.boundary.switch (i.cast hb.symm)
  let F:=fun i : Fin 17=>cross (V i) (V (i+1))
  have next (i : Fin 17) : M.diagram.boundary.next (i.cast hb.symm)=(i+1).cast hb.symm:=by
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate M.diagram.boundary];apply Fin.ext
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hb,Fin.val_add,Fin.val_one,Fin.val_cast]
  have orig : (∑i : Fin 17,F i)=∑i,cross (M.diagram.boundary.switch i) (M.diagram.boundary.switch (M.diagram.boundary.next i)):=by
    simpa only [F,V,finCongr_apply,next] using (finCongr hb.symm).sum_comp
      (fun i=>cross (M.diagram.boundary.switch i) (M.diagram.boundary.switch (M.diagram.boundary.next i)))
  have trueArea:=DiskCovering.N30.Lower.B17.FourDeep.anchor_area D (M.diagram.rho_lt.trans radius_lt_upperRadius)
  rw [←orig] at trueArea
  suffices h : (∑i : Fin 17,cross (pinPoint M P hk hb p i) (pinPoint M P hk hb p (i+1)))=∑i,F i by rwa [h]
  cases b:p.back
  · simpa [pinPoint,mirror,pinIndex,DiskCovering.N30.Lower.B17.Rings.RingMesh.shift,b,F,V,a,add_assoc] using Equiv.sum_comp (Equiv.addLeft a) F
  · let E : Fin 17 ≃ Fin 17 := ⟨fun i=>a-(i+1+1),fun i=>a-(i+1+1),
      fun _=>by simp only [sub_eq_add_neg,neg_add,neg_neg];abel,
      fun _=>by simp only [sub_eq_add_neg,neg_add,neg_neg];abel⟩
    calc _=∑i,F (E i):=by
             apply Finset.sum_congr rfl;intro i _
             have e : E i+1=a-(i+1):=by change a-(i+1+1)+1=_;abel
             simp only [pinPoint,pinIndex,DiskCovering.N30.Lower.B17.Rings.RingMesh.shift,b,ite_true,mirror]
             rw [show F (E i)=cross (V (a-(i+1+1))) (V (a-(i+1))) by
               change cross (V (a-(i+1+1))) (V (E i+1))=_
               rw [e]]
             dsimp only [V,a,cross];ring
         _=_:=E.sum_comp F

def points (fs : Fin 41→M.diagram.Face) (v : Fin 88) : Point :=
  if h:v.val<41 then mirror p.back (M.diagram.witness (fs ⟨40-v.val,by omega⟩))
  else if h':v.val<71 then mirror p.back (M.diagram.center (siteName M P hk hb p inside ⟨70-v.val,by omega⟩))
  else pinPoint M P hk hb p ⟨v.val-71,by omega⟩

theorem points_pin (fs : Fin 41→M.diagram.Face) (j : Fin 17) :
    points M P hk hb p inside fs (pinNode j)=pinPoint M P hk hb p j:=by
  have h1 : ¬(pinNode j).val<41:=by dsimp [pinNode];omega
  have h2 : ¬(pinNode j).val<71:=by dsimp [pinNode];omega
  rw [points,dite_eq_right h1,dite_eq_right h2]
  simp [pinNode]
theorem points_center (fs : Fin 41→M.diagram.Face) (j : Fin 30) :
    points M P hk hb p inside fs (centerNode j)=mirror p.back (M.diagram.center (siteName M P hk hb p inside j)):=by
  have h:¬(centerNode j).val<41:=by dsimp [centerNode];omega
  have h':(centerNode j).val<71:=by dsimp [centerNode];omega
  rw [points,dite_eq_right h,dite_eq_left h']
  exact congrArg (mirror p.back) (congrArg M.diagram.center (congrArg (siteName M P hk hb p inside)
    (Fin.ext (by dsimp [centerNode];omega))))
theorem points_face (fs : Fin 41→M.diagram.Face) (j : Fin 41) :
    points M P hk hb p inside fs (faceNode j)=mirror p.back (M.diagram.witness (fs j)):=by
  have h:(faceNode j).val<41:=by dsimp [faceNode];omega
  rw [points,dite_eq_left h]
  exact congrArg (mirror p.back) (congrArg M.diagram.witness (congrArg fs
    (Fin.ext (by dsimp [faceNode];omega))))

end
end DiskCovering.N30.Lower.B17.Rings.RingRows
