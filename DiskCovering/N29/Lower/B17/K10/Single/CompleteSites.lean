module

public import DiskCovering.N29.Lower.B17.K10.Single.CompleteTurns
public import DiskCovering.N29.Lower.B17.K10.Single.CompleteArcData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (Rotation cross dot length length_sq sqNorm sqNorm_nonneg)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle B17Unit22.SecondFrontier Geometry.Basic.OrthogonalPhase DiskCovering.N29.Lower.Exact.CirclePhaseSupport
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

def points (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (v:Node):Point:=
  if v.val<44 then W.V v else
  if h:∃ i:Fin Z.row.walk.length,(Z.row.walk.get i).a=((v.val-44:Nat):Slot10) then event W Z h.choose else (0,0)

theorem located (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (i:Fin Z.row.walk.length):
    points W Z (crossNode (Z.row.walk.get i).a)=event W Z i:=by
  let j:=(Z.row.walk.get i).a
  have id:=node_index.2.2.2.1 j
  change points W Z (crossNode j)=_
  simp only [points,ite_eq_right (not_lt.mpr id.1),id.2]
  have occurs:∃ k:Fin Z.row.walk.length,(Z.row.walk.get k).a=j:=⟨i,rfl⟩
  rw [dite_eq_left occurs]
  congr 1
  apply Fin.ext
  have h1:occurs.choose.val<(Z.row.walk.map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Step.a).length:=by simp
  have h2:i.val<(Z.row.walk.map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Step.a).length:=by simp
  exact (Z.simple.getElem_inj_iff (hi:=h1) (hj:=h2)).mp (by simpa [j,List.get_eq_getElem] using occurs.choose_spec)

theorem primary (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (v:Node) (h:v.val<44):points W Z v=W.V v:=by simp [points,h]
theorem agrees (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (j:Slot10) (f:Core) (h:deepSide C j f):
    points W Z (crossNode j)=W.V (crossNode j):=by
  obtain ⟨i,marks,p⟩:=anchor W Z j f h
  have known:=located W Z i
  rw [marks.1] at known
  exact known.trans p.symm

def complete (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C):Drawn C:=by
  let X:=points W Z
  have shell (i:Slot10):X (shellNode i)=W.V (shellNode i):=primary W Z _ (by
    change (coreNode (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex i)).val<44;have h:=(node_index.2.1 (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex i)).2.1;omega)
  have face (i:Face):X (faceNode i)=W.V (faceNode i):=primary W Z _ (node_index.2.2.1 i).2.1
  have raw (v:Node) (h:v.val<22):X v=W.V v:=primary W Z _ (by omega)
  have vertex (f:Face) (i:Node) (hi:i∈verts (named C.key f)):X i=W.V i:=raw i (node_index.2.2.2.2.2.2 C.key f i hi)
  refine { W with
    V := X
    witnesses := fun i => (face i).trans (W.witnesses i)
    raw := fun i hi => (raw i hi).trans (W.raw i hi)
    legs := ?_
    area := ?_
    crosses := ?_ }
  · intro f i hi;rw [face,vertex f i hi]
    exact ⟨(W.legs f i hi).1,fun j hj=>by rw [raw j hj];exact (W.legs f i hi).2 j hj⟩
  · intro f;let t:=named C.key f
    have a:=vertex f t.1 (by simp [verts,t])
    have b:=vertex f t.2.1 (by simp [verts,t])
    have c:=vertex f t.2.2 (by simp [verts,t])
    change value X t=_
    simp only [value,a,b,c];exact W.area f
  · intro j f h
    have z:X (crossNode j)=W.V (crossNode j):=agrees W Z j f h
    dsimp only
    rw [z,shell,shell,face,face]
    obtain ⟨r,s,e,u,cheaper,line⟩:=W.crosses j f h
    exact ⟨r,s,e,u,fun v hv=>by rw [raw v hv];exact cheaper v hv,line⟩

theorem full_arc (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (M:CappedMinimum 29 n r d) (coarse:10/49≤r)
    (cap:r≤(Root.cap:ℝ)) (i j:Fin Z.row.walk.length) (h:Fin 10) (m:Fin 3) (count:Z.row.walk.length=m.val+8)
    (positive:0<h.val) (proper:h.val<m.val+8) (endAt:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.trace Z.row i h.val=j)
    (simple:∀ a b:Fin h.val,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.trace Z.row i a.val=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.trace Z.row i b.val → a=b) :
    (let P:=arc (m.val+8) h.val;let x:=event W Z i;let y:=event W Z j;
    -(P.cosine:ℝ)*dot x y-(P.sine:ℝ)*cross x y≤((q-2:ℚ):ℝ)^2*(P.intercept:ℝ)):=by
  obtain ⟨u,l,v,rot⟩:=SecondCircle.Atlas.ordered_walk Z M cap i j h.val endAt simple
  let p:=arc (m.val+8) h.val;let x:=event W Z i;let y:=event W Z j
  obtain ⟨chk,lo,hi⟩:=arc_valid m h positive proper
  rw [count] at l
  have L:(p.lo:ℝ)≤u:=by rw [show p.lo=_ from lo];push_cast;exact l
  have H:u≤(p.hi:ℝ):=by rw [show p.hi=_ from hi];push_cast;exact v
  have hand:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.handedness Z M cap coarse W.direction (chain_area W)
  rw [hand] at rot
  have xy:rotatePoint u x=y:=by
    dsimp only [x,y,event];rw [←rot]
    cases W.direction <;> apply Prod.ext
    all_goals simp [orientation,reflected,reflect,rotatePoint,Geometry.Basic.PrincipalAngleLift.turnRotation,Geometry.Basic.Rotation.apply,Real.cos_neg,Real.sin_neg]
    ring_nf
  have rr:sqNorm x=((q-2:ℚ):ℝ)^2:=by rw [←length_sq];dsimp [x,event];rw [reflected_length,Z.onCircle];norm_num [B17Unit22.SecondFrontier.boundary,q]
  have gs:dot x y=Real.cos (2*Real.pi*u)*sqNorm x ∧ cross x y=Real.sin (2*Real.pi*u)*sqNorm x:=by
    rw [←xy];dsimp [rotatePoint,dot,cross,sqNorm];constructor <;> ring
  have pay:=mul_le_mul_of_nonneg_right (DiskCovering.N29.Lower.Exact.CirclePhaseSupport.support p chk L H) (sqNorm_nonneg x)
  change -(p.cosine:ℝ)*dot x y-(p.sine:ℝ)*cross x y≤_
  rw [gs.1,gs.2,←rr];linarith only [pay]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
