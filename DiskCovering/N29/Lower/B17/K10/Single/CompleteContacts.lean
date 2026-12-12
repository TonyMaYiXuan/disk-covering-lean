module

public import DiskCovering.N29.Lower.B17.K10.Single.CompleteForm
meta import DiskCovering.N29.Lower.B17.K10.Single.CompleteForm

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm vsub)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle B17Unit22.SecondFrontier Geometry.Basic.OrthogonalPhase DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped BigOperators Classical Fin.NatCast

def third (e:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Step):Node:=
  ((List.finRange 54).find? (fun v=>decide (v∈verts (named 421 e.outer) ∧ v≠shellNode e.a ∧ v≠shellNode e.b))).getD 0
def allowable (e:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Step):=decide (shellNode e.a∈verts (named 421 (faceCore e.inner)) ∧
    shellNode e.b∈verts (named 421 (faceCore e.inner)) ∧
    named 421 e.outer∈rotate3 (shellNode e.b) (shellNode e.a) (third e) ∧
    shellNode e.a∈verts (named 421 e.outer) ∧ shellNode e.b∈verts (named 421 e.outer) ∧
    third e∈verts (named 421 e.outer))
theorem allowed : ∀ a:Fin 4,(cycle a).all allowable=true:=by native_decide

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

def sync (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C):Prop:=∀ i,W.V (crossNode (Z.row.walk.get i).a)=event W Z i

theorem synchronized (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C):sync (complete W Z) Z:=located W Z

theorem extracted (s:Chart) (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (sync:sync W Z)
    (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (matchWalk:cyc s=Z.row.walk) (j:Nat) (n:j<(cyc s).length):
    let e:=position s j
    Incidence (W.V (shellNode e.a)) (W.V (shellNode e.b)) (W.V (faceNode (faceCore e.inner))) (W.V (faceNode e.outer))
      (W.V (crossNode e.a)) W.V:=by
  let i:Fin Z.row.walk.length:=⟨j,matchWalk ▸ n⟩
  have eq:position s j=Z.row.walk.get i:=by
    dsimp only [position];rw [matchWalk];simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,List.get_eq_getElem,i]
  dsimp only;rw [eq,sync];exact geometry W Z M cap i

theorem at_member (s:Chart) (j:Nat) (h:j<(cyc s).length) : position s j∈cycle s.shape:=by
  dsimp only [position];simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem ..

theorem positive_triangle (W:Drawn C) (f:Face) (x y z:Node) (same:named C.key f∈rotate3 x y z):
    0<orient (W.V x) (W.V y) (W.V z):=by
  have pos:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Seam.positive W f
  simp only [rotate3,List.mem_cons,List.not_mem_nil,or_false] at same
  rcases same with a|a|a <;> rw [a] at pos <;> dsimp [value,orient,cross,vsub] at * <;> linarith

structure ContactFees (x y u v z:Point) (V:Node→Point) : Prop extends Incidence x y u v z V where
  side1:0≤cross (vsub y x) (vsub u z)
  side2:0≤cross (vsub y x) (vsub z v)
  col1:orient u x z+orient u y z=0
  col2:orient v x z+orient v y z=0

theorem fees_at (s:Chart) (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (sy:sync W Z)
    (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (key:C.key=421) (matchWalk:cyc s=Z.row.walk)
    (j:Nat) (good:j<(cyc s).length) :
    let e:=position s j
    ContactFees (W.V (shellNode e.a)) (W.V (shellNode e.b)) (W.V (faceNode (faceCore e.inner))) (W.V (faceNode e.outer))
      (W.V (crossNode e.a)) W.V:=by
  let e:=position s j;let a:=shellNode e.a;let b:=shellNode e.b;let z:=crossNode e.a
  let u:=faceCore e.inner;let v:=e.outer;let t:=third e
  have charge:=extracted s W Z sy M cap matchWalk j good
  have legal:=of_decide_eq_true (List.all_eq_true.mp (allowed s.shape) e (at_member s j good))
  rw [←key] at legal
  obtain ⟨ua,ub,order,va,vb,vt⟩:=legal
  have angle:=positive_triangle W v b a t order
  have ne:W.V a≠W.V b:=by intro eq;rw [eq] at angle;simp [orient,cross,vsub] at angle
  have ul:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Seam.in_pair W u a b ua ub
  have vl:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Seam.in_pair W v a b va vb
  have side:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Seam.between angle ul vl (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Seam.in_pair W v a t va vt)
    ((W.legs u a ua).2 t (node_index.2.2.2.2.2.2 C.key v t vt)) charge.segment
  exact ⟨charge,side.1,side.2,bisector_area ne ul charge.equal,bisector_area ne vl charge.equal⟩

theorem dot_pair (V:Node→Point) (a b c e:Node):
    eval V (products (difference b a) (difference e c) re)=dot (vsub (V b) (V a)) (vsub (V e) (V c)):=by
  simp [products,difference,eval_add,eval_times,re_value,dot,vsub]
  ring

def Charged (W:Drawn C) (s:Chart) (a:Charge):Prop:=
  if a.equality then eval W.V (a.parameters s)=(a.fee s:ℝ) else eval W.V (a.parameters s)≤(a.fee s:ℝ)
theorem charge_rewrite (W:Drawn C) (s:Chart) (a:Charge): (a.rule s).holds 421 W.V ↔ Charged W s a:=by rfl

theorem local_charged (s:Chart) (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (sy:sync W Z)
    (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (key:C.key=421) (matchWalk:cyc s=Z.row.walk)
    (t:Charge) (lower:2≤t.kind) (upper:t.kind≤13) (live:chargeScope s t=true) : Charged W s t:=by
  obtain ⟨_,_,index,site,_⟩:=of_decide_eq_true live
  have use:=fees_at s W Z sy M cap key matchWalk t.j (index ⟨lower,upper⟩)
  let e:=position s t.j
  let a:=W.V (shellNode e.a);let b:=W.V (shellNode e.b);let z:=W.V (crossNode e.a)
  let u:=W.V (faceNode (faceCore e.inner));let v:=W.V (faceNode e.outer)
  change ContactFees a b u v z W.V at use
  have rr:(B17Unit22.SecondFrontier.boundary:ℝ)=((q-2:ℚ):ℝ):=by norm_num [B17Unit22.SecondFrontier.boundary,q]
  have nn:(0:ℝ)≤B17Unit22.SecondFrontier.boundary:=by norm_num [B17Unit22.SecondFrontier.boundary]
  have radius:sqNorm z=((q-2:ℚ):ℝ)^2:=by rw [←length_sq,use.circle,rr]
  have ui:sqNorm u≤((q-2:ℚ):ℝ)^2:=by rw [←length_sq,←rr];exact pow_le_pow_left₀ (length_nonneg _) use.innerCap.le 2
  have vo:((q-2:ℚ):ℝ)^2≤sqNorm v:=by rw [←length_sq,←rr];exact pow_le_pow_left₀ nn use.outerCap 2
  have types:t.kind=2 ∨ t.kind=3 ∨ t.kind=4 ∨ t.kind=5 ∨ t.kind=6 ∨ t.kind=7 ∨ t.kind=8 ∨
      t.kind=9 ∨ t.kind=10 ∨ t.kind=11 ∨ t.kind=12 ∨ t.kind=13:=by omega
  dsimp only [a,b,u,v,z,e] at use radius ui vo
  rcases types with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals simp only [Charged,Charge.equality,Charge.parameters,Charge.fee,h,Bool.beq_eq_decide_eq,
    edgeArea,det_value,eval_add,eval_times,re_value,norm_value,rod_value,cross_pair,dot_pair,
    Rat.cast_neg,Rat.cast_zero,Rat.cast_one,Rat.cast_pow,value]; norm_num only [Nat.reduceEqDiff,decide_true,decide_false,Bool.or_false,Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_false,ite_true,neg_one_mul]
  · exact radius
  · linarith only [use.equal]
  · linarith only [use.equal,use.unit]
  · exact ui
  · exact neg_le_neg vo
  · linarith only [use.tangent,radius]
  · linarith only [use.side1]
  · linarith only [use.side2]
  · linarith only [order_along use.toIncidence]
  · linarith only [use.col1]
  · linarith only [use.col2]
  · have bound:(t.h:Node).val<22:=by have n:=site h;change t.h%54<22;omega
    linarith only [use.nearest _ bound]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
