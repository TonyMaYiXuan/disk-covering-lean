module

public import DiskCovering.N29.Lower.B15.K11.WalletAlgebra
public import DiskCovering.N29.Lower.B15.Four.Chains
meta import DiskCovering.N29.Lower.B15.K11.WalletAlgebra
meta import DiskCovering.N29.Lower.B15.Four.Chains

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Wallet
open Geometry.Basic (length)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Geometry.Rod.TwoLayerBoundaryCount Geometry.Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section
abbrev polygon {k : Nat} [NeZero k] := @Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon k _
def innerArea {idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id} {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt idx) r) := polygon (U.center∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside)
def outerArea {idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id} {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt idx) r) := polygon (U.center∘DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside)
def leg {idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id} {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt idx) r) (i : Hand) :=
  sqDist (U.anchor i) (U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside (sector idx i)))
def widthSq {idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id} {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt idx) r) (i : Hand) :=
  sqDist (U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside i)) (U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside (i+1)))
structure Crown {idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id} {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt idx) r) : Prop where
  inner : innerArea U≤(15*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ))*r^2
  outer : outerArea U≤(full:ℝ)*r^2
  difference : outerArea U-innerArea U≤(strip:ℝ)*r^2
  turn : 2*Real.pi≤∑ i,angle (U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside i)) (U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside (i+1)))
  affine : ∀i,DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (U.anchor i) (U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside (sector idx i))) (U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside i))
    (U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside (i+1)))+(49/10)*sqDist (U.anchor i) (U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside i)) ≤ (59/10)*r^2

set_option maxHeartbeats 0 in
theorem ann_faces : ∀(idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) (i : Hand),
    ({DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside (sector idx i),DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside i,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside (i+1)}:Finset DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Site)∈DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.centers (gAt idx) := by native_decide

theorem crossed_prices {idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id} {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt idx) r) (C : Crown U)
    (rp : 0<r) (wall : r≤(Root.cap:ℝ)) :
    (∑i,leg U i)≤(15*(107/25))*r^2 ∧
    ∀i,leg U i+(9/4)*widthSq U i ≤ (54/5)*r^2 ∧ leg U i+(23/13)*widthSq U i ≤ (1219/130)*r^2 := by
  let ang:=fun i=>angle (U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside i)) (U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside (i+1)))
  have one (i : Hand) : (1/r)^2*leg U i+41*ang i<21453/1000 ∧
      ∀ h : ℝ,0<h → leg U i+(1+1/(2*h))*widthSq U i≤(5+2*h+2/h)*r^2 := by
    obtain ⟨w,yes⟩:=U.face _ (ann_faces idx i)
    have a:=yes (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside i) (by simp)
    have b:=yes (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside (i+1)) (by simp)
    have c:=yes (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside (sector idx i)) (by simp)
    exact ⟨Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.original_step rp wall (U.order.unit_length i) (U.seam i).1 (U.seam i).2 a b c,
      Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed.tariff rp.le (U.seam i).1 (U.seam i).2 a b c⟩
  constructor
  · have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(one i).1.le)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sum
    have h : (1/r)^2*(∑i,leg U i)≤15*(107/25) := by dsimp [ang] at sum;linarith only [sum,C.turn,Real.pi_gt_d4]
    have cost:=mul_le_mul_of_nonneg_right h (sq_nonneg r)
    have inv : (1/r)^2*r^2=1:=by field_simp [rp.ne']
    rw [mul_right_comm,inv,one_mul] at cost;exact cost
  · intro i
    exact ⟨by convert (one i).2 (2/5) (by norm_num) using 1 <;> ring,by convert (one i).2 (13/20) (by norm_num) using 1 <;> ring⟩

def localCenter {idx : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id} {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt idx) r) (q : Fin 3→Point) (v : Fin 14) :=
  if h:v.val<11 then U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside ⟨v.val,h⟩) else q ⟨v.val-11,by omega⟩
def areaAt (x : Fin 14→Point) (t : Triangle) := Geometry.Rod.orient (x t.1) (x t.2.1) (x t.2.2)/2
structure Marked (p : Plan) {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt p.ring) r) where
  deep : Fin 3→Point
  patch : ∀ t∈p.faces,∃ q : Point,∀ v∈[t.1,t.2.1,t.2.2],sqDist (localCenter U deep v) q≤r^2
  budget : mark p → innerArea U-(p.faces.map (areaAt (localCenter U deep))).sum ≤ (15-(p.faces.length:ℝ))*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2

structure Placed (p : Plan) {r : ℝ} (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt p.ring) r) (M : Marked p U) where
  z : Node→Point
  anchors : ∀ i,z (anchor i)=U.anchor i
  shells : ∀ j,z (shellN j)=U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside j)
  owners : ∀ i,z (ownerN i)=U.center (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside i)
  center : ∀v,v.val<11+p.deep → z (named v)=localCenter U M.deep v
  annulus : ∀e : Rings.Net.E,let uv:=DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.edge (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.table p.ring) e
    sqDist (z (oldN uv.1)) (z (oldN uv.2))≤r^2
  patch : ∀t k,(t,k)∈p.faces.zipIdx → ∀v∈[t.1,t.2.1,t.2.2],sqDist (z (named v)) (z (extraW p k))≤r^2

theorem place {p : Plan} {c : Row} (h : compatible p c) {r : ℝ}
    (U : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Placement (gAt p.ring) r) (M : Marked p U) : Nonempty (Placed p U M) := by
  obtain ⟨_,_,_,_,_,_,sites,physical,size,_⟩:=h
  obtain ⟨z0,anchors,centers,rods⟩:=DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.physical U (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.table p.ring) physical
  have receive (k : Nat) : ∃q : Point,∀t,p.faces[k]?=some t → ∀v∈[t.1,t.2.1,t.2.2],sqDist (localCenter U M.deep v) q≤r^2 := by
    cases get:p.faces[k]? with
    | none=>exact ⟨(0,0),by simp⟩
    | some t=>
      obtain ⟨q,yes⟩:=M.patch t (List.mem_of_getElem? get)
      exact ⟨q,by intro u x;cases x;exact yes⟩
  choose witness pay using receive
  let z (i : Node):=if h:i.val<67 then z0 ⟨i.val,h⟩ else if i.val<67+p.deep then M.deep ⟨(i.val-67)%3,by omega⟩
    else witness (i.val-(67+p.deep))
  have old (i : Rings.Net.Node) : z (oldN i)=z0 i := by simp [z,oldN,i.isLt]
  have core (v : Fin 14) (limit:v.val<11+p.deep) : z (named v)=localCenter U M.deep v := by
    by_cases shell:v.val<11
    · simp only [named,dite_eq_left shell,localCenter,shellN,old,centers]
    · have hi : 67+(v.val-11)<67+p.deep:=by omega
      simp [named,localCenter,shell,z,show ¬67+(v.val-11)<67 by omega,hi,Nat.mod_eq_of_lt (show v.val-11<3 by omega)]
  refine ⟨⟨z,fun i=>(old (Rings.Net.anchor i)).trans (anchors i),
    fun j=>(old _).trans (centers (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.inside j)),fun i=>(old _).trans (centers (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.outside i)),
    core,fun e=>by simpa only [old] using rods e,?_⟩⟩
  intro t k hk v hv
  have idx:=List.mk_mem_zipIdx_iff_getElem?.mp hk
  have lt : k<p.faces.length:=by by_contra! bad;rw [List.getElem?_eq_none bad] at idx;contradiction
  have bound : 67+p.deep+k<85 := by omega
  have pos : z (extraW p k)=witness k := by simp [z,extraW,Nat.mod_eq_of_lt bound,show ¬67+p.deep+k<67 by omega]
  rw [pos,core _ (sites _ (List.mem_of_getElem? idx) _ hv)]
  exact pay _ _ idx _ hv
end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Wallet
