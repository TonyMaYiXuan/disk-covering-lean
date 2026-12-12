module

public import DiskCovering.N29.Lower.B16.K11.AnchorCash
public import DiskCovering.N29.Lower.B16.K11.AnchorSupport
public import DiskCovering.N29.Lower.B16.K11.AnchorTopology
public import DiskCovering.N29.Lower.B16.K11.AreaChains
public import DiskCovering.N29.Lower.B16.K11.ShiftSources
public import DiskCovering.N29.Lower.B16.K11.AnchorSchur

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle nodes)
open Leaf.Classification.SixteenLeaf.Trace.RunBook
open Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical Fin.NatCast
noncomputable section

private theorem corners_to_sites (f : Triangle 27) : nodes f=sites f := rfl
private theorem row_to_sites (f : Triangle 27) : Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row f=sites f := rfl

set_option maxHeartbeats 600000 in
theorem actual_faces : ∀ i : Id,(anchored i).isSome=true → (visit (g i)).size=27 ∧
    ∀ j : Fin 27,nodes (corners (g i) j)=Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table (g i)).get (atFace (g i) j)) := by
  intro i live
  have cert := anchor_faces.2 i live
  refine ⟨cert.1,?_⟩
  intro j
  rw [corners_to_sites,row_to_sites]
  exact (cert.2.1 j).2

theorem member (t : Triangle 27) (k : Fin 3) : vertex t k∈nodes t:=by fin_cases k <;> simp [vertex,nodes]

variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {w : S→Nat} {b : Bool} {a : S}

structure Radial (z : Node→Point) : Prop where
  outer : ∀ i,(1-(Root.cap:ℝ))^2≤sqNorm (z (own i))
  inner : ∀ j,(1-3*(Root.cap:ℝ))^2≤sqNorm (z (inn j))

theorem radial (Z : Placed W w b a) (hr : 0≤r) (cap : r≤(Root.cap:ℝ)) (tiledHere : Tiles w) : Radial Z.z:=by
  let dist:=fun i j : Node=>length (vsub (Z.z i) (Z.z j))
  have tri (i j k : Node) : dist i k≤dist i j+dist j k:=length_vsub_triangle _ _ _
  have sym (i j : Node) : dist i j=dist j i:=length_vsub_swap _ _
  have far (i : O) (y : Node) : 1≤dist (anchor i) y+length (Z.z y):=by
    have unit:=Z.order.unit_length i
    have len : length (Z.z (anchor i))=1:=by dsimp [length];rw [show sqNorm (Z.z (anchor i))=1 from unit,Real.sqrt_one]
    simpa only [dist,length_vsub_zero,len] using length_vsub_triangle (Z.z (anchor i)) (Z.z y) (0,0)
  have seam (i : O) : dist (anchor i) (own i)≤r:=tips Z hr i _ (Finset.mem_insert_self _ _)
  have u0 : (0:ℝ)≤Root.cap:=hr.trans cap
  have p:(0:ℝ)≤1-3*(Root.cap:ℝ):=by norm_num [Root.cap]
  constructor
  · intro i;rw [←length_sq]
    exact pow_le_pow_left₀ (by linarith only [p,u0]) (by linarith only [far i (own i),seam i,cap]) 2
  · intro j
    let i : O:=((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt w j.val+w j:Nat):O)
    obtain ⟨t,eq⟩:=tiledHere.1 j
    have s:DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table w).get t):=by rw [←eq];simp [nodes,shellTriangle]
    have o':DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite i∈Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table w).get t):=by rw [←eq];simp [nodes,shellTriangle,i]
    have sRod : dist (inn j) (face t)≤r:=length_le_radius_of_sqDist_le hr (Z.faceCost t _ s)
    have oRod : dist (own i) (face t)≤r:=length_le_radius_of_sqDist_le hr (Z.faceCost t _ o')
    rw [←length_sq]
    apply pow_le_pow_left₀ p _ 2
    linarith only [far i (inn j),seam i,cap,tri (anchor i) (own i) (inn j),tri (own i) (face t) (inn j),sym (face t) (inn j),sRod,oRod]
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price (sq xy det poly centralForm)
open scoped BigOperators Classical
noncomputable section
def checked (i : Id):=pd (form i)

theorem charge_val (z : Node→Point) : value z chargeTerm=charge (z∘anchor):=by
  simp only [chargeTerm,det,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.sq,value_weight,value_all,value_append,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,charge,Function.comp_apply,
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
  simp only [div_eq_mul_inv,one_mul,mul_comm (4:ℝ)⁻¹,mul_comm (2:ℝ)⁻¹]
theorem triangle_val (z : Node→Point) (u v x : Node) :
    value z (orientArea u v x)=Geometry.Rod.orient (z u) (z v) (z x)/2:=by
  simp only [orientArea,det,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  dsimp [Geometry.Rod.orient,cross,vsub];ring
theorem net_val (w : S→Nat) (z : Node→Point) : value z (innerBand w)=ownerArea z-rimArea w z:=by
  simp only [innerBand,value_append,value_weight,value_all,triangle_val,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.polygon_value,Rat.cast_neg,Rat.cast_one,
    neg_one_mul,sub_eq_add_neg,ownerArea,rimArea]
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical
noncomputable section
theorem area_cap {w : S→Nat} {z : Node→Point} {r : ℝ} (hr : 0≤r) (cap : r≤(Root.cap:ℝ)) (areas : AreaWallet w z r) (m : T) (j : Fin 6) :
    value z (areaTerm w j)≤(cost w m (.area j):ℝ):=by
  let U:ℝ:=Root.cap
  let A:ℝ:=DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  have au:0≤A:=by norm_num [A,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  have oPos:0≤(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.outerCap:ℝ):=by norm_num [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.outerCap,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  have rr : r^2≤U^2:=pow_le_pow_left₀ hr cap 2
  have low : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.floor w:ℝ)≤137/5-11*A:=by
    have h:=min_le_right (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.requested w) (137/5-11*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap)
    have real := (Rat.cast_le (K:=ℝ)).2 h
    change ((DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.floor w:ℚ):ℝ)≤_ at real
    push_cast at real
    exact real
  have lowPaid : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.floor w:ℝ)*U^2≤shellArea z:=by
    have lo:=mul_le_mul_of_nonneg_right low (sq_nonneg U)
    have mono:=mul_le_mul_of_nonneg_left rr (show 0≤11*A by positivity)
    have fromSource:=areas.interior
    change (137/5)*U^2-11*A*r^2≤shellArea z at fromSource
    linarith only [lo,mono,fromSource]
  have ow : ownerArea z≤(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.outerCap:ℝ)*U^2:=by
    have pay:=areas.whole
    have eq : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.outerCap:ℝ)=40*A-27/100:=by simp [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.outerCap,A]
    rw [←eq] at pay;exact pay.trans (mul_le_mul_of_nonneg_left rr oPos)
  have hi : shellArea z≤13*A*U^2:=areas.central.trans (mul_le_mul_of_nonneg_left rr (by positivity))
  have netHi : ownerArea z-rimArea w z≤24*A*U^2:=areas.netUpper.trans (mul_le_mul_of_nonneg_left rr (by positivity))
  have netLo : (137/5)*U^2≤ownerArea z-rimArea w z:=areas.net
  have sv : value z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.poly inn)=shellArea z:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.polygon_value _ _
  have ov : value z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.poly own)=ownerArea z:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.polygon_value _ _
  fin_cases j <;> dsimp only [areaTerm,cost,Matrix.cons_val] <;>
    simp_all [value_append,value_weight,net_val,sub_mul,A]
  all_goals first | exact ow | exact hi | exact netHi | (dsimp only [U,A] at *;linarith only [ow,lowPaid,netLo])
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
