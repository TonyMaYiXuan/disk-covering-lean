module

public import DiskCovering.N29.Lower.B16.ShiftOuterArea
meta import DiskCovering.N29.Lower.B16.ShiftOuterArea

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open Geometry.Basic (cross dot dot_le_length_mul length length_nonneg length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.Rod (orient)
open scoped BigOperators Classical
noncomputable section
abbrev Pair := Site×Site
def edgeC (p : Pose) (a b : Source) (e : Pair) : ℤ :=
  (if e=(ptr p a,ptr p b) then 1 else 0)-(if e=(ptr p b,ptr p a) then 1 else 0)
def faceC (p : Pose) (f : Fin 27) (e : Pair) := edgeC p (atFace f 0) (atFace f 1) e+
  edgeC p (atFace f 1) (atFace f 2) e+edgeC p (atFace f 2) (atFace f 0) e

/- Antisymmetric integer incidences, on the actual sites after the
two independent identifications, including the last-to-first edge. -/
set_option maxHeartbeats 0 in
theorem balances : ∀ (p : Pose) (e : Pair),
    (∑ i,edgeC p (oSite i) (oSite (i+1)) e)-(∑ j,edgeC p (sSite j) (sSite (j+1)) e)=
      (∑ i,faceC p (smallFace i) e)+(∑ j,faceC p (shellFace j) e) := by native_decide

def value (x : Site→Point) (c : Pair→ℤ) : ℝ := ∑ e,(c e:ℝ)*(cross (x e.1) (x e.2)/2)
theorem value_add (x : Site→Point) (a b : Pair→ℤ) :
    value x (fun e => a e+b e)=value x a+value x b := by simp [value,add_mul,Finset.sum_add_distrib]
theorem value_sub (x : Site→Point) (a b : Pair→ℤ) :
    value x (fun e => a e-b e)=value x a-value x b := by simp [value,sub_mul,Finset.sum_sub_distrib]
theorem value_sum {ι : Type*} [Fintype ι] (x : Site→Point) (a : ι→Pair→ℤ) :
    value x (fun e => ∑ i,a i e)=∑ i,value x (a i) := by
  unfold value;simp only [Int.cast_sum,Finset.sum_mul];rw [Finset.sum_comm]
theorem value_edge (x : Site→Point) (p : Pose) (a b : Source) :
    value x (edgeC p a b)=cross (x (ptr p a)) (x (ptr p b)) := by
  have rev : cross (x (ptr p b)) (x (ptr p a))= -cross (x (ptr p a)) (x (ptr p b)) := by dsimp [cross];ring
  simp [value,edgeC,sub_mul,Finset.sum_sub_distrib,ite_mul,rev]; ring
theorem value_face (x : Site→Point) (p : Pose) (f : Fin 27) :
    value x (faceC p f)=Geometry.Rod.orient (x (ptr p (atFace f 0))) (x (ptr p (atFace f 1))) (x (ptr p (atFace f 2))) := by
  unfold faceC
  rw [value_add,value_add,value_edge,value_edge,value_edge]
  dsimp [Geometry.Rod.orient,cross,vsub];ring

def shellPoly (u : Shell→Point) := ∑ j,cross (u j) (u (j+1))/2
def shellMass (z : Node→Point) := shellPoly (z ∘ centerS)
def areaAt (z : Node→Point) (f : Fin 27) := Geometry.Rod.orient (z (siteN (atFace f 0)))
    (z (siteN (atFace f 1))) (z (siteN (atFace f 2)))/2

theorem stokes {p : Pose} {h o : O→Point} {s : Shell→Point} {r : ℝ} (Z : Placed p h o s r) :
    net Z.z=shellMass Z.z+∑ j,areaAt Z.z (shellFace j) := by
  let x := fun t : Site => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (coord o s t)
  have coords (i) : x (ptr p i)=Z.z (siteN i) := (Z.sites i).symm
  have e := congrArg (value x) (funext (balances p))
  rw [value_sub,value_add,value_sum,value_sum,value_sum,value_sum] at e
  simp_rw [value_edge,value_face,coords] at e
  have pair0 : ∀ i,atFace (smallFace i) 0=oSite i ∧ atFace (smallFace i) 1=oSite (i+1) := by decide
  simp_rw [(fun i => (pair0 i).1),(fun i => (pair0 i).2)] at e
  unfold net shellMass shellPoly outerArea sooMass areaAt
  simp only [Function.comp_apply,←Finset.sum_div]
  unfold centerS centerO apexN
  linarith only [e]

private theorem triangle_upper {a b c w : Point} {r : ℝ} (hr : 0≤r)
    (ha : sqDist w a≤r^2) (hb : sqDist w b≤r^2) (hc : sqDist w c≤r^2) :
    Geometry.Rod.orient a b c/2≤2*r^2 := by
  have side (u v : Point) (a : sqDist w u≤r^2) (b : sqDist w v≤r^2) : length (vsub v u)≤2*r := by
    have sa := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le hr a
    have sb := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le hr b
    linarith only [length_vsub_triangle v w u,length_vsub_swap v w,sa,sb]
  let x:=vsub b a;let y:=vsub c a
  let perp:Point:=(-x.2,x.1)
  have id : length perp=length x := by
    unfold length;congr 1;dsimp [perp,sqNorm];ring
  have bound:=dot_le_length_mul perp y
  rw [id] at bound
  have cxy : dot perp y=Geometry.Rod.orient a b c := by dsimp [perp,x,y,dot,Geometry.Rod.orient,cross];ring
  rw [cxy] at bound
  have mul := mul_le_mul (side _ _ ha hb) (side _ _ ha hc) (length_nonneg y) (by linarith only [hr])
  nlinarith only [bound,mul]

theorem shell_nonneg {p : Pose} {h o : O→Point} {s : Shell→Point} {r : ℝ} (Z : Placed p h o s r)
    (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) (floor : (137/5:ℝ)*(Root.cap:ℝ)^2≤net Z.z) : 0≤shellMass Z.z := by
  have one (j : Shell) : areaAt Z.z (shellFace j)≤2*r^2 := by
    have legs (l : Fin 3) := Z.rods (bodyLeg (shellFace j) l)
    simp_rw [addresses.2.1] at legs
    exact triangle_upper hr (legs 0) (legs 1) (legs 2)
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => one j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at total
  rw [stokes Z] at floor
  nlinarith only [floor,total,pow_le_pow_left₀ hr hu 2,sq_nonneg (Root.cap:ℝ)]
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
