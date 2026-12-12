module

public import DiskCovering.N28.Lower.B17.OneEar.PathCertificate
public import DiskCovering.N28.Lower.B18.FourFanSupport
public import DiskCovering.N28.Lower.B18.OwnerCaps.Tables
public import DiskCovering.N28.Lower.B17.OneEar.Geometry
meta import DiskCovering.N28.Lower.B17.OneEar.PathCertificate
meta import DiskCovering.N28.Lower.B18.FourFanSupport
meta import DiskCovering.N28.Lower.B18.OwnerCaps.Tables
meta import DiskCovering.N28.Lower.B17.OneEar.Geometry

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OwnerCaps.Price
open B17.OneEar (Cell Angle r R S width tangent t next sn lowerBox upperBox legFee)
open K8.EightShell.Price (edgeBox)
open FourFan.Grid (read num upperA)
abbrev Leaf:=Fin DiskCovering.N28.Lower.B18.OwnerCaps.Tables.size
def slope:ℚ:=389/50
def sharedSlope:ℚ:=41/5
def gift (i : Cell):ℚ:=3/2*max 0 (3/20-S i)
def edge (p : ℚ) (i j : Cell):=edgeBox p (r i) (r j) (R i) (R j) (width i j) (tangent i j)
def pathData:=read DiskCovering.N28.Lower.B18.OwnerCaps.Tables.paths
def boxData:=read DiskCovering.N28.Lower.B18.OwnerCaps.Tables.leaves
def directory:=read DiskCovering.N28.Lower.B18.OwnerCaps.Tables.ids
attribute [irreducible] pathData boxData directory
def V (n : Nat) (i : Cell):=num pathData (1024*n+i.val)
def val (b : Leaf) (j : Nat):=num boxData (10*b.val+j)
def nat (b : Leaf) (j : Nat):=(boxData[10*b.val+j]?.getD (-1)).toNat
def chooseLeaf (i j : Cell) : Leaf :=
  letI : NeZero DiskCovering.N28.Lower.B18.OwnerCaps.Tables.size := ⟨by simp [DiskCovering.N28.Lower.B18.OwnerCaps.Tables.size]⟩
  Fin.ofNat DiskCovering.N28.Lower.B18.OwnerCaps.Tables.size (directory[DiskCovering.N28.Lower.B18.OwnerCaps.Tables.subdivisions*(i.val/DiskCovering.N28.Lower.B18.OwnerCaps.Tables.unit)+(j.val/DiskCovering.N28.Lower.B18.OwnerCaps.Tables.unit)]?.getD (-1)).toNat
def joins (a b : Fin 32) : Cell:=⟨32*a.val+b.val,by omega⟩
theorem base : ∀ i,V 0 i=0 ∧ 0≤gift i :=by native_decide
private theorem edge_symmetric (p : ℚ) (i j : Cell) : edge p i j = edge p j i := by
  have w : B17.OneEar.width i j = B17.OneEar.width j i := add_comm _ _
  have d : B17.OneEar.distance i j = B17.OneEar.distance j i := max_comm _ _
  have g : B17.OneEar.gap i j = B17.OneEar.gap j i := by
    unfold B17.OneEar.gap
    rw [w,d]
    ring
  have tag : B17.OneEar.tangent i j = B17.OneEar.tangent j i := by
    apply Fin.ext
    change min 149 ((50 * B17.OneEar.gap i j + 1/2).floor.toNat - 1) =
      min 149 ((50 * B17.OneEar.gap j i + 1/2).floor.toNat - 1)
    rw [g]
  unfold edge edgeBox
  rw [w,tag,max_comm (R i-r j),mul_comm (r i) (r j)]
  ring_nf

private def leafBounds (i j : Cell) : Prop :=
    let k:=chooseLeaf i j
    nat k 0 ≤ i.val ∧ i.val<nat k 0+nat k 2 ∧ nat k 1≤j.val ∧ j.val<nat k 1+nat k 2 ∧
    0≤val k 3 ∧ val k 3≤r i ∧ R i≤val k 4 ∧ 0≤val k 5 ∧ val k 5≤r j ∧ R j≤val k 6 ∧
    S i+S j+456/1000≤val k 7 ∧ val k 8≤gift i+gift j ∧ val k 9≤V 7 j

private instance (i j : Cell) : Decidable (leafBounds i j) := by unfold leafBounds; infer_instance

private theorem bins : ∀ i j : Cell, leafBounds i j := by native_decide

private def giftPair (i j : Cell) : Bool :=
  if i ≤ j then decide (gift i+gift j-201/1000≤edge slope i j) else true

private theorem allGifts : ∀ i j : Cell, giftPair i j = true := by native_decide

private theorem gift_bound (i j : Cell) : gift i+gift j-201/1000≤edge slope i j := by
  rcases le_total i j with hij | hji
  · simpa only [giftPair, ite_eq_left hij, decide_eq_true_eq] using allGifts i j
  · have h : gift j+gift i-201/1000≤edge slope j i := by
      simpa only [giftPair, ite_eq_left hji, decide_eq_true_eq] using allGifts j i
    rw [edge_symmetric slope i j, add_comm (gift i) (gift j)]
    exact h

private theorem transitionsPassed : B17.OneEar.PathCertificate.checkSymmetric 7 (edge sharedSlope) pathData = true :=
  by native_decide

private theorem path_step (n : Fin 7) (i j : Cell) :
    V (n.val+1) i ≤ edge sharedSlope i j+V n.val j := by
  simpa only [B17.OneEar.PathCertificate.numerator, V, num, Nat.mul_comm] using
    B17.OneEar.PathCertificate.sound_symmetric (edge_symmetric _) transitionsPassed n i j

theorem lookup (i j : Cell) :
    let k:=chooseLeaf i j
    0≤val k 3 ∧ val k 3≤r i ∧ R i≤val k 4 ∧ 0≤val k 5 ∧ val k 5≤r j ∧ R j≤val k 6 ∧
    S i+S j+456/1000≤val k 7 ∧ val k 8≤gift i+gift j ∧ val k 9≤V 7 j ∧
    gift i+gift j-201/1000≤edge slope i j:=by
  obtain ⟨_, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := bins i j
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,gift_bound i j⟩

theorem path {n : Nat} (hn : n≤7) (s : Nat→Cell) :
    V n (s 0)≤∑ j∈Finset.range n,edge sharedSlope (s j) (s (j+1)) :=by
  induction n generalizing s with
  | zero=>simp [(base _).1]
  | succ n ih=>
    have q:=path_step (⟨n,by omega⟩ : Fin 7) (s 0) (s 1)
    have r:=ih (by omega) (fun k=>s (k+1))
    rw [Finset.sum_range_succ']
    exact q.trans (by linarith only [r])

def lb (k : Leaf) (a : Angle):=lowerBox (val k 3) (val k 4) (val k 5) (val k 6) a
def ub (k : Leaf) (a : Angle):=upperBox (val k 3) (val k 4) (val k 5) (val k 6) a
def charge (k : Leaf) (a : Angle):=val k 3*val k 5*sn a/2+legFee (lb k a) (ub k a)
def good (k : Leaf) (a : Angle):Prop:=
    val k 7<t a ∨ 4<lb k a ∨
      (-119/100≤charge k a-slope*next a ∧ -93/100≤charge k a+val k 8-slope*next a ∧
       17*upperA<charge k a+val k 9+sharedSlope*(3141592/10^6-next a))
instance (k : Leaf) (a : Angle):Decidable (good k a):=by unfold good;infer_instance
private def checkGood (k : Leaf) (a : Angle) : Bool :=
  if val k 7<t a then true else if 4<lb k a then true else
    let fee := charge k a
    decide (-119/100≤fee-slope*next a ∧ -93/100≤fee+val k 8-slope*next a ∧
       17*upperA<fee+val k 9+sharedSlope*(3141592/10^6-next a))

private theorem check_good_iff (k : Leaf) (a : Angle) :
    checkGood k a = true ↔ good k a := by
  by_cases h : val k 7<t a
  · simp [checkGood, good, h]
  · by_cases l : 4<lb k a <;> simp [checkGood, good, h, l]

private theorem allAccepted : ∀ (k : Leaf) (a : Angle), checkGood k a = true := by native_decide

theorem accepted (k : Leaf) (a : Angle) : good k a :=
  (check_good_iff k a).mp (allAccepted k a)

noncomputable section
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.OwnerEdgeTax Minimality.FiveStar
open DiskCovering.N28.Lower.B18.FourFan (rad)
theorem scalar (i j : Cell) (leg : B17.FourCut.Leg) {u v x : ℝ}
    (ri : (r i:ℝ)≤u ∧ u≤(R i:ℝ)) (rj : (r j:ℝ)≤v ∧ v≤(R j:ℝ))
    (x0 : 0≤x) (x1 : x≤5/4) (xc : x≤(S i:ℝ)+S j+456/1000)
    (ch : leg.squared=(u-v)^2+4*(u*v)*(Real.sin (x/2))^2) :
    let cost := u*v*Real.sin x/2 + (A-leg.area)
    (-(119/100 : ℝ)) ≤ cost - (slope : ℝ)*x ∧
    -(93/100 : ℝ) ≤ cost + (gift i : ℝ) + gift j - (slope : ℝ)*x ∧
    17*A < cost + (V 7 j : ℝ) + (sharedSlope : ℝ)*(Real.pi-x) := by
  let k:=chooseLeaf i j
  obtain ⟨l0,il,ih,r0,jl,jh,ang,g,path,_⟩:=lookup i j
  obtain ⟨a,lo,hi,cl,_,fee,cr⟩:=B17.OneEar.box_envelope leg (val k 3) (val k 4) (val k 5) (val k 6)
    (by exact_mod_cast l0) (by exact_mod_cast r0) ((by exact_mod_cast il : (val k 3:ℝ)≤r i).trans ri.1)
    (ri.2.trans (by exact_mod_cast ih)) ((by exact_mod_cast jl : (val k 5:ℝ)≤r j).trans rj.1)
    (rj.2.trans (by exact_mod_cast jh)) x0 x1 ch
  rcases accepted k a with no|no|⟨co,plus,seven⟩
  · have H:(val k 7:ℝ)<t a:=by exact_mod_cast no
    have ok := (Rat.cast_le (K := ℝ)).2 ang
    push_cast at ok
    linarith only [H,xc,ok,lo]
  · have H:(4:ℝ)<lb k a:=by exact_mod_cast no
    exact (not_lt_of_ge (cl.trans leg.cap) H).elim
  have pay:(charge k a:ℝ)≤u*v*Real.sin x/2+(A-leg.area):=by
    unfold charge lb ub;push_cast;linarith only [fee,cr]
  have P := (Rat.cast_le (K := ℝ)).2 co
  have R := (Rat.cast_le (K := ℝ)).2 plus
  have Q := (Rat.cast_lt (K := ℝ)).2 seven
  push_cast at P Q R
  have A7:(val k 9:ℝ)≤V 7 j:=by exact_mod_cast path
  have gg:(val k 8:ℝ)≤(gift i:ℝ)+gift j:=by exact_mod_cast g
  dsimp only
  norm_num [slope,sharedSlope] at P Q R ⊢
  exact ⟨by linarith only [pay,P,hi],by linarith only [pay,R,gg,hi],
    by linarith only [B16.OwnerCaps.Radial.A_hi,Real.pi_gt_d6,hi,Q,A7,pay]⟩

end
end DiskCovering.N28.Lower.B18.OwnerCaps.Price
