module

public import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Domain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked

open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource
open DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NinePhaseChart
open DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual
open DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual.NineUnequal
open DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual
open DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus.Prices
open DiskCovering.N30.Lower.B18.Lenses.B18Actual
open DiskCovering.N30.Lower.B18.Planar.B18Actual
open DiskCovering.N30.Lower.B18.K10.B18Actual

abbrev Input := NineUnequal.Input

def physical (k : Input) := sourceFor 3 3 (cut k) (width k)
def position (k : Input) := Fin.ofNat 9 (k.mark-1)
def transformed (k : Input) (p : Pose) : Input :=
  let base:=Fin.ofNat 9 (3*p.third.val)
  let atShell:=position k
  let i:=if p.reverse then base-atShell else atShell-base
  ⟨viewed k.digits p,i.val+1,if p.reverse then width k atShell-2-k.offset else k.offset⟩

def projected (k : Input) (p : Pose) (v : Nat) :=
  if v<48 then vertex k.digits p v else
    let f:=(((physical (transformed k p))[v-48]?).getD []).map (vertex k.digits p)
    48+((physical k).map List.toFinset).idxOf f.toFinset

def fits (k : Input) (p : Pose) :=
  let src:=wireRows (physical (transformed k p))
  let dst:=wireRows (physical k)
  let names:=Array.ofFn (fun i : Fin 88=>projected k p i.val)
  src.all (fun e=>decide (e.1<88 ∧ e.2<88 ∧ (names.getD e.1 99,names.getD e.2 99)∈dst))

private theorem physical_leg (k : Input) (p : Pose) (ok : fits k p=true) (e : Nat×Nat)
    (leg : e∈wireRows (physical (transformed k p))) : (projected k p e.1,projected k p e.2)∈wireRows (physical k) := by
  obtain ⟨a,b,e'⟩:=of_decide_eq_true (List.all_eq_true.mp ok e leg)
  simpa [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,a,b] using e'

theorem original_pin (k : Input) (p : Pose) (i : Fin 18) :
    projected k p i.val=(shift (pin k.digits p) p.reverse i).val := by
  simp [projected,vertex,show i.val<48 by omega,i.isLt,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]

noncomputable section

theorem at_frame {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    (k : Input) (p : Pose) (A : Table V hb (physical k)) (ok : fits k p=true) :
    Nonempty (LensWindows.Frame V.rho (physical (transformed k p))) := by
  let s:=A.start+pin k.digits p
  obtain ⟨x,h,lo,hi⟩:=OriginalAngle.ordered_max V hb s p.reverse
  let z:=fun v=>OriginalAngle.mirror p.reverse (A.point (projected k p v))
  have points (i : Fin 18) : z i.val=boundaryPoint (x i):=by
    dsimp only [z];rw [original_pin,A.pin_point]
    have same : A.pinIndex (shift (pin k.digits p) p.reverse i)=(OriginalAngle.shift s p.reverse i).cast hb.symm:=by
      unfold Table.pinIndex OriginalAngle.shift shift s
      cases p.reverse <;> simp <;> abel
    rw [same];exact h i
  refine ⟨⟨⟨z,?_,?_,?_⟩,x,points,lo,hi⟩⟩
  · intro e m;dsimp only [z];rw [OriginalAngle.mirror_dist];exact A.wire_bound (projected k p e.1,projected k p e.2) (physical_leg k p ok e m)
  · intro i;rw [points];exact boundaryPoint_sqNorm _
  · dsimp only [z];simp_rw [original_pin]
    exact (TenFaceMap.floor A).trans_eq (congrArg (fun u : ℝ=>(1/2)*u)
      (circulation (pin k.digits p) p.reverse (fun j=>A.point j.val)).symm)

end

inductive Mode where
  | single | empty | four | positive | port
  deriving Inhabited,BEq,DecidableEq

def mode (k : Input) : Option Mode :=
  let w:=k.digits
  let z:=w.count 0
  let h:=w.count 4
  let n:=w.count 3
  let wMark:=width k (position k)
  if k.mark=0 then none
  else if z=0 ∧ h=0 ∧ n=1 then some .single
  else if z=1 ∧ h=0 ∧ n=2 ∧ (w.idxOf 0)%3=0 then some .empty
  else if z=0 ∧ h=1 ∧ n≤1 ∧ wMark=4 ∧ (k.mark-1)%3≠0 then some .four
  else if z=0 ∧ h=0 ∧ 2≤n ∧ n≤4 then some .positive
  else if z=1 ∧ h=0 ∧ (w.idxOf 0)%3=0 ∧ 3≤n ∧ n≤4 ∧ (n≠4 ∨ wMark=3) then some .port
  else none

def offset (k : Input) := (k.digits.take (k.mark-1)).sum+k.offset
def value (m : Mode) (k : Input) : List Nat :=
  let w:=k.digits
  match m with
  | .single=>[0,5^9-NineZero.circ w]
  | .empty=>[if w.head?=some 0 then 1 else 0,5^9-NineZero.circ w]
  | .four=>[if w.getD 1 0=4 then 1 else 0]
  | _=>[9-k.mark,4-k.offset]++NineZero.fans w++[NineZero.circ w]

def chart (m : Mode) (k : Input) :=
  poses.foldl (fun a b=>
    if NineZero.num 2000001 (value m (transformed k a))<NineZero.num 2000001 (value m (transformed k b)) then b else a)
    (⟨0,false⟩:Pose)

def group (m : Mode) (k : Input) : List Nat :=
  let w:=k.digits
  match m with
  | .single=>[w.idxOf 1,w.idxOf 3]
  | .empty=>(List.range 9).filter (fun j=>w.getD j 0==3)
  | .four=>[w.count 3,1,w.getD 0 0]++NineZero.fans w
  | _=>[k.mark-1,width k (position k),offset k]++NineZero.fans w++[w.count 3]

def candidates (a : Fin 5) (mark : Fin 9) :=
  (NineZero.words a).flatMap (fun w=>(List.range (w.getD mark.val 0-1)).map (fun off=>(⟨w,mark.val+1,off⟩:Input)))

theorem member (k : Input) (size : k.digits.length=9) (sum : k.digits.sum=18) (cap : ∀v∈k.digits,v≤4)
    (positive : 0<k.mark) (limit : k.mark≤9) (slot : k.offset+2≤k.digits.getD (k.mark-1) 0) :
    ∃a j,k∈candidates a j := by
  obtain ⟨w,e,t⟩:=k
  dsimp only at size sum cap positive limit slot
  obtain ⟨a,on⟩:=NineZero.member w size sum cap
  refine ⟨a,⟨e-1,by omega⟩,List.mem_flatMap.mpr ⟨w,on,List.mem_map.mpr ⟨t,List.mem_range.mpr (by dsimp only; omega),?_⟩⟩⟩
  simp [show e-1+1=e by omega]

end DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked
