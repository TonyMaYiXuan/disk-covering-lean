module

public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N30.Lower.B18.K10.Canonical
public import DiskCovering.N30.Lower.B18.K9.Shell.PhaseChart
meta import DiskCovering.N30.Lower.B18.K10.Canonical
meta import DiskCovering.N30.Lower.B18.K9.Shell.PhaseChart

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi K9.Shell.B18Actual.NineSource DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical B17.Whole.Nine.NineAnnulus.Prices
open scoped BigOperators Fin.NatCast

def deficit (i j : Fin 10) : List Nat := List.ofFn (fun k : Fin 10=>
  2-(if i=k then 1 else 0)-(if j=k then 1 else 0))
def bare (s : Fin 10) (p : Nat) : Code := ⟨Finset.univ,s,s+(p : Fin 10),false⟩
def completeRows (W : DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.Word) (F : Finset (Finset DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.Site)) :=
  Planar.Mesh.B18Actual.RawMesh.rows ((F ∪ Finset.univ.image (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.rimRow W)) ∪
    Finset.univ.biUnion (fun i=>Finset.univ.biUnion (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.entryRows W i)))
def rows (p : Nat) (s i j : Fin 10) := completeRows (Fans.B18Actual.FanChart.word ⟨deficit i j,none⟩) (center (bare s p))
def tails : Nat → Nat → List (List Nat)
  | 0,t=>if t=0 then [[]] else []
  | n+1,t=>(List.range 3).flatMap (fun v=>if v≤t then (tails n (t-v)).map (v::·) else [])
private theorem tail_mem (w : List Nat) (cap : ∀ v∈w,v≤2) : w∈tails w.length w.sum := by
  induction w with
  | nil=>simp [tails]
  | cons v t ih=>
    have h:=cap v (by simp)
    have k:=ih (fun x m=>cap x (List.mem_cons_of_mem _ m))
    simp only [List.length_cons,List.sum_cons,tails,List.mem_flatMap]
    refine ⟨v,List.mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left (by omega : v≤v+t.sum)]
    simpa using List.mem_map_of_mem (f := (v::·)) k

private theorem pairTest : (tails 10 18).all (fun w=>decide (∃i j : Fin 10,w=deficit i j))=true:=by native_decide
theorem two_losses (w : List Nat) (n : w.length=10) (t : w.sum=18) (cap : ∀k∈w,k≤2) :
    ∃i j : Fin 10,w=deficit i j:=by
  have h:=tail_mem w cap
  rw [n,t] at h
  exact of_decide_eq_true (List.all_eq_true.mp pairTest w h)

private theorem four : ((choices 3 5).checkAll (fun c=>decide (c=bare c.left 4)))=true:=by native_decide
private theorem five : ((choices 4 4).checkAll (fun c=>decide (c=bare c.left 5)))=true:=by native_decide

theorem bare_center (a b : Nat) (tag : (a=3 ∧ b=5) ∨ (a=4 ∧ b=4)) (c : Code) (on : c∈choices a b) :
    c=bare c.left (a+1):=by
  rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact of_decide_eq_true ((Finset.checkAll_eq_true (choices 3 5) _).mp four c on)
  · exact of_decide_eq_true ((Finset.checkAll_eq_true (choices 4 4) _).mp five c on)

structure View where
  start : Fin 10
  back : Bool
  swap : Bool
  deriving Inhabited, DecidableEq

def views (p : Nat) (s : Fin 10) := ([s,s+(p:Fin 10)].flatMap (fun a=>[false,true].flatMap
  (fun b=>[⟨a,b,false⟩,⟨a,b,true⟩])) : List View)
def owner0 (w : List Nat) (v : View) : Fin 18 := Fin.ofNat 18 ((w.take (v.start.val+(if v.back then 1 else 0))).sum)
def pin0 (w : List Nat) (v : View) : Fin 18 := if v.back then owner0 w v-1 else owner0 w v
def vertex (w : List Nat) (v : View) (k : Nat) :=
  if k<18 then (shift (pin0 w v) v.back (Fin.ofNat 18 k)).val
  else if k<36 then 18+(shift (owner0 w v) v.back (Fin.ofNat 18 (k-18))).val
  else if k<46 then 36+(shift v.start v.back (Fin.ofNat 10 (k-36))).val
  else if (decide (k=47))!=v.swap then 47 else 46
def image (source target : List (List Nat)) (w : List Nat) (v : View) (k : Nat) :=
  if k<48 then vertex w v k else
    let f:=((target[k-48]?).getD []).map (vertex w v)
    48+(source.map List.toFinset).idxOf f.toFinset
def mounted (source target : List (List Nat)) (w : List Nat) (v : View) :=
  let dst:=wireRows source
  let names:=Array.ofFn (fun i : Fin 88=>image source target w v i.val)
  (wireRows target).all (fun e=>decide (e.1<88 ∧ e.2<88 ∧ (names.getD e.1 99,names.getD e.2 99)∈dst))
theorem legs {src tgt : List (List Nat)} {w : List Nat} {v : View} (ok : mounted src tgt w v=true) (e : Nat×Nat)
    (edge : e∈wireRows tgt) : (image src tgt w v e.1,image src tgt w v e.2)∈wireRows src:=by
  obtain ⟨a,b,paid⟩:=of_decide_eq_true (List.all_eq_true.mp ok e edge)
  simpa [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,a,b] using paid

theorem at_pin (src tgt : List (List Nat)) (w : List Nat) (v : View) (i : Fin 18) :
    image src tgt w v i.val=(shift (pin0 w v) v.back i).val:=by
  simp [image,vertex,show i.val<48 by omega,i.isLt,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]

noncomputable section
theorem named_frame {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    {src tgt : List (List Nat)} {w : List Nat} {v : View} (A : Table V hb src) (ok : mounted src tgt w v=true) :
    ∃F : Lenses.B18Actual.LensWindows.Frame V.rho tgt,∀k,F.measure.point k=Planar.B18Actual.OriginalAngle.mirror v.back (A.point (image src tgt w v k)):=by
  let s:=A.start+pin0 w v
  obtain ⟨x,h,lo,hi⟩:=Planar.B18Actual.OriginalAngle.ordered_max V hb s v.back
  let z:=fun k=>Planar.B18Actual.OriginalAngle.mirror v.back (A.point (image src tgt w v k))
  have points (i : Fin 18) : z i.val=boundaryPoint (x i):=by
    dsimp only [z];rw [at_pin,A.pin_point]
    have same : A.pinIndex (shift (pin0 w v) v.back i)=(Planar.B18Actual.OriginalAngle.shift s v.back i).cast hb.symm:=by
      unfold K9.Shell.B18Actual.NineSource.Table.pinIndex Planar.B18Actual.OriginalAngle.shift shift s
      cases v.back <;> simp <;> abel
    rw [same];exact h i
  refine ⟨⟨⟨z,?_,?_,?_⟩,x,points,lo,hi⟩,fun _=>rfl⟩
  · intro e leg;dsimp only [z];rw [Planar.B18Actual.OriginalAngle.mirror_dist];exact A.wire_bound (image src tgt w v e.1, image src tgt w v e.2) (legs ok e leg)
  · intro i;rw [points];exact boundaryPoint_sqNorm _
  · dsimp only [z];simp_rw [at_pin]
    exact (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.floor A).trans_eq (congrArg (fun u : ℝ=>(1/2)*u)
      (circulation (pin0 w v) v.back (fun j=>A.point j.val)).symm)
theorem frame {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    {src tgt : List (List Nat)} {w : List Nat} {v : View} (A : Table V hb src) (ok : mounted src tgt w v=true) :
    Nonempty (Lenses.B18Actual.LensWindows.Frame V.rho tgt):=by
  obtain ⟨F,_⟩:=named_frame A ok
  exact ⟨F⟩

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare
