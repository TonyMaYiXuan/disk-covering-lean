module

public import DiskCovering.N30.Lower.B18.K10.FaceLists
public import DiskCovering.N30.Lower.B18.K10.Pairs.Geometry
meta import DiskCovering.N30.Lower.B18.K10.FaceLists
meta import DiskCovering.N30.Lower.B18.K10.Pairs.Geometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry

def rim (i : Fin 10) : Tile:={shell i,shell (i+1),own i.val}
def whole (C : Finset Tile) := C∪Finset.univ.image rim
def label : Site→Nat | .inl _=>2 | .inr (.inl _)=>0 | .inr (.inr _)=>1
def price (b : Bool) (v : Site) : ℚ:=match label v with | 0=>0 | 1=>DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q b | _=> -0.5
structure Term where
  mode : Fin 5
  x : Site
  u : Site
  y : Site
  z : Site
  deriving DecidableEq
def first (t : Term) : Tile:={t.x,t.y,t.z}
def second (t : Term) : Tile:={t.u,t.y,t.z}
def tiles (t : Term) := if t.mode=4 then [first t] else [first t,second t]
def j (t : Term) : DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.Kind:=Fin.ofNat 4 t.mode.val
def h (b : Bool) (t : Term) : ℚ:=if t.mode=3 then DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q b else 0
def fare (b : Bool) (t : Term) : ℚ:=if t.mode=4 then DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.owner
  else DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.fare b (j t)+2*h b t*3.141593
def valid (b : Bool) (t : Term) :=
  if t.mode=4 then decide (price b t.x= -0.5 ∧ price b t.y=0 ∧ price b t.z=0)
  else decide (price b t.x=h b t+DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.w b (j t) ∧ price b t.u=h b t-DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.p b (j t) ∧
    price b t.y=h b t ∧ price b t.z=h b t ∧ 0≤h b t)

def terms (F : Finset Tile) (b : Bool) (k : Fin 5) : List Term :=
  (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.tiles F).flatMap fun f=>(DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.vertices f).flatMap fun x=>
    match DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.vertices (f.erase x) with
    | [y,z]=>if k=4 then [⟨k,x,x,y,z⟩].filter (valid b) else
        (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.tiles (F.erase f)).flatMap fun g=>((DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists.vertices g).filterMap fun u=>
          let t:Term:=⟨k,x,u,y,z⟩
          if g.erase u={y,z} ∧ valid b t then some t else none)
    | _=>[]
def insertTerm (state : Finset Tile×List Term) (t : Term) :=
  let s:=(tiles t).toFinset
  if s⊆state.1 then (state.1\s,t::state.2) else state
def plan (C : Finset Tile) (b : Bool) :=
  let F:=whole C
  (([3,0,1,2,4]:List (Fin 5)).foldl (fun st k=>(terms st.1 b k).foldl insertTerm st) (F,[])).2
def budget (b : Bool) : ℚ:=(8.09+2*DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis.q b)*(2*3.141592)-18*1.5968+(if b then 0 else 0.5636)
def checkAt (C : Finset Tile) (b : Bool) (limit : ℚ) :=
  let F:=whole C;let ts:=plan C b;let cover:=ts.flatMap tiles
  decide (F.card=22 ∧ cover.Nodup ∧ cover.toFinset=F) && ts.all (valid b) && decide ((ts.map (fare b)).sum<limit)
def check (C : Finset Tile) (b : Bool):=checkAt C b (budget b)

set_option maxRecDepth 200000 in
theorem low : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 1 2).checkAll (fun c=>check (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) true)=true:=by
  native_decide
set_option maxRecDepth 200000 in
theorem mid : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 2 2).checkAll (fun c=>check (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) false)=true:=by
  native_decide
set_option maxRecDepth 200000 in
theorem markedFourSix : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 1 3).checkAll (fun c=>check (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) false)=true:=by
  native_decide
end DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairPlan
