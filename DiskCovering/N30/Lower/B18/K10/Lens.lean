module

public import DiskCovering.N30.Lower.B18.Lenses.Search
public import DiskCovering.N30.Lower.B18.Planar.Phases.Bounds
public import DiskCovering.N30.Lower.B18.K10.Scalar.Domain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenLens
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Exact.Root.IntegerDifferenceClosure Lenses.B18Actual.LensCells Lenses.Pair.B18Actual.PairLens Lenses.B18Actual.PairLens

def endPin (i : Int) : End:=⟨Fin.ofNat 18 (i%18).toNat,i/18⟩

def span (site legs : Nat) (l h : Int) : Option Lens:=
  if l≤h ∧ h-l≤9 then some ⟨endPin l,endPin h,site,legs⟩ else none

structure Node where
  region : List Nat
  lens : Lens
  shell : Nat

def onRim (v : Nat) := decide (36≤v ∧ v<46)
def onOwner (v : Nat) := decide (18≤v ∧ v<36)

/-- The shortest shell interval of a central triangle, and the original endpoint
pins of that interval. The measured breadth is filtered again by actual rod length. -/
def interior (r : Fans.B18Actual.FanChart.Ring) (face : List Nat) (j : Nat) : List Node:=Id.run do
  if !(face.all (fun v=>decide (36≤v))) then return []
  let sites:=face.filter onRim
  return sites.flatMap fun a=>sites.filterMap fun b=>do
    let x:=a-36
    let y:=b-36
    let d:=(y+10-x)%10
    if d>3 || !(sites.all fun v=>decide ((v-36+10-x)%10≤d)) then none else
      let lo: Int:=(Fans.B18Actual.FanChart.prefix r x:Int)-1
      let hi: Int:=(Fans.B18Actual.FanChart.prefix r (y+1):Int)+(if y<x then 18 else 0)
      return ⟨face,←span (48+j) 4 lo hi,a⟩

def rims (r : Fans.B18Actual.FanChart.Ring) : List Node:=(List.range 10).filterMap fun i=>do
  let l: Int:=(Fans.B18Actual.FanChart.prefix r i:Int)-1
  let h: Int:=Fans.B18Actual.FanChart.prefix r (i+1)
  return ⟨[36+i],←span (36+i) 3 l h,36+i⟩

/-- The same after-cut SOO face participates. A genuine OOO row has no shell vertex. -/
def mixed (face : List Nat) (j : Nat) : List Node:=Id.run do
  let owners:=face.filter onOwner
  let shells:=face.filter onRim
  if owners.length != 2 || shells.length != 1 then return []
  return owners.flatMap fun a=>[1,2].filterMap fun k=>do
    if !(owners.contains (18+(a-18+k)%18)) then none else
      let x : Int:=a-18
      return ⟨face,←span (48+j) 2 (x-1) (x+k),shells.headD 99⟩

def motifs (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) :=
  let central:=fs.zipIdx.flatMap (fun (t,j)=>interior r t j)
  let rest:=rims r++fs.zipIdx.flatMap (fun (t,j)=>mixed t j)
  central.flatMap fun a=>
    (central.filterMap (fun b=>if a.lens.site<b.lens.site ∧ a.region.any (fun x=>b.region.contains x) then
      some (⟨a.lens,b.lens,2⟩:Motif) else none))++
    rest.map (fun b=>let same:=a.region.contains b.shell
      ⟨a.lens,b.lens,(if same then 1 else 3)+(if b.lens.legs=2 then 1 else 0)⟩)

def balls (fs : List (List Nat)) (adj : Lenses.B18Actual.LensWindows.Adjacency) (i : Nat) : Nat→Finset Nat
  | 0=>{i}
  | n+1=>Lenses.B18Actual.LensWindows.grow fs adj (balls fs adj i n)

theorem balls_eq (fs : List (List Nat)) (i n : Nat) :
    balls fs (Lenses.B18Actual.LensWindows.prepare fs) i n=K8.B18Actual.EightPath.reaches fs i n:=by
  induction n with
  | zero=>rfl
  | succ n h=>
    simp only [balls,Lenses.B18Actual.LensWindows.grow,h,K8.B18Actual.EightPath.reaches]
    congr 1; apply Finset.biUnion_congr rfl; intro v _; exact Lenses.B18Actual.LensWindows.cached_eq fs v

def cache (fs : List (List Nat)) : Array (Array (Finset Nat)) :=
  let adj:=Lenses.B18Actual.LensWindows.prepare fs
  Array.ofFn (fun i : Fin 88=>Array.ofFn (fun k : Fin 5=>balls fs adj i.val k.val))
def reach (c : Array (Array (Finset Nat))) (a k : Nat):=(c.getD a #[]).getD k ∅

theorem reach_sub (fs : List (List Nat)) (a k : Nat) : reach (cache fs) a k⊆K8.B18Actual.EightPath.reaches fs a k:=by
  by_cases av:a<88
  · by_cases kv:k<5
    · simp [reach,cache,Array.getD_eq_getD_getElem?,av,kv,balls_eq]
    · simp [reach,cache,Array.getD_eq_getD_getElem?,av,kv]
  · simp [reach,cache,Array.getD_eq_getD_getElem?,av]

def hasPins (c : Array (Array (Finset Nat))) (l : Lens) :=
  let members:=reach c l.site l.legs
  decide (l.first.pin.val∈members ∧ l.last.pin.val∈members)

def offered (M : Matrix) (c : Array (Array (Finset Nat))) (w : Motif) :=
  hasPins c w.left && hasPins c w.right && decide (w.left.site∈reach c w.right.site w.cost) &&
    (Lenses.B18Actual.LensSearch.search M w 4 (root M w)).any (fun t=>t.check M w (root M w))

def fails (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) :=
  let d:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenAngular.coarse fs r
  (List.finRange 18).any (fun i=>decide (Fans.Window.B18Actual.FanClosure.get d i i<0)) ||
    let c:=cache fs
    (motifs fs r).any (offered (Fans.Window.B18Actual.FanClosure.out d) c)

noncomputable section
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {fs : List (List Nat)}

private theorem paid_aux (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (M : Matrix) (good : Planar.Phases.B18Actual.PhaseBounds.valid F.phase M)
    (c : Array (Array (Finset Nat))) (hsub : ∀ a k, reach c a k ⊆ K8.B18Actual.EightPath.reaches fs a k)
    (w : Motif) (offer : offered M c w=true) : False:=by
  obtain ⟨first,tree⟩:=Bool.and_eq_true_iff.mp offer
  obtain ⟨both,rod⟩:=Bool.and_eq_true_iff.mp first
  obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp both
  let clock:=time F.phase
  have bounds : Bounds M clock:=by
    intro a b
    have h:=good a.pin b.pin
    dsimp only [Planar.Phases.B18Actual.PhaseBounds.val,Planar.Phases.B18Actual.PhaseBounds.unit,Lenses.B18Actual.LensWindows.scale,upper,time,clock] at h ⊢
    push_cast
    linarith only [h]
  have charge (k : Nat) : (k:ℝ)*V.rho≤(k:ℝ)*upperRadius:=
    mul_le_mul_of_nonneg_left (V.rho_lt.trans radius_lt_upperRadius).le (by positivity)
  have getPin (e : End):F.measure.point e.pin.val=boundaryPoint (F.phase e.pin+(e.turns:ℝ)):=by
    rw [boundaryPoint_int_shift,F.pins]
  have actual (l : Lens) (ok:hasPins c l=true) :
      At (F.measure.point l.site) (mid clock l) (half clock l) ((l.legs:ℝ)*upperRadius):=by
    obtain ⟨a,b⟩:=of_decide_eq_true ok
    have plus : mid clock l+half clock l=F.phase l.last.pin+(l.last.turns:ℝ):=by dsimp [mid,half,width,time,clock];ring
    have minus : mid clock l-half clock l=F.phase l.first.pin+(l.first.turns:ℝ):=by dsimp [mid,half,width,time,clock];ring
    exact lens_on F.measure V.radius_nonneg (hsub l.site l.legs b) (hsub l.site l.legs a) (charge l.legs)
      (plus.symm ▸ getPin l.last) (minus.symm ▸ getPin l.first)
  have walk:=K8.B18Actual.EightPath.distance F.measure V.radius_nonneg w.right.site w.cost w.left.site (hsub w.right.site w.cost (of_decide_eq_true rod))
  let real : Realized clock w:=⟨F.measure.point w.left.site,F.measure.point w.right.site,actual w.left left,
    actual w.right right,walk.trans (charge w.cost)⟩
  cases h:Lenses.B18Actual.LensSearch.search M w 4 (root M w) with
  | none=>simp [h] at tree
  | some t=>exact tree_sound bounds w real t _ (root_fits bounds w) (by simpa only [h,Option.any_some] using tree)

theorem paid (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (M : Matrix) (good : Planar.Phases.B18Actual.PhaseBounds.valid F.phase M)
    (w : Motif) (offer : offered M (cache fs) w=true) : False:=
  paid_aux F M good (cache fs) (reach_sub fs) w offer

theorem at_table {hb : V.B=18} (A : K9.Shell.B18Actual.NineSource.Table V hb fs) (r : Fans.B18Actual.FanChart.Ring) : fails fs r=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨F,N,_,same⟩:=Fans.Window.B18Actual.FanMount.network A
  let d:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenAngular.coarse fs r
  have base : Fans.Window.B18Actual.FanClosure.Valid F.phase d := Caps.Force.B18Actual.CapForce.valid F N same (Fans.B18Actual.FanChart.hintsAt fs r 0) (Caps.Force.B18Actual.CapForce.hints fs r 0)
  rcases Bool.or_eq_true_iff.mp yes with cycle|uses
  · obtain ⟨i,_,bad⟩:=List.any_eq_true.mp cycle
    have h : 0≤(Fans.Window.B18Actual.FanClosure.get d i i:ℝ):=by simpa only [sub_self,zero_mul] using base i i
    have neg : Fans.Window.B18Actual.FanClosure.get d i i<0:=of_decide_eq_true bad
    exact (not_lt_of_ge h) (by exact_mod_cast neg)
  obtain ⟨w,_,found⟩:=List.any_eq_true.mp uses
  have good : Planar.Phases.B18Actual.PhaseBounds.valid F.phase (Fans.Window.B18Actual.FanClosure.out d):=by
    intro i j
    have scaled : (Fans.Window.B18Actual.FanClosure.get d i j:ℝ)/1000≤(⌈(Fans.Window.B18Actual.FanClosure.get d i j:ℚ)/1000⌉:ℝ):=by
      exact_mod_cast Int.le_ceil ((Fans.Window.B18Actual.FanClosure.get d i j:ℚ)/1000)
    rw [Planar.Phases.B18Actual.PhaseBounds.val,Fans.Window.B18Actual.FanClosure.out,matrixOfFn_get]
    linarith only [scaled,base i j]
  exact paid F _ good w found

open Classification.B17Profile.Outer.SeventeenProfile
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    fails (Scalar.B18Actual.TenScalarDomain.measuredRows c R) R=false:=by
  rw [Scalar.B18Actual.TenScalarDomain.source M T c src]
  obtain ⟨A⟩:=Planar.Mesh.B18Actual.RawMesh.table M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge
  exact at_table A _
end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenLens
