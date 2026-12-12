module

public import DiskCovering.N30.Lower.B18.K10.Terminal.Gate

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleWitness
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Caps.B18Actual.CapRodPrice
open scoped Classical

/-- The shell and the oriented switch cycle have independent origins. An original
triangular witness can serve every positively priced corner it actually contains. -/
structure Frame where
  shell : Fin 10
  reversed : Bool
  swap : Bool
def site (q : Frame) (i : Nat) :=
  if i<36 then i else if i<46 then
    let j:=Fin.ofNat 10 (i-36)
    36+(if q.reversed then q.shell-j else q.shell+j).val
  else if q.swap then 46+(47-i) else i
def charged (p : Packet) (q : Frame) (w : Nat) :=
  p.rods.filterMap fun e=>
    if e.a.val=w then some (site q e.b.val) else if e.b.val=w then some (site q e.a.val) else none
def assign (p : Packet) (q : Frame) (fs : List (List Nat)) (i : Fin 88) : Nat:=
  if i.val<48 then site q i.val else
    let target:=charged p q i.val
    48+fs.findIdx (fun f=>target.all f.contains)
def fast (p : Packet) (q : Frame) (fs : List (List Nat)) :=
  let map:=Vector.ofFn (assign p q fs)
  let ws:=(K9.Shell.B18Actual.NineSource.wireRows fs).toFinset
  p.rods.all fun e=>
    let a:=map.get e.a;let b:=map.get e.b
    e.count==1 && decide ((a,b)∈ws ∨ (b,a)∈ws)
def frames := (List.finRange 10).flatMap fun s=>[false,true].flatMap fun b=>[false,true].map fun v=>(⟨s,b,v⟩:Frame)
def mount (p : Fin 18) (back : Bool) : Terminal.B18Actual.TenTerminalGate.Mount:=⟨⟨p,0,false⟩,back⟩
def used (pool : Terminal.B18Actual.TenTerminalRead.Block) (C : Finset Tile) (W : Word) (p : Fin 18) (back : Bool) :=
  let m:=mount p back
  let fs:=Terminal.B18Actual.TenTerminalGate.ring m C W
  DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits m.q (if back then Caps.B18Actual.CapMirror.faces fs else fs) (Stars.B18Actual.TenStarBudget.region C W) &&
    pool.val.any (fun price=>frames.any (fun q=>fast price q fs))
def blocked (pool : Terminal.B18Actual.TenTerminalRead.Block) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :=
  r.ear.isNone && (List.finRange 18).any (fun j=>[false,true].any (used pool (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) (Fans.B18Actual.FanChart.word r) j))

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

theorem paid {fs : List (List Nat)} (A : Measurements ρ fs) (rr : 0≤ρ) (less : ρ≤upperRadius)
    (p : Packet) (q : Frame) (checked : accepts p=true) (yes : fast p q fs=true) : False:=by
  apply excludes_mapped A rr less p checked (assign p q fs)
  · intro i
    simp [assign,pin,site,show i.val<48 by omega,show i.val<36 by omega]
  · intro e member
    obtain ⟨steps,onEdge⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp yes e member)
    refine Or.inl ⟨by simpa only [beq_iff_eq] using steps,?_⟩
    simpa only [Exact.Certificate.FiniteTable.vector_get_ofFn,List.mem_toFinset,link] using of_decide_eq_true onEdge

include hb in
theorem physical (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (p : Packet) (checked : accepts p=true) (q : Frame) (m : Terminal.B18Actual.TenTerminalGate.Mount)
    (fit : DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits m.q (if m.back then Caps.B18Actual.CapMirror.faces (Terminal.B18Actual.TenTerminalGate.ring m C (Fans.B18Actual.FanChart.word R)) else
      Terminal.B18Actual.TenTerminalGate.ring m C (Fans.B18Actual.FanChart.word R)) (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R))=true)
    (yes : fast p q (Terminal.B18Actual.TenTerminalGate.ring m C (Fans.B18Actual.FanChart.word R))=true) : False:=by
  let fs:=Terminal.B18Actual.TenTerminalGate.ring m C (Fans.B18Actual.FanChart.word R)
  have all:Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R)=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y:=by
    rw [←T.read,src]
    unfold Stars.B18Actual.TenStarBudget.region Caps.B18Actual.CapAnnulus.annulus DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.raw
    simp only [Caps.B18Actual.CapBalanced.originalCenter,Finset.union_assoc]
  rw [all] at fit
  cases back:m.back
  · simp only [back,Bool.false_eq_true,ite_false] at fit
    obtain ⟨A⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.physical M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge m.q fs fit
    exact paid (measurements A) M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le p q checked yes
  · simp only [back,ite_true] at fit
    obtain ⟨A⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.physical M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge m.q (Caps.B18Actual.CapMirror.faces fs) fit
    exact paid (Caps.B18Actual.CapMirror.measurements A) M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le p q checked yes

include hb in
theorem original (hm : M.diagram.m=30) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (pool : Terminal.B18Actual.TenTerminalRead.Block) : blocked pool c R=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,found⟩:=Bool.and_eq_true_iff.mp yes
  obtain ⟨j,_,openFrame⟩:=List.any_eq_true.mp found
  obtain ⟨b,_,hit⟩:=List.any_eq_true.mp openFrame
  obtain ⟨matchRow,rows⟩:=Bool.and_eq_true_iff.mp hit
  obtain ⟨p,on,framesOK⟩:=List.any_eq_true.mp rows
  obtain ⟨q,_,yes⟩:=List.any_eq_true.mp framesOK
  exact physical M T hb hm _ src p (List.all_eq_true.mp pool.property p on) q (mount j b) matchRow yes

end
end DiskCovering.N30.Lower.B18.K10.Single.B18Actual.TenSingleWitness
