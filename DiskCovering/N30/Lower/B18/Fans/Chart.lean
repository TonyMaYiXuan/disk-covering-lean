module

public import DiskCovering.N30.Lower.B18.Fans.Window.Closure
public import DiskCovering.N30.Lower.B18.Caps.Read

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.B18Actual.FanChart
open DiskCovering.Geometry.Basic (length)
open Window.B18Actual.FanArc Window.B18Actual.FanMount Window.B18Actual.FanClosure Caps.B18Actual.CapModels K10.B18Actual.TenOuter

structure Ring where
  steps : List Nat
  ear : Option (Nat × Nat)
  deriving Inhabited

def «prefix» (w : Ring) (i : Nat) := (w.steps.take i).sum
def origin (w : Ring) := match w.ear with | none=>0 | some (e,o)=>«prefix» w e+o
def receiver (w : Ring) (j : Nat) := ((List.range 10).find? (fun i=>decide (j<«prefix» w (i+1)))).getD 0

def word (w : Ring) : K10.B18Actual.TenOuter.Word where
  width i:=w.steps.getD i.val 0 - (if w.ear.map Prod.fst=some i.val then 1 else 0)
  skip i j:=decide (w.ear=some (i.val,j.val))

def outer (w : Ring) :=
  let rim:= (List.range 10).map (fun i=>[36+i,siteOwner («prefix» w (i+1)+18-origin w),36+(i+1)%10])
  let fringe:=(List.range 18).map fun i=>
    let s:=receiver w ((origin w+i)%18)
    if w.ear.isSome ∧ i=0 then [18,19,20]
    else if w.ear.isSome ∧ i=1 then [36+s,18,20]
    else [36+s,siteOwner i,siteOwner (i+1)]
  fringe++rim

def rows (w : Ring) (c : Center) := outer w ++ centerRows c

def face (fs : List (List Nat)) (v : List Nat) :=
  48+fs.findIdx (fun r=>r.toFinset==v.toFinset)

def mountAt (fs : List (List Nat)) (W : Ring) (o : Nat) (r : Row) (start : Fin 10) (back : Bool) : Mount :=
  let base : ℤ:=if back then («prefix» W (start.val+1):ℤ)-o else («prefix» W start.val:ℤ)-1-o
  let sign : ℤ:=if back then -1 else 1
  let pin:=fun j : Nat=>((base+sign*j)%18).toNat
  let own:=fun j : Nat=>18+(pin j+(if back then 0 else 1))%18
  let shell:=fun k : Nat=>36+(((start.val:ℤ)+sign*k)%10).toNat
  let «prefix»:=fun i : Nat=>(r.word.take i).sum
  let fringe:=(List.range r.word.length).flatMap fun k=>(List.range (r.word.getD k 0)).map fun l=>
    let i:=«prefix» k+l
    face fs [own i,own (i+1),shell k]
  let rim:=(List.range (r.word.length-1)).map fun k=>face fs [shell k,shell (k+1),own («prefix» (k+1))]
  ⟨((List.range (r.span+1)).map pin ++ (List.range r.span).map own ++
    (List.range r.word.length).map shell ++ fringe ++ rim).toArray,base,back⟩

def mount (fs : List (List Nat)) (W : Ring) := mountAt fs W (origin W)

def «matches» (W : Ring) (r : Row) (s : Fin 10) (back : Bool) :=
  (List.range r.word.length).all fun i=>
    let j:=(if back then s-Fin.ofNat 10 i else s+Fin.ofNat 10 i).val
    decide (W.ear.map Prod.fst≠some j ∧ W.steps.getD j 0=r.word.getD i 0)

def hintsAt (fs : List (List Nat)) (W : Ring) (o : Nat) :=
  let cells:=book.zipIdx.mergeSort (fun a b=>decide (a.1.word.length≤b.1.word.length))
  cells.flatMap fun (r,k)=>(List.finRange 10).flatMap fun s=>[false,true].filterMap fun back=>
    if «matches» W r s back then some (⟨k,mountAt fs W o r s back⟩ : Hint) else none

def hints (fs : List (List Nat)) (W : Ring) := hintsAt fs W (origin W)

def endAt (j : ℤ) : Lenses.B18Actual.LensCells.End := ⟨residue j,j/18⟩
def cone (i : Fin 10) (a b c d : Int) : Planar.Radial.B18Actual.RadialSite.Four := ⟨36+i.val,endAt a,endAt b,endAt c,endAt d⟩

def check (w : Ring) (c : Center) (f : Planar.Radial.B18Actual.RadialSite.Four) :=
  let fs:=rows w c
  Window.B18Actual.FanClosure.verify fs (hints fs w) f &&
    K10.B18Actual.TenFaceMap.fits ⟨Fin.ofNat 18 (origin w),0,false⟩ fs (Caps.B18Actual.CapBalanced.assembled c (word w))

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include hb in
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (w : Ring) (c : Center) (f : Planar.Radial.B18Actual.RadialSite.Four) (paid : check w c f=true)
    (inner : Caps.B18Actual.CapBalanced.originalCenter M P hk x y=Caps.B18Actual.CapBalanced.core c)
    (outer : K10.B18Actual.TenOuter.originalWord M P hk whole=word w) : False := by
  obtain ⟨angle,fit⟩:=Bool.and_eq_true_iff.mp paid
  have actual : K10.B18Actual.TenFaceMap.fits ⟨Fin.ofNat 18 (origin w),0,false⟩ (rows w c) (K10.B18Actual.TenFaceMap.source M P hk whole x y)=true:=by
    unfold K10.B18Actual.TenFaceMap.source K10.B18Actual.TenOuter.raw
    change K10.B18Actual.TenFaceMap.fits _ _ ((Caps.B18Actual.CapBalanced.originalCenter M P hk x y ∪ _) ∪ _)=true
    rw [inner,outer];exact fit
  obtain ⟨T⟩:=K10.B18Actual.TenFaceMap.physical M P hk whole hb x y hm pair edge _ _ actual
  exact Window.B18Actual.FanClosure.excluded T (hints _ w) f angle

end
end DiskCovering.N30.Lower.B18.Fans.B18Actual.FanChart
