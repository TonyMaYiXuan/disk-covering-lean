module

public import DiskCovering.N30.Lower.B18.Planar.MeasuredRing
meta import DiskCovering.N30.Lower.B18.Planar.MeasuredRing

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Collar.B18Actual.ThreeStepCollar
open DiskCovering.Geometry.Basic (length)
open K10.B18Actual.TenOuter Fans.B18Actual.FanChart DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Exact.Root.IntegerDifferenceClosure

def words : Nat→List (List Nat)
  | 0=>[[]]
  | k+1=>(words k).flatMap (fun w=>[0::w,3::w])
def neighbors (p : List Nat) := ((List.finRange 10).filter
  (fun i=>decide (p.getD i.val 0=0 ∧ p.getD (i+1).val 0=0))).length
def active (p : List Nat) := decide (p.sum=18 ∧ 2≤neighbors p)
def tags (p : List Nat) : List (Option (Nat×Nat)) :=
  none::(List.range 10).flatMap (fun i=>(List.range (p.getD i 0-1)).map (fun j=>some (i,j)))
def impossible (p : List Nat) (ear : Option (Nat×Nat)) :=
  let d:=Lenses.B18Actual.LensWindows.closed (DiskCovering.N30.Lower.B18.Planar.Collar.B18Actual.CollarEarly.rows (word ⟨p,ear⟩))
  (List.finRange 18).any (fun i=>decide (matrixGet Lenses.B18Actual.LensWindows.scale d i i<0))
def debt (p : List Nat) := if active p then (tags p).all (impossible p) else true

private theorem data : (words 10).all debt=true := by native_decide

private theorem wordIn (p : List Nat) (shape : ∀i∈p,i=0 ∨ i=3) : p∈words p.length := by
  induction p with
  | nil=>simp [words]
  | cons h t ih=>
    apply List.mem_flatMap.mpr
    refine ⟨t,ih (fun i m=>shape i (List.mem_cons_of_mem _ m)),?_⟩
    rcases shape h (by simp) with zero|three
    · simp [zero]
    · simp [three]

noncomputable section
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)
local notation "W" => originalWord M P hk whole
local notation "p" => List.ofFn (K10.B18Actual.TenOuter.steps W)

include whole hb in
/-- For every central triangulation and every genuine ear offset, a collar
with only empty or three-step receivers has at most one adjacent empty pair. -/
theorem excludes (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (few : ears D≤1) (alphabet : ∀i : Fin 10,K10.B18Actual.TenOuter.steps W i=0 ∨ K10.B18Actual.TenOuter.steps W i=3)
    (cluster : 2≤neighbors p) : False := by
  obtain ⟨tag,read,_,mark⟩:=DiskCovering.N30.Lower.B18.Planar.B18Actual.MeasuredRing.original M P hk whole few
  obtain ⟨size,sum,_⟩:=DiskCovering.N30.Lower.B18.Planar.B18Actual.MeasuredRing.budget M P hk whole hb hm few tag
  have word : p∈words 10:=by
    have member:=wordIn p (by intro a mem;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem;exact alphabet i)
    simpa using member
  have inTags : tag∈tags p:=by
    cases cut : tag with
    | none=>simp [tags]
    | some pos=>
      obtain ⟨i,o⟩:=pos
      obtain ⟨t,h,rfl,rfl,same⟩:=mark i o cut
      have lookup : ((List.ofFn (K10.B18Actual.TenOuter.steps (originalWord M P hk whole))).getD) t.val 0=K10.B18Actual.TenOuter.steps W t:=by
        rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
      have count:=Caps.B18Actual.CapRead.true_steps W t h same t
      rw [ite_eq_left rfl] at count
      have slot : h.val<((List.ofFn (K10.B18Actual.TenOuter.steps (originalWord M P hk whole))).getD) t.val 0-1:=by rw [lookup,count]; have := h.isLt; omega
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t.val,List.mem_range.mpr t.isLt,
        List.mem_map.mpr ⟨h.val,List.mem_range.mpr slot,rfl⟩⟩)
  have ready:=List.all_eq_true.mp data p word
  have chosen : active p=true:=decide_eq_true ⟨sum,cluster⟩
  rw [debt,ite_eq_left chosen] at ready
  obtain ⟨i,_,bad⟩:=List.any_eq_true.mp (List.all_eq_true.mp ready tag inTags)
  obtain ⟨F,_,_⟩:=DiskCovering.N30.Lower.B18.Planar.Collar.B18Actual.CollarEarly.original M P hk whole hb x y hm pair edge
  have lower:=Lenses.B18Actual.LensWindows.frame_bounds (V:=D) F i i
  have below : matrixGet Lenses.B18Actual.LensWindows.scale (Lenses.B18Actual.LensWindows.closed (DiskCovering.N30.Lower.B18.Planar.Collar.B18Actual.CollarEarly.rows W)) i i<0:=by
    have num : matrixGet Lenses.B18Actual.LensWindows.scale (Lenses.B18Actual.LensWindows.closed (DiskCovering.N30.Lower.B18.Planar.Collar.B18Actual.CollarEarly.rows (Fans.B18Actual.FanChart.word ⟨p,tag⟩))) i i<0:=of_decide_eq_true bad
    have same:=congrArg (fun u=>matrixGet Lenses.B18Actual.LensWindows.scale (Lenses.B18Actual.LensWindows.closed (DiskCovering.N30.Lower.B18.Planar.Collar.B18Actual.CollarEarly.rows u)) i i) read
    rwa [same]
  have negativity : (matrixGet Lenses.B18Actual.LensWindows.scale (Lenses.B18Actual.LensWindows.closed (DiskCovering.N30.Lower.B18.Planar.Collar.B18Actual.CollarEarly.rows W)) i i:ℝ)<0:=by exact_mod_cast below
  linarith only [lower,negativity]

end
end DiskCovering.N30.Lower.B18.Planar.Collar.B18Actual.ThreeStepCollar
