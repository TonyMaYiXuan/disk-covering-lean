module

public import DiskCovering.N28.Lower.B16.LowDegree.PortBalance
public import DiskCovering.N28.Lower.Classification.PatchDegrees
public import DiskCovering.N28.Lower.B15.DeepPrice
public import DiskCovering.N28.Lower.Classification.OrientedPatch
public import DiskCovering.N28.Lower.Classification.PatchBits
meta import DiskCovering.N28.Lower.B16.LowDegree.PortBalance
meta import DiskCovering.N28.Lower.Classification.PatchDegrees
meta import DiskCovering.N28.Lower.B15.DeepPrice
meta import DiskCovering.N28.Lower.Classification.OrientedPatch
meta import DiskCovering.N28.Lower.Classification.PatchBits

import DiskCovering.N28.Lower.Classification.PatchDense
meta import DiskCovering.N28.Lower.Classification.PatchDense

@[expose] public section

namespace DiskCovering.N28.Lower.B15.K12.Windows.TwelveWindows
open Geometry.Basic (length)
open Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open B16.LowDegree.UnmarkedRing Classification.OneDeepPatch
open B16.LowDegree.PortBalance
open Geometry.FiniteComplex.FiniteBoundaryIntegral
open Classification.OrientedPatch (corners edges)
open scoped BigOperators

abbrev Node := Fin 13
abbrev Tile := Finset Node
abbrev Window := Fin 12 × Fin 6
abbrev Triple := Node×Node×Node
def sh (i : Fin 12) : Node := i.castSucc
def v (w : Window) (j : Nat) : Node := sh (w.1+Fin.ofNat 12 j)
def tax (w : Window) : Nat := if w.2.val=5 then 270 else 0
def offered (w : Window) := 2≤w.2.val ∧
  (w.2.val≤3 ∨ (w.2.val=4 ∧ w.1.val≤7) ∨ (w.2.val=5 ∧ w.1.val≤6))
instance (w : Window) : Decidable (offered w) := by unfold offered; infer_instance

def steps := (List.finRange 6).flatMap (fun s=> (List.finRange 12).map (fun j=>(j,s)))
def mask (X : Finset Tile) := Finset.univ.filter (fun i : Fin 12=>Classification.OneDeepPatch.adjacent X 12 (sh i))
def gap (m : Finset (Fin 12)) (u : Fin 12) (s : Nat) :=
  u∈m ∧ u+Fin.ofNat 12 s∈m ∧ ∀ j : Fin (s-1),u+Fin.ofNat 12 (j.val+1)∉m
instance (m : Finset (Fin 12)) (u : Fin 12) (s : Nat) : Decidable (gap m u s) := by unfold gap; infer_instance

def chooseWindow (m : Finset (Fin 12)) : Window := (steps.find? (fun w=>
  decide (offered w ∧ gap m w.1 w.2.val ∧ tax w≤B16.LowDegree.DeepPayment.amount m.card))).getD (0,0)

def form (m : Finset (Fin 12)) (f : Tile) : Triple :=
  match f.sort (·≤·) with
  | [a,b,c] =>
    if c=12 ∧ ¬gap m (Fin.ofNat 12 a.val) ((12+b.val-a.val)%12) then (b,a,c) else (a,b,c)
  | _ => (0,0,0)

def polygon (w : Window) := (List.range (w.2.val+1)).map (v w)
def contour (w : Window) := (List.range w.2.val).map (fun j=>(v w j,v w (j+1))) ++ [(v w w.2.val,v w 0)]
def disk (X : Finset Tile) (w : Window) := X.filter (fun f=>f⊆(polygon w).toFinset)
def tip (w : Window) : Triple := (v w 0,v w w.2.val,12)
def ear (w : Window) : Triple := (v w 0,v w 1,v w 2)

open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
def site (i : Node) : Site := siteAt (30+i.val)
def trace (t : Triple) (sgn : Int) : List Arc :=
  [⟨site t.1,site t.2.1,sgn⟩,⟨site t.2.1,site t.2.2,sgn⟩,⟨site t.2.2,site t.1,sgn⟩]
def selected (w : Window) := if w.2.val=2 then [tip w,ear w] else [tip w]
def pocket (w : Window) (sgn : Int) : List Arc :=
  (contour w).map (fun e=>⟨site e.1,site e.2,sgn⟩)
def source (w : Window) (i : Fin 4) : List Arc :=
  ![cycle 30 12,cycle 30 12 ++ (selected w).flatMap (fun t=>trace t (-1)),
    pocket w 1,cycle 30 12 ++ pocket w (-1)] i
def count (w : Window) (i : Fin 4) : Nat :=
  ![12,12-(selected w).length,w.2.val-1,12-(w.2.val-1)] i
def chargeTax (w : Window) (i : Fin 4) : Nat := if i=0 ∨ i=3 then tax w else 0
def capacity (w : Window) (i : Fin 4) : ℚ := (count w i:ℚ)*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-(chargeTax w i:ℚ)/1000
def region (X : Finset Tile) (w : Window) (i : Fin 4) : Finset Tile :=
  ![X,X \ ((selected w).map corners).toFinset,disk X w,X \ disk X w] i
@[instance_reducible] def tileOrder : LinearOrder Tile := LinearOrder.lift' (fun f : Tile=>f.sort (·≤·)) (by
  intro a b he
  simpa using congrArg List.toFinset he)

def series (Y : Finset Tile) : List Tile :=
  letI := tileOrder
  Y.sort (@LE.le Tile tileOrder.toLE)
theorem series_set (Y : Finset Tile) : (series Y).toFinset=Y := by
  simp only [series, Finset.sort_toFinset]
theorem series_nodup (Y : Finset Tile) : (series Y).Nodup := by
  simp only [series, Finset.sort_nodup]

def Costs (X : Finset Tile) (w : Window) (m : Finset (Fin 12)) : Prop :=
  ∀ i : Fin 4,
    let Y:=region X w i
    Y⊆X ∧ Y.card=count w i ∧ 0<Y.card ∧
    (chargeTax w i=0 ∨ ∀ f∈X,12∈f → f∈Y) ∧
    B16.LowDegree.PortBalance.agrees (source w i) ((series Y).flatMap (fun f=>trace (form m f) 1))=true
instance (X : Finset Tile) (w : Window) (m : Finset (Fin 12)) : Decidable (Costs X w m) := by unfold Costs; infer_instance

def Good (X : Finset Tile) : Prop :=
  let m:=mask X
  let w:=chooseWindow m
  let F:=disk X w
  m.card=Classification.OneDeepPatch.internal X 12 ∧ offered w ∧ tax w≤B16.LowDegree.DeepPayment.amount m.card ∧
  Classification.OrientedPatch.Balanced X (form m) ∧ corners (tip w)∈X ∧ edges (form m (corners (tip w)))=edges (tip w) ∧
  (w.2.val=2 → corners (ear w)∈X ∧ edges (form m (corners (ear w)))=edges (ear w)) ∧
  F.card+1=w.2.val ∧ boundaryEdges F (edges ∘ form m)=(contour w).toFinset ∧ Costs X w m
instance (X : Finset Tile) : Decidable (Good X) := by unfold Good; infer_instance

def space (a : Node) : Space Tile Tile := { Classification.OneDeepPatch.space 12 with
  faces := (Classification.OneDeepPatch.space 12).faces.filter (fun f=>decide (¬(0∈f ∧ 1∈f) ∨ f=({0,1,a}:Tile))) }
def run (a : Node) : Bool :=
  let s:=space a
  let p:=Classification.OneDeepPatch.Fast.build s
  Classification.OneDeepPatch.Fast.run s p (fun X=> !(s.closed X) || !(decide (5≤Classification.OneDeepPatch.internal X 12 ∧ Classification.OneDeepPatch.internal X 12≤7)) ||
    decide (Good X)) 12 ∅ ⟨p.waiting,p.free⟩

private def restricted (base : Space Tile Tile) (a : Node) : Space Tile Tile :=
  { base with faces := base.faces.filter (fun f=>decide (¬(0∈f ∧ 1∈f) ∨ f=({0,1,a}:Tile))) }

private def directed (t : Triple) : List (Node × Node) :=
  [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]

private def balancedFast (fs : List Tile) (oriented : Tile → Triple) : Bool :=
  let rows := fs.map (fun f => (f,oriented f))
  let inc := rows.flatMap (fun row => directed row.2)
  rows.all (fun (f,t) => decide (corners t=f ∧ t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2)) &&
  decide inc.Nodup &&
  decide ((inc.filter (fun e => !inc.contains e.swap)).toFinset =
    Finset.univ.image (Classification.OrientedPatch.boundary (k := 12)))

private theorem mem_directed (t : Triple) (e : Node × Node) :
    e ∈ directed t ↔ e ∈ edges t := by simp [directed, edges]

private theorem directed_nodup (t : Triple)
    (h : t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2) : (directed t).Nodup := by
  rcases t with ⟨a,b,c⟩
  simp [directed, Prod.mk.injEq, h.1, h.2.1, h.2.2]

private theorem mem_series (X : Finset Tile) (f : Tile) : f ∈ series X ↔ f ∈ X := by
  rw [← List.mem_toFinset, series_set]

private theorem balancedFast_eq (X : Finset Tile) (oriented : Tile → Triple) :
    balancedFast (series X) oriented = true ↔ Classification.OrientedPatch.Balanced X oriented := by
  let fs := series X
  let row := fun f : Tile => directed (oriented f)
  let inc := fs.flatMap row
  have incSet : inc.toFinset = Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges X (edges ∘ oriented) := by
    ext e
    simp [inc, fs, row, Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges, Finset.mem_biUnion,
      List.mem_flatMap, mem_series, mem_directed]
  have rimSet : (inc.filter fun e => !inc.contains e.swap).toFinset =
      boundaryEdges X (edges ∘ oriented) := by
    simp only [List.toFinset_filter, List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not,
      ← List.mem_toFinset (l := inc), incSet, boundaryEdges]
  let good := fun f : Tile => corners (oriented f)=f ∧ (oriented f).1≠(oriented f).2.1 ∧
    (oriented f).1≠(oriented f).2.2 ∧ (oriented f).2.1≠(oriented f).2.2
  have pairwise : fs.Pairwise (fun f g => List.Disjoint (row f) (row g)) ↔
      ∀ f∈X, ∀ g∈X, ∀ e∈edges (oriented f), e∈edges (oriented g) → f=g := by
    constructor
    · intro pair f hf g hg e ef eg
      by_contra ne
      obtain ⟨i,hi,ie⟩ := List.mem_iff_getElem.mp ((mem_series X f).mpr hf)
      obtain ⟨j,hj,je⟩ := List.mem_iff_getElem.mp ((mem_series X g).mpr hg)
      have ij : i ≠ j := by
        intro eq
        subst j
        exact ne (ie.symm.trans je)
      rcases Nat.lt_or_gt_of_ne ij with lt | lt
      · have dis := List.Pairwise.rel_getElem_of_lt hi hj pair lt
        rw [ie,je] at dis
        exact List.disjoint_left.mp dis ((mem_directed _ e).mpr ef) ((mem_directed _ e).mpr eg)
      · have dis := List.Pairwise.rel_getElem_of_lt hj hi pair lt
        rw [je,ie] at dis
        exact List.disjoint_left.mp dis ((mem_directed _ e).mpr eg) ((mem_directed _ e).mpr ef)
    · intro unique
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt
      apply List.disjoint_left.mpr
      intro e ef eg
      have eq := unique fs[i] ((mem_series X _).mp (List.getElem_mem hi))
        fs[j] ((mem_series X _).mp (List.getElem_mem hj))
        e ((mem_directed _ e).mp ef) ((mem_directed _ e).mp eg)
      exact (Nat.ne_of_lt lt) ((series_nodup X).eq_of_getElem_eq hi hj eq)
  have main (h : ∀ f∈X, good f) : inc.Nodup ↔
      ∀ f∈X, ∀ g∈X, ∀ e∈edges (oriented f), e∈edges (oriented g) → f=g := by
    rw [show inc = fs.flatMap row from rfl, List.nodup_flatMap]
    change (_ ∧ fs.Pairwise (fun f g => List.Disjoint (row f) (row g))) ↔ _
    rw [pairwise]
    exact and_iff_right (fun f hf => directed_nodup _ (h f ((mem_series X f).mp hf)).2)
  unfold balancedFast Classification.OrientedPatch.Balanced
  simp only [List.all_map, List.flatMap_map, Function.comp_def, List.all_eq_true,
    decide_eq_true_eq, Bool.and_eq_true, mem_series]
  change ((∀ f∈X, good f) ∧ inc.Nodup) ∧ _ ↔ (∀ f∈X, good f) ∧ _
  rw [rimSet]
  constructor
  · rintro ⟨⟨h, unique⟩, rim⟩
    exact ⟨h, (main h).mp unique, rim⟩
  · rintro ⟨h, unique, rim⟩
    exact ⟨⟨h, (main h).mpr unique⟩, rim⟩

private def goodFast (X : Finset Tile) : Bool :=
  let m := mask X
  let degree := Classification.OneDeepPatch.internal X 12
  let w := chooseWindow m
  let F := disk X w
  let oriented := form m
  decide (5≤degree ∧ degree≤7) == false ||
  (decide (m.card=degree ∧ offered w ∧ tax w≤B16.LowDegree.DeepPayment.amount m.card) &&
   balancedFast (series X) oriented &&
   decide (corners (tip w)∈X ∧ edges (oriented (corners (tip w)))=edges (tip w) ∧
      (w.2.val=2 → corners (ear w)∈X ∧ edges (oriented (corners (ear w)))=edges (ear w)) ∧
      F.card+1=w.2.val ∧ boundaryEdges F (edges ∘ oriented)=(contour w).toFinset ∧ Costs X w m))

private theorem goodFast_eq (X : Finset Tile) :
    goodFast X =
      (!(decide (5≤Classification.OneDeepPatch.internal X 12 ∧ Classification.OneDeepPatch.internal X 12≤7)) || decide (Good X)) := by
  rw [Bool.eq_iff_iff]
  simp only [goodFast, Good, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true,
    balancedFast_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  tauto

private def runCached (base : Space Tile Tile) (a : Node) : Bool :=
  Classification.OneDeepPatch.Fast.runDense (restricted base a) goodFast 12

private theorem runCached_eq (a : Node) : runCached (Classification.OneDeepPatch.space 12) a = run a := by
  have mono {X Y : Finset Tile} (_ : Y⊆X)
      (_ : (restricted (Classification.OneDeepPatch.space 12) a).allowed X = true) :
      (restricted (Classification.OneDeepPatch.space 12) a).allowed Y = true := rfl
  unfold runCached
  rw [Classification.OneDeepPatch.Fast.runDense_eq _ _ 12 mono (by omega)]
  simp only [Classification.OneDeepPatch.Fast.runClosedCached_eq, run, goodFast_eq, Bool.or_assoc]
  rfl

/-- Check the original search for the listed choices of the first boundary face. -/
@[no_expose] def checkRows (rows : List Node) : Bool :=
  let base := Classification.OneDeepPatch.space 12
  rows.all (runCached base)

theorem checkRows_sound (rows : List Node) (pass : checkRows rows = true) (a : Node)
    (mem : a ∈ rows) : run a = true := by
  rw [← runCached_eq]
  exact List.all_eq_true.mp pass a mem

end DiskCovering.N28.Lower.B15.K12.Windows.TwelveWindows
