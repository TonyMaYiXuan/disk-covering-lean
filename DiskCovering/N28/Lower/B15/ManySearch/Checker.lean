module

public import DiskCovering.N28.Lower.B15.ManyShapes
meta import DiskCovering.N28.Lower.B15.ManyShapes
import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck

public import DiskCovering.N28.Lower.Classification.PatchDense
meta import DiskCovering.N28.Lower.Classification.PatchDense

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ManySearch
open Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open B16.LowDegree.UnmarkedRing Classification.OneDeepPatch
open DiskCovering.N28.Lower.B15.ManyChart (Node Tile)
open DiskCovering.N28.Lower.B15.ManyShapes
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open scoped BigOperators

def region (k : Nat) [NeZero k] (a b : Node) : Space Tile Tile := { DiskCovering.N28.Lower.B15.ManyChart.space k with
  faces := (DiskCovering.N28.Lower.B15.ManyChart.space k).faces.filter fun f=>decide
    ((¬(0∈f ∧ 1∈f) ∨ f=({0,1,a}:Tile)) ∧ (¬(1∈f ∧ 2∈f) ∨ f=({1,2,b}:Tile))) }
/-- Store each original site's incident neighbors once. In particular the
three-cycle filter only visits common neighbors of the two true endpoints. -/
abbrev Links:=Vector (Finset Node) 13
def links (X : Finset Tile):Links:=Vector.ofFn fun i=>((X.filter (fun t=>i∈t)).biUnion id).erase i
def atNode (v : Links) (i : Node):Finset Node:=v[i.val]'i.isLt
theorem atNode_eq (X : Finset Tile) (i : Node) :
    atNode (links X) i=Finset.univ.filter (Classification.OneDeepPatch.adjacent X i):=by
  ext j
  simp only [atNode,links,Vector.getElem_ofFn,Finset.mem_erase,Finset.mem_biUnion,
    Finset.mem_filter,Finset.mem_univ,true_and,Classification.OneDeepPatch.adjacent,id_eq]
  constructor
  · rintro ⟨ne,t,⟨ht,hi⟩,hj⟩
    exact ⟨ne.symm,t,ht,hi,hj⟩
  · rintro ⟨ne,t,ht,hi,hj⟩
    exact ⟨ne.symm,t,⟨ht,hi⟩,hj⟩

def rank (k : Nat) (v : Links) := (deepList k).all (fun i=>decide (4≤(atNode v i).card))
def complete (X : Finset Tile) (v : Links):Bool:=(List.finRange 13).all (fun i=>
  decide (∀ j∈atNode v i,i<j → ∀l∈atNode v i∩atNode v j,j<l → ({i,j,l}:Tile)∈X))
theorem original_cliques (X : Finset Tile) (all : ∀ i j l : Node,Classification.OneDeepPatch.adjacent X i j →
    Classification.OneDeepPatch.adjacent X j l → Classification.OneDeepPatch.adjacent X l i → ({i,j,l}:Tile)∈X) : complete X (links X)=true:=by
  apply List.all_eq_true.mpr
  intro i _
  apply decide_eq_true
  intro j hj _ l hl _
  obtain ⟨li,lj⟩:=Finset.mem_inter.mp hl
  rw [atNode_eq] at hj li lj
  have ij:=(Finset.mem_filter.mp hj).2
  have jl:=(Finset.mem_filter.mp lj).2
  obtain ⟨il,t,ht,hi,hl'⟩:=(Finset.mem_filter.mp li).2
  exact all i j l ij jl ⟨il.symm,t,ht,hl',hi⟩

def found (k : Nat) (X : Finset Tile) := (candidates k X).any (fun M=>decide (fit k X M))
def finish (k : Nat) [NeZero k] (s : Space Tile Tile) (X : Finset Tile) :=
  let v:=links X
  !rank k v || !complete X v || found k X || !s.closed X
def run (k : Nat) [NeZero k] (a b : Node) :=
  let s:=region k a b
  let p:=Classification.OneDeepPatch.Fast.build s
  Classification.OneDeepPatch.Fast.run s p (finish k s) (24-k) ∅ ⟨p.waiting,p.free⟩

private def restricted (base : Space Tile Tile) (a b : Node) : Space Tile Tile :=
  { base with
    faces := base.faces.filter (fun f => decide
      ((¬(0∈f ∧ 1∈f) ∨ f=({0,1,a}:Tile)) ∧ (¬(1∈f ∧ 2∈f) ∨ f=({1,2,b}:Tile)))) }

private def completeCached (X : Finset Tile) (v : Links) : Bool :=
  (List.finRange 13).all fun i =>
    (atNode v i).checkAll fun j => !decide (i<j) ||
      (atNode v i ∩ atNode v j).checkAll (fun l => !decide (j<l) || decide (({i,j,l}:Tile)∈X))

private theorem completeCached_eq (X : Finset Tile) (v : Links) : completeCached X v = complete X v := by
  rw [Bool.eq_iff_iff]
  simp only [completeCached, complete, List.all_eq_true, decide_eq_true_eq, Finset.checkAll_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ← imp_iff_not_or]

private def foundCached (k : Nat) (ds : List Shape) (X : Finset Tile) : Bool :=
  (candidates k X).any (fun M => decide (M.shape∈ds ∧
    safe k M X=true ∧ (M.shape.kind=.pair ∧ k=11 ∧ M.shape.u=6 ∧ M.shape.s=5 →
      0<M.shape.link ∧ safe k {M with shape:=stripLink M.shape} X=true)))

private theorem foundCached_eq (k : Nat) (X : Finset Tile) :
    foundCached k (descriptors k) X = found k X := rfl

private def runCached (k : Nat) (ds : List Shape) (base : Space Tile Tile) (a b : Node) :=
  Classification.OneDeepPatch.Fast.runDense (restricted base a b) (fun X =>
    let v := links X
    !rank k v || !completeCached X v || foundCached k ds X) (24-k)

private theorem runCached_eq (k : Nat) [NeZero k] (a b : Node) :
    runCached k (descriptors k) (DiskCovering.N28.Lower.B15.ManyChart.space k) a b = run k a b := by
  have mono {X Y : Finset Tile} (_ : Y⊆X)
      (_ : (restricted (DiskCovering.N28.Lower.B15.ManyChart.space k) a b).allowed X = true) :
      (restricted (DiskCovering.N28.Lower.B15.ManyChart.space k) a b).allowed Y = true := rfl
  unfold runCached run
  rw [Classification.OneDeepPatch.Fast.runDense_eq _ _ (24-k) mono (fun _ => rfl)]
  simp only [Classification.OneDeepPatch.Fast.runClosedCached_eq, completeCached_eq, foundCached_eq]
  unfold finish
  change Classification.OneDeepPatch.Fast.run (region k a b) (Classification.OneDeepPatch.Fast.build (region k a b)) _ _ _ _ = _
  congr 1
  funext X
  exact Bool.or_comm _ _

private def secondChoices (start stop : Nat) : List Node :=
  (List.finRange 13).filter (fun b => decide (start ≤ b.val ∧ b.val < stop))

/-- Check the original rectangular batch of first and second boundary faces. -/
@[no_expose] def checkBatch (k : Nat) [NeZero k] (first : List Node) (start stop : Nat) : Bool :=
  let base := DiskCovering.N28.Lower.B15.ManyChart.space k
  let ds := descriptors k
  let second := secondChoices start stop
  first.all (fun a => second.all (runCached k ds base a))

theorem checkBatch_sound (k : Nat) [NeZero k] (first : List Node) (start stop : Nat)
    (pass : checkBatch k first start stop = true) (a b : Node) (ha : a ∈ first)
    (hb : start ≤ b.val ∧ b.val < stop) : run k a b = true :=
  (runCached_eq k a b).symm.trans (List.all_eq_true.mp (List.all_eq_true.mp pass a ha) b
    (List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hb⟩))

/-- Check a share of the same rectangular batch, partitioned by search prefixes. -/
@[no_expose] def checkSlice (k : Nat) [NeZero k] (first : List Node)
    (start stop depth parts key : Nat) : Bool :=
  let base := DiskCovering.N28.Lower.B15.ManyChart.space k
  let ds := descriptors k
  (first.all fun a => (secondChoices start stop).all fun b =>
    Classification.OneDeepPatch.Fast.runDenseSlice (restricted base a b) (fun X =>
      let v := links X
      !rank k v || !completeCached X v || foundCached k ds X) (24-k) depth parts key)

theorem checkBatch_partition (k : Nat) [NeZero k] (first : List Node)
    (start stop depth parts : Nat) (positive : 0 < parts)
    (passes : ∀ key < parts, checkSlice k first start stop depth parts key = true) :
    checkBatch k first start stop = true := by
  simp only [checkBatch, List.all_eq_true]
  intro a ha b hb
  unfold runCached
  apply (Classification.OneDeepPatch.Fast.runDense_partition _ _ _ _ _ positive).mp
  intro key hk
  exact List.all_eq_true.mp (List.all_eq_true.mp (passes key hk) a ha) b hb

/-- The two fixed boundary edges are listed and have rim capacity. -/
theorem edgesTen : ({0,1}:Tile) ∈ (DiskCovering.N28.Lower.B15.ManyChart.space 10).edges ∧
    (DiskCovering.N28.Lower.B15.ManyChart.space 10).rim {0,1} = true ∧ ({1,2}:Tile) ∈ (DiskCovering.N28.Lower.B15.ManyChart.space 10).edges ∧
    (DiskCovering.N28.Lower.B15.ManyChart.space 10).rim {1,2} = true := by native_decide

theorem edgesEleven : ({0,1}:Tile) ∈ (DiskCovering.N28.Lower.B15.ManyChart.space 11).edges ∧
    (DiskCovering.N28.Lower.B15.ManyChart.space 11).rim {0,1} = true ∧ ({1,2}:Tile) ∈ (DiskCovering.N28.Lower.B15.ManyChart.space 11).edges ∧
    (DiskCovering.N28.Lower.B15.ManyChart.space 11).rim {1,2} = true := by native_decide

theorem checkSlice_refine (k : Nat) [NeZero k] (first : List Node)
    (start stop depth parts key : Nat) (keyLt : key < parts)
    (lower : checkSlice k first start stop depth (parts * 2) key = true)
    (upper : checkSlice k first start stop depth (parts * 2) (key + parts) = true) :
    checkSlice k first start stop depth parts key = true := by
  simp only [checkSlice, List.all_eq_true] at lower upper ⊢
  intro a ha b hb
  exact (Classification.OneDeepPatch.Fast.runDenseSlice_refine _ _ _ _ _ _ keyLt).mp ⟨lower a ha b hb, upper a ha b hb⟩

private def deepMask (k : Nat) : Nat :=
  (deepList k).foldl (fun m i => m ||| (1 <<< i.val)) 0

private theorem foldl_or_testBit (l : List Node) (m : Nat) (v : Node) :
    (l.foldl (fun acc i => acc ||| (1 <<< i.val)) m).testBit v.val =
      (m.testBit v.val || decide (v ∈ l)) := by
  induction l generalizing m with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.mem_cons]
    have hbit : (1 <<< a.val).testBit v.val = decide (v = a) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Bool.eq_iff_iff]
      simp [Fin.ext_iff, eq_comm]
    rw [hbit, Bool.or_assoc]
    congr 1

private theorem deepMask_testBit (k : Nat) (v : Node) :
    (deepMask k).testBit v.val = decide (v ∈ deepList k) := by
  rw [deepMask, foldl_or_testBit, Nat.zero_testBit, Bool.false_or]

private theorem complete_iff (X : Finset Tile) :
    complete X (links X) = true ↔
      ∀ i j l : Node, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
        (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
        (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Tile) ∈ X := by
  constructor
  · intro h i j l ij jl li
    have ord {a b c : Node} (hab : a < b) (hbc : b < c)
        (ab : a ≠ b ∧ ∃ t ∈ X, a ∈ t ∧ b ∈ t)
        (ac : a ≠ c ∧ ∃ t ∈ X, a ∈ t ∧ c ∈ t)
        (bc : b ≠ c ∧ ∃ t ∈ X, b ∈ t ∧ c ∈ t) : ({a, b, c} : Tile) ∈ X := by
      have ha := of_decide_eq_true (List.all_eq_true.mp h a (List.mem_finRange a))
      have hb : b ∈ atNode (links X) a := by rw [atNode_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, ab⟩
      have hc : c ∈ atNode (links X) a ∩ atNode (links X) b := by
        rw [Finset.mem_inter, atNode_eq, atNode_eq, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, ac⟩, ⟨Finset.mem_univ _, bc⟩⟩
      exact ha b hb hab c hc hbc
    have sym {a b : Node} (h : a ≠ b ∧ ∃ t ∈ X, a ∈ t ∧ b ∈ t) :
        b ≠ a ∧ ∃ t ∈ X, b ∈ t ∧ a ∈ t :=
      ⟨h.1.symm, let ⟨t, ht, ha, hb⟩ := h.2; ⟨t, ht, hb, ha⟩⟩
    rcases lt_or_gt_of_ne ij.1 with hij | hji <;>
      rcases lt_or_gt_of_ne jl.1 with hjl | hlj <;>
      rcases lt_or_gt_of_ne li.1.symm with hil | hli
    · exact ord hij hjl ij (sym li) jl
    · exact absurd (lt_trans hij (lt_trans hjl hli)) (lt_irrefl i)
    · rw [(congrArg (insert i) (Finset.pair_comm j l) : ({i, j, l} : Tile) = {i, l, j})]
      exact ord hil hlj (sym li) ij (sym jl)
    · rw [((congrArg (insert i) (Finset.pair_comm j l)).trans (Finset.insert_comm i l {j}) :
          ({i, j, l} : Tile) = {l, i, j})]
      exact ord hli hij li (sym jl) ij
    · rw [(Finset.insert_comm i j {l} : ({i, j, l} : Tile) = {j, i, l})]
      exact ord hji hil (sym ij) jl (sym li)
    · rw [((Finset.insert_comm i j {l}).trans (congrArg (insert j) (Finset.pair_comm i l)) :
          ({i, j, l} : Tile) = {j, l, i})]
      exact ord hjl hli jl (sym ij) li
    · exact absurd (lt_trans hji (lt_trans hil hlj)) (lt_irrefl j)
    · rw [((congrArg (insert i) (Finset.pair_comm j l)).trans
          ((Finset.insert_comm i l {j}).trans (congrArg (insert l) (Finset.pair_comm i j))) :
          ({i, j, l} : Tile) = {l, j, i})]
      exact ord hlj hji (sym jl) li (sym ij)
  · intro h
    exact original_cliques X (fun i j l ij jl li => h i j l ij jl li)

private theorem many13_cond_iff (k : Nat) (X : Finset Tile) :
    (rank k (links X) && completeCached X (links X)) = true ↔
      ((∀ v : Fin 13, (deepMask k).testBit v.val = true →
          4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card) ∧
        (∀ i j l : Fin 13, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
          (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
          (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Classification.OneDeepPatch.Fast.Tile 13) ∈ X)) := by
  have hrank : rank k (links X) = true ↔
      ∀ v : Fin 13, (deepMask k).testBit v.val = true →
        4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card := by
    rw [rank, List.all_eq_true]
    constructor
    · intro h v hv
      rw [deepMask_testBit, decide_eq_true_eq] at hv
      have hcard := of_decide_eq_true (h v hv)
      rw [atNode_eq] at hcard
      exact hcard
    · intro h v hv
      apply decide_eq_true
      rw [atNode_eq]
      exact h v (by rw [deepMask_testBit, decide_eq_true_eq]; exact hv)
  have hcomp : completeCached X (links X) = true ↔
      ∀ i j l : Fin 13, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
        (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
        (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Classification.OneDeepPatch.Fast.Tile 13) ∈ X := by
    rw [completeCached_eq]
    exact complete_iff X
  rw [Bool.and_eq_true, hrank, hcomp]

private theorem runDense_eq_many13 (k : Nat) (ds : List Shape) (base : Space Tile Tile)
    (hallow : ∀ X, base.allowed X = true) (a b : Node) :
    Classification.OneDeepPatch.Fast.runDense (restricted base a b)
        (fun X => let v := links X; !rank k v || !completeCached X v || foundCached k ds X) (24 - k) =
      Classification.OneDeepPatch.Fast.runDenseMany13 (restricted base a b) (deepMask k) (foundCached k ds)
        (fun X => let v := links X; !rank k v || !completeCached X v || foundCached k ds X) (24 - k) := by
  symm
  apply Classification.OneDeepPatch.Fast.runDenseMany13_eq (restricted base a b) (deepMask k) (foundCached k ds)
    (fun X => let v := links X; !rank k v || !completeCached X v || foundCached k ds X)
    (24 - k) (fun _ => hallow _)
  intro X
  have h1 : (let v := links X; !rank k v || !completeCached X v || foundCached k ds X) =
      (!(rank k (links X) && completeCached X (links X)) || foundCached k ds X) := by
    dsimp only
    cases rank k (links X) <;> cases completeCached X (links X) <;> rfl
  have h2 : (rank k (links X) && completeCached X (links X)) =
      decide ((∀ v : Fin 13, (deepMask k).testBit v.val = true →
          4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card) ∧
        (∀ i j l : Fin 13, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
          (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
          (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Classification.OneDeepPatch.Fast.Tile 13) ∈ X)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact many13_cond_iff k X
  rw [h1, h2]

private theorem runDenseSlice_eq_many13 (k : Nat) (ds : List Shape) (base : Space Tile Tile)
    (hallow : ∀ X, base.allowed X = true) (a b : Node) (depth parts key : Nat) :
    Classification.OneDeepPatch.Fast.runDenseSlice (restricted base a b)
        (fun X => let v := links X; !rank k v || !completeCached X v || foundCached k ds X)
        (24 - k) depth parts key =
      Classification.OneDeepPatch.Fast.runDenseSliceMany13 (restricted base a b) (deepMask k) (foundCached k ds)
        (fun X => let v := links X; !rank k v || !completeCached X v || foundCached k ds X)
        (24 - k) depth parts key := by
  symm
  apply Classification.OneDeepPatch.Fast.runDenseSliceMany13_eq (restricted base a b) (deepMask k) (foundCached k ds)
    (fun X => let v := links X; !rank k v || !completeCached X v || foundCached k ds X)
    (24 - k) depth parts key (fun _ => hallow _)
  intro X
  have h1 : (let v := links X; !rank k v || !completeCached X v || foundCached k ds X) =
      (!(rank k (links X) && completeCached X (links X)) || foundCached k ds X) := by
    dsimp only
    cases rank k (links X) <;> cases completeCached X (links X) <;> rfl
  have h2 : (rank k (links X) && completeCached X (links X)) =
      decide ((∀ v : Fin 13, (deepMask k).testBit v.val = true →
          4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card) ∧
        (∀ i j l : Fin 13, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
          (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
          (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Classification.OneDeepPatch.Fast.Tile 13) ∈ X)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact many13_cond_iff k X
  rw [h1, h2]

/-- Evaluate `checkBatch` using compiled pure-`Init` `Many13` degree and clique filtering. -/
@[no_expose] def checkBatchFast (k : Nat) [NeZero k] (first : List Node)
    (start stop : Nat) : Bool :=
  let base := DiskCovering.N28.Lower.B15.ManyChart.space k
  let ds := descriptors k
  let dm := deepMask k
  let second := secondChoices start stop
  first.all (fun a => second.all (fun b =>
    Classification.OneDeepPatch.Fast.runDenseMany13 (restricted base a b) dm (foundCached k ds)
      (fun X => let v := links X; !rank k v || !completeCached X v || foundCached k ds X) (24 - k)))

@[csimp] theorem checkBatch_eq_fast : @checkBatch = @checkBatchFast := by
  funext k _ first start stop
  unfold checkBatch checkBatchFast runCached
  dsimp only
  congr 1; funext a; congr 1; funext b
  exact runDense_eq_many13 k (descriptors k) (DiskCovering.N28.Lower.B15.ManyChart.space k) (fun _ => rfl) a b

/-- Evaluate `checkSlice` using compiled pure-`Init` `Many13` degree and clique filtering. -/
@[no_expose] def checkSliceFast (k : Nat) [NeZero k] (first : List Node)
    (start stop depth parts key : Nat) : Bool :=
  let base := DiskCovering.N28.Lower.B15.ManyChart.space k
  let ds := descriptors k
  let dm := deepMask k
  (first.all fun a => (secondChoices start stop).all fun b =>
    Classification.OneDeepPatch.Fast.runDenseSliceMany13 (restricted base a b) dm (foundCached k ds)
      (fun X => let v := links X; !rank k v || !completeCached X v || foundCached k ds X)
      (24 - k) depth parts key)

@[csimp] theorem checkSlice_eq_fast : @checkSlice = @checkSliceFast := by
  funext k _ first start stop depth parts key
  unfold checkSlice checkSliceFast
  dsimp only
  congr 1; funext a; congr 1; funext b
  exact runDenseSlice_eq_many13 k (descriptors k) (DiskCovering.N28.Lower.B15.ManyChart.space k) (fun _ => rfl) a b depth parts key

end DiskCovering.N28.Lower.B15.ManySearch
