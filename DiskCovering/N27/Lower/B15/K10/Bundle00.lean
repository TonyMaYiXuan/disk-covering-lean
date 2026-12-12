module

public import DiskCovering.N27.Lower.B15.K10.LeftMaskChecks
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

section
/-! Sound restrictions for the left-deep neighbors of one actual ten-shell graph. -/
namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks
open Exact.Certificate.TwoDeepGraph

/-- A shell edge has exactly its prescribed number of incident triangles. All shell-only
thirds have already been counted. Two missing triangles force both deep labels. -/
def edgeBits (shell : Fin 10 → Fin 10 → Bool) (a b : Fin 10) : ℕ :=
  if shell a b then
    let count := (thirds shell a b).card
    if count = target a b then (rows a b).2.1
    else if count + 1 < target a b then (rows a b).1 else All
  else All

theorem edge_bits_actual (d : Data 10) (hi : IncidenceValid d) (x : Fin 1024)
    (hx : d.left = mask x) (a b : Fin 10) : (edgeBits d.shell a b).testBit x.val = true := by
  by_cases he : d.shell a b = true
  · have hcount := hi.2.2.2.1 a b he
    change (thirds d.shell a b).card + bit (d.left a && d.left b) +
      bit (d.right a && d.right b) = target a b at hcount
    rw [hx] at hcount
    have hr := bit_le_one (d.right a && d.right b)
    have hpair := binding a b x
    simp only [edgeBits, he, ite_true]
    split
    · rename_i hs
      rw [hpair.2.1]
      cases hb : (mask x a && mask x b)
      · rfl
      · rw [hb] at hcount
        simp only [bit, ite_true] at hcount
        omega
    · split
      · rename_i hs
        rw [hpair.1]
        apply (bit_eq_one_iff _).mp
        have hl := bit_le_one (mask x a && mask x b)
        omega
      · exact all_bits x
  · simpa only [edgeBits, Bool.eq_false_iff.mpr he, Bool.false_eq_true, ite_false] using all_bits x

def intersect (items : List ℕ) : ℕ := items.foldr (· &&& ·) All

theorem intersect_accepts (items : List ℕ) (x : Fin 1024)
    (h : ∀ v ∈ items, v.testBit x.val = true) : (intersect items).testBit x.val = true := by
  induction items with
  | nil => exact all_bits x
  | cons a items ih =>
      change (a &&& intersect items).testBit x.val = true
      rw [Nat.testBit_and, h a List.mem_cons_self]
      exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- The explicit pair list avoids recomputing a geometric graph on every possible left mask. -/
def shellPairs : List (Fin 10 × Fin 10) :=
  (List.finRange 10).flatMap (fun a =>
    ((List.finRange 10).filter fun b => decide (a < b)).map (fun b => (a,b)))

def edgeIntersection (shell : Fin 10 → Fin 10 → Bool) : ℕ :=
  intersect (shellPairs.map (fun p => edgeBits shell p.1 p.2))

theorem edge_intersection_actual (d : Data 10) (hi : IncidenceValid d) (x : Fin 1024)
    (hx : d.left = mask x) : (edgeIntersection d.shell).testBit x.val = true := by
  apply intersect_accepts
  intro z hz
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
  exact edge_bits_actual d hi x hx p.1 p.2

end DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks
end

section
/-! Shared completion rows for the labeled decagon, independent of words or physical prices. -/
namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCore
open Exact.Certificate.TwoDeepGraph

structure CoreRow where
  key : Nat
  count : Nat
  packed : Nat
  edgeWords : List Nat
  deriving DecidableEq, Repr

def indexOf (a b : Fin 10) : Fin 100 := ⟨10*a.val+b.val, by omega⟩
def coords (z : Fin 100) : Fin 10 × Fin 10 :=
  (⟨z.val/10,by omega⟩, ⟨z.val%10,by omega⟩)
def shellKey (s : Fin 10 → Fin 10 → Bool) : Nat :=
  maskValue (fun z : Fin 100 => s (coords z).1 (coords z).2)
def CoreRow.shell (r : CoreRow) (a b : Fin 10) : Bool := r.key.testBit (indexOf a b).val

def CoreRow.item (r : CoreRow) (i : Fin r.count) : Fin 1024 × Fin 1024 × Bool :=
  let v := r.packed >>> (21*i.val)
  (⟨v % 1024, Nat.mod_lt _ (by decide)⟩,
   ⟨(v >>> 10) % 1024, Nat.mod_lt _ (by decide)⟩, v.testBit 20)

def CoreRow.graph (r : CoreRow) (i : Fin r.count) : Data 10 :=
  let z := r.item i
  ⟨r.shell, mask z.1, mask z.2.1, z.2.2⟩

def shapeMask (shell : Fin 10 → Fin 10 → Bool) : Nat :=
  DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks.edgeIntersection shell &&&
    DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks.intersect (DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks.shellPairs.map (fun p =>
      if shell p.1 p.2 then (DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks.rows p.1 p.2).2.2 else DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks.All))

def CoreRow.has (r : CoreRow) (x y : Fin 1024) (joined : Bool) : Bool :=
  (List.finRange r.count).any (fun i => decide (r.item i = (x,y,joined)))

@[noinline] def CoreRow.centralCheck (r : CoreRow) : Bool :=
  let shell := Exact.Certificate.FiniteTable.materialize r.shell
  let possible := shapeMask shell.get
  (List.finRange 1024).all fun x =>
    if possible.testBit x.val then
      let left := Vector.ofFn (mask x)
      let right := Vector.ofFn (recoverRight shell.get left.get)
      let y := encodeMask (by decide : 10 ≤ 12) right.get
      if possible.testBit y.val then
        decide (∀ joined : Bool,
          let d : Data 10 := ⟨shell.get,left.get,right.get,joined⟩
          IncidenceValid d → 4 ≤ leftDegree d → 4 ≤ rightDegree d → r.has x y joined = true)
      else true
    else true

def CoreRow.full (r : CoreRow) : Nat := 2^r.count - 1

def CoreRow.edge (r : CoreRow) (a b : Fin 12) : Nat :=
  (r.edgeWords.getD a.val 0 >>> (b.val*r.count)) % (2^r.count)

def CoreRow.maskCheck (r : CoreRow) : Bool :=
  (List.finRange r.count).all fun i => decide (
    r.full.testBit i.val = true ∧
    ∀ a b, (r.edge a b).testBit i.val = (r.graph i).adj a b)

def CoreRow.check (r : CoreRow) : Bool := r.centralCheck && r.maskCheck

end DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCore
end

section
/-! The original two-deep incidences recover the second star at fixed shell and first star. -/
namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCore
open Exact.Certificate.TwoDeepGraph

theorem shell_of_key (r : CoreRow) (s : Fin 10 → Fin 10 → Bool) (h : r.key = shellKey s) :
    r.shell = s := by
  have pair : ∀ a b : Fin 10, coords (indexOf a b) = (a,b) := by decide
  funext a b
  simp only [CoreRow.shell,h,shellKey,maskValue_testBit,pair]

private theorem noSplit (s : Fin 10 → Fin 10 → Bool) (z : Fin 10 → Bool)
    (h : Unsplit s z) (a b : Fin 10) (hab : s a b = true) :
    DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks.NoSplitAt (a,b) z := by
  rintro ⟨⟨c,hac,hcb,hc⟩,⟨d,hd,hdz⟩⟩
  apply h a b c d ?_ hab ⟨hc,hdz⟩
  rcases hd with ha | hb
  · exact Or.inr (Or.inr (Or.inr ⟨ha,hac,hcb⟩))
  · exact Or.inl ⟨hac,hcb,hb⟩

private theorem shape_accepts (d : Data 10) (hi : IncidenceValid d) (hu : Unsplit d.shell d.left)
    (x : Fin 1024) (hx : d.left = mask x) : (shapeMask d.shell).testBit x.val = true := by
  rw [shapeMask,Nat.testBit_and]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks.edge_intersection_actual d hi x hx, ?_⟩
  apply DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks.intersect_accepts
  intro v hv
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hv
  by_cases hp : d.shell p.1 p.2 = true
  · rw [ite_eq_left hp, (DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks.binding _ _ x).2.2]
    apply decide_eq_true
    rw [← hx]
    exact noSplit _ _ hu _ _ hp
  · rw [ite_eq_right hp]
    exact DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks.all_bits x

private theorem incidence_swap (d : Data 10) (hi : IncidenceValid d) : IncidenceValid d.swap := by
  obtain ⟨diag,symm,rim,edges,left,right,joined⟩ := hi
  refine ⟨diag,symm,rim,?_,right,left,?_⟩
  · intro a b hab
    simpa only [Exact.Certificate.TwoDeepGraph.Data.swap,shellCount,Nat.add_right_comm] using edges a b hab
  · intro hj
    simpa only [Exact.Certificate.TwoDeepGraph.Data.swap,joinedCount,and_comm] using joined hj

theorem CoreRow.complete (r : CoreRow) (checked : r.check = true) (d : Data 10)
    (hs : d.shell = r.shell) (hg : Structural d) : ∃ i : Fin r.count, r.graph i = d := by
  let x := encodeMask (by decide : 10 ≤ 12) d.left
  let y := encodeMask (by decide : 10 ≤ 12) d.right
  have hx : mask x = d.left := mask_encode (by decide) d.left
  have hy : mask y = d.right := mask_encode (by decide) d.right
  have ax := shape_accepts d hg.1 hg.2.2.1 x hx.symm
  have ay := shape_accepts d.swap (incidence_swap d hg.1) hg.2.2.2.1 y hy.symm
  change (shapeMask d.shell).testBit y.val = true at ay
  have hr := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 x (List.mem_finRange x)
  change (if (shapeMask (Exact.Certificate.FiniteTable.materialize r.shell).get).testBit x.val then
    let left := Vector.ofFn (mask x)
    let right := Vector.ofFn (recoverRight (Exact.Certificate.FiniteTable.materialize r.shell).get left.get)
    let code := encodeMask (by decide : 10 ≤ 12) right.get
    if (shapeMask (Exact.Certificate.FiniteTable.materialize r.shell).get).testBit code.val then
      decide (∀ joined : Bool,
        let z : Data 10 := ⟨(Exact.Certificate.FiniteTable.materialize r.shell).get,left.get,right.get,joined⟩
        IncidenceValid z → 4 ≤ leftDegree z → 4 ≤ rightDegree z → r.has x code joined = true)
    else true else true) = true at hr
  simp only [Exact.Certificate.FiniteTable.materialize_get,Exact.Certificate.FiniteTable.vector_get_ofFn,hx,← hs,
    recoverRight_exact hg.1] at hr
  change (if (shapeMask d.shell).testBit x.val then
    if (shapeMask d.shell).testBit y.val then decide (∀ j : Bool,
      let z : Data 10 := ⟨d.shell,d.left,d.right,j⟩
      IncidenceValid z → 4 ≤ leftDegree z → 4 ≤ rightDegree z → r.has x y j = true)
    else true else true) = true at hr
  rw [ite_eq_left ax,ite_eq_left ay] at hr
  have got := (of_decide_eq_true hr) d.joined hg.1 hg.2.2.2.2.1 hg.2.2.2.2.2
  obtain ⟨i,_,hp⟩ := List.any_eq_true.mp got
  have hp' : r.item i = (x,y,d.joined) := of_decide_eq_true hp
  refine ⟨i,?_⟩
  simp only [CoreRow.graph,hp',hx,hy,← hs]

end DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCore
end
