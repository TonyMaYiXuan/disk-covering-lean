module

public import DiskCovering.N29.Lower.B17.K10.WordPatchBank
public import DiskCovering.N29.Lower.B17.VariableLedger
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric
open Geometry.Basic (length sqNorm vsub)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondMetric B17Unit22.VariableRadius B17Unit22.ChordWalk B17Unit22.SwitchMatrix
open scoped Classical

abbrev Node:=B17Unit22.VariableRadius.Station
structure Hop where
  target : Node
  path : List Nat
  cap : ℚ
  carry : Int
  price : ℚ
  anchor : Bool
  deriving Inhabited
structure Recipe where
  sites : List Node
  path : List Hop
  deriving Inhabited

def use (a : Node) (b : Hop) : B17Unit22.VariableRadius.Edge:=⟨a,b.target,b.path,b.cap,b.carry,b.price⟩
def arcs (R : Recipe) := R.sites.zip R.path

def hand (x : Node) := decide (x.grade=0 ∧ x.reference=x.key ∧ x.key<17 ∧ x.allowance=0)
def outer (g : List DiskCovering.Exact.Root.IntegerDifferenceClosure.Edge) (a : Node) (b : Hop) :=
  hand a && hand b.target && g.any (fun e=>decide (e.source=a.key ∧ e.target=b.target.key ∧ (e.weight:ℚ)≤1000000000*b.price))

def check (w : Central.Classification.SeventeenCentral.SourceRods.Word) (book : List B17Unit22.VariableRadius.Ledger.Tariff) (R : Recipe) :=
  let G:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w
  let g:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank
  decide (R.sites.Perm (R.path.map Hop.target) ∧ R.sites.length=R.path.length ∧ (R.path.map Hop.price).sum<0) &&
    (arcs R).all (fun (a,b)=>if b.anchor then outer g a b else B17Unit22.VariableRadius.Ledger.edge book G (use a b))

noncomputable section
attribute [local irreducible] DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network in
set_option maxRecDepth 1600 in
structure Realization (w : Central.Classification.SeventeenCentral.SourceRods.Word) where
  graph : B17Unit22.VariableRadius.Original (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w)
  fee : ∀ e : DiskCovering.Exact.Root.IntegerDifferenceClosure.Edge, e∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank →
    1000000000*graph.phase e.target-1000000000*graph.phase e.source≤(e.weight:ℝ)

theorem realized {p : Nat→Point} {g : Fin 17→ℝ} {r : ℝ} {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    (winds : PhysicalGaps p g) (hr : 0≤r) (cap : r≤(upperBound:ℝ)) (disk : ∀ i,sqNorm (p i)≤1)
    (bound : ∀ e∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w),length (vsub (p e.1) (p e.2))≤r) : Nonempty (Realization w):=by
  obtain ⟨u,L⟩:=lift_of_gaps winds
  let M : B17Unit22.VariableRadius.Original (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w):=⟨p,u,L,fun e m=>(bound e (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.mem_rods.mp m)).trans cap⟩
  exact ⟨⟨M,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network_bound w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.verified L hr cap disk bound⟩⟩

private theorem anchor_angle {w : Central.Classification.SeventeenCentral.SourceRods.Word} (M : Realization w) {x : Node} (ok : hand x=true) :
    B17Unit22.VariableRadius.angle M.graph x=M.graph.phase x.key:=by
  obtain ⟨grade,ref,lt,fee⟩:=of_decide_eq_true ok
  have pin : B17Unit22.VariableRadius.anchorTest (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w) x=true:=by simp [B17Unit22.VariableRadius.anchorTest,grade,ref,fee,Nat.mod_eq_of_lt lt]
  have angle:=(B17Unit22.VariableRadius.angle_spec M.graph x pin).2
  rw [ref,fee] at angle
  have z : |B17Unit22.VariableRadius.angle M.graph x-M.graph.phase x.key|≤0:=by simpa using angle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp z)

private theorem step {w : Central.Classification.SeventeenCentral.SourceRods.Word} (M : Realization w) (book : List B17Unit22.VariableRadius.Ledger.Tariff)
    (valid : book.all B17Unit22.VariableRadius.Ledger.good=true) (a : Node) (b : Hop)
    (ok : (if b.anchor then outer (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank) a b else
      B17Unit22.VariableRadius.Ledger.edge book (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w) (use a b))=true) :
    B17Unit22.VariableRadius.angle M.graph b.target-B17Unit22.VariableRadius.angle M.graph a≤(b.price:ℝ):=by
  by_cases yes:b.anchor=true
  · rw [ite_eq_left yes] at ok
    obtain ⟨hands,mem⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp hands
    obtain ⟨e,hit,addr⟩:=List.any_eq_true.mp mem
    obtain ⟨src,dst,fee⟩:=of_decide_eq_true addr
    have obs:=M.fee e hit
    rw [src,dst] at obs
    rw [anchor_angle M r,anchor_angle M l]
    have actual:(e.weight:ℝ)≤1000000000*(b.price:ℝ):=by exact_mod_cast fee
    linarith only [obs,actual]
  · rw [ite_eq_right yes] at ok
    exact B17Unit22.VariableRadius.edge_sound M.graph _ (B17Unit22.VariableRadius.Ledger.edge_sound valid ok)

theorem excluded {w : Central.Classification.SeventeenCentral.SourceRods.Word} (M : Realization w) (book : List B17Unit22.VariableRadius.Ledger.Tariff)
    (valid : book.all B17Unit22.VariableRadius.Ledger.good=true) (R : Recipe) (ok : check w book R=true) : False:=by
  obtain ⟨terms,all⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨perm,size,negative⟩:=of_decide_eq_true terms
  have sumBound (xs : List Node) (ys : List Hop) (same : xs.length=ys.length)
      (pay : ∀ v∈xs.zip ys,B17Unit22.VariableRadius.angle M.graph v.2.target-B17Unit22.VariableRadius.angle M.graph v.1≤(v.2.price:ℝ)) :
      ((ys.map Hop.target).map (B17Unit22.VariableRadius.angle M.graph)).sum≤(xs.map (B17Unit22.VariableRadius.angle M.graph)).sum+((ys.map Hop.price).sum:ℚ):=by
    induction xs generalizing ys with
    | nil=>cases ys <;> simp_all
    | cons x xs ih=>
      cases ys with
      | nil=>simp at same
      | cons y ys=>
        have first:=pay (x,y) (by simp)
        have later:=ih ys (by simpa using same) (fun v m=>pay v (by simp [m]))
        simp only [List.map_cons,List.sum_cons,Rat.cast_add]
        linarith only [first,later]
  have bound:=sumBound R.sites R.path size (fun v m=>step M book valid v.1 v.2 (List.all_eq_true.mp all v m))
  rw [(perm.map (B17Unit22.VariableRadius.angle M.graph)).sum_eq] at bound
  have neg:(((R.path.map Hop.price).sum:ℚ):ℝ)<0:=by exact_mod_cast negative
  linarith only [bound,neg]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.VariableRadius

abbrev StreamCursor := Array Int × Nat

def readNat (c : StreamCursor) : Option (Nat × StreamCursor) :=
  if h : c.2 < c.1.size then some ((c.1[c.2]).toNat, (c.1, c.2 + 1)) else none

def readInt (c : StreamCursor) : Option (Int × StreamCursor) :=
  if h : c.2 < c.1.size then some (c.1[c.2], (c.1, c.2 + 1)) else none

def readListAux {α : Type} (r : StreamCursor → Option (α × StreamCursor)) :
    Nat → StreamCursor → List α → Option (List α × StreamCursor)
  | 0, c, acc => some (acc.reverse, c)
  | n + 1, c, acc => do
    let (x, c) ← r c
    readListAux r n c (x :: acc)

def readList {α : Type} (r : StreamCursor → Option (α × StreamCursor)) (c : StreamCursor) :
    Option (List α × StreamCursor) := do
  let (n, c) ← readNat c
  readListAux r n c []

def parse {α : Type} (p : DiskCovering.Exact.Certificate.CompactStream.Payload)
    (r : StreamCursor → Option (α × StreamCursor)) : Option α := do
  let xs ← p.decode
  let (v, _) ← r (xs, 0)
  some v

def readNode (c : StreamCursor) : Option (Node × StreamCursor) := do
  let (key, c) ← readNat c
  let (ref, c) ← readNat c
  let (grade, c) ← readNat c
  let (fee, c) ← readNat c
  let (path, c) ← readList readNat c
  return (⟨key, ref, grade, path, (fee : ℚ) / 1000000⟩, c)

def readLine (c : StreamCursor) : Option ((Node × (Bool × ℚ × Int × ℚ × List Nat)) × StreamCursor) := do
  let (v, c) ← readNode c
  let (a, c) ← readNat c
  let (tau, c) ← readNat c
  let (carry, c) ← readInt c
  let (fee, c) ← readInt c
  let (path, c) ← readList readNat c
  return ((v, decide (a = 1), (tau : ℚ) / 1000000, carry, (fee : ℚ) / 1000000, path), c)

def readRecipe (c : StreamCursor) : Option (Recipe × StreamCursor) := do
  let (lines, c) ← readList readLine c
  let sites := lines.map Prod.fst
  let hops := (lines.map Prod.snd).zipWith (fun (b, t, k, p, l) v => (⟨v, l, t, k, p, b⟩ : Hop)) (sites.rotate 1)
  return (⟨sites, hops⟩, c)

def recipes (p : DiskCovering.Exact.Certificate.CompactStream.Payload) : List Recipe :=
  (parse p (readList readRecipe)).getD []
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric
open DiskCovering.N29.Lower.B17.B17Unit22
open DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral

/-! ## Generic Nat bitmask fold helpers -/

private theorem testBit_foldl_or_aux {α : Type} (xs : List α) (f : α → Nat) (init b : Nat) :
    (xs.foldl (fun m x => m ||| f x) init).testBit b = true ↔
      init.testBit b = true ∨ ∃ x ∈ xs, (f x).testBit b = true := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    tauto

private theorem testBit_foldl_or_if {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) (init b : Nat) :
    (xs.foldl (fun m x => if p x then m ||| f x else m) init).testBit b = true ↔
      init.testBit b = true ∨ ∃ x ∈ xs, p x = true ∧ (f x).testBit b = true := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases hp : p x with
    | false =>
      rw [ih]
      simp [hp]
    | true =>
      rw [ih]
      simp only [hp, ite_true, Nat.testBit_or, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, true_and]
      tauto

private theorem testBit_one_shiftLeft (a b : Nat) :
    (1 <<< a).testBit b = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  change (a ≤ b ∧ (1 : Nat).testBit (b - a) = true) ↔ a = b
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

private theorem testBit_or_shiftLeft_eq (m a b : Nat) :
    (m ||| (1 <<< a)).testBit b = true ↔ m.testBit b = true ∨ a = b := by
  rw [Nat.testBit_or, testBit_one_shiftLeft]
  simp

private theorem testBit_zero_shiftLeft_or3 (a b c k : Nat) :
    (((1 <<< a) ||| (1 <<< b)) ||| (1 <<< c)).testBit k = true ↔ k = a ∨ k = b ∨ k = c := by
  simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((rfl | rfl) | rfl) <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

private theorem ne_zero_iff_exists_testBit (m : Nat) :
    m ≠ 0 ↔ ∃ k, m.testBit k = true := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    apply h
    apply Nat.eq_of_testBit_eq
    intro k
    simpa [Nat.zero_testBit] using hall k
  · rintro ⟨k, hk⟩ rfl
    simp at hk

/-! ## 1. Fast rowMask and rodsFast -/

def tripleMaskOf (f : Finset Central.Classification.SeventeenCentral.Catalog.Site) : Nat :=
  (List.finRange 12).foldl (fun m u => if decide (u ∈ f) then m ||| (1 <<< (17 + u.val)) else m) 0

def triplesMask : Array Nat :=
  Central.Classification.SeventeenCentral.Catalog.triples.toArray.map tripleMaskOf

private theorem tripleMaskOf_testBit (f : Finset Central.Classification.SeventeenCentral.Catalog.Site) (u : Fin 29) :
    (tripleMaskOf f).testBit u.val = true ↔ u ∈ f.image (fun x => Central.Classification.SeventeenCentral.SourceRods.site (17 + x.val)) := by
  unfold tripleMaskOf
  rw [testBit_foldl_or_if]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Finset.mem_image, decide_eq_true_eq,
    List.mem_finRange, true_and, testBit_one_shiftLeft]
  constructor
  · rintro ⟨x, hx, heq⟩
    refine ⟨x, hx, Fin.ext ?_⟩
    have hxlt := x.isLt
    change (17 + x.val) % 29 = u.val
    rw [Nat.mod_eq_of_lt (by omega)]
    exact heq
  · rintro ⟨x, hx, hxu⟩
    refine ⟨x, hx, ?_⟩
    have hxlt := x.isLt
    have hv := congrArg Fin.val hxu
    change (17 + x.val) % 29 = u.val at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    exact hv

private theorem triplesMask_testBit (idx : Nat) (u : Fin 29) :
    (triplesMask.getD idx 0).testBit u.val = true ↔
      u ∈ ((Central.Classification.SeventeenCentral.Catalog.triples[idx]?).getD ∅).image (fun x => Central.Classification.SeventeenCentral.SourceRods.site (17 + x.val)) := by
  unfold triplesMask
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray]
  cases h : Central.Classification.SeventeenCentral.Catalog.triples[idx]? with
  | none =>
    simp
  | some f =>
    simp [tripleMaskOf_testBit]

def rowMask (w : Central.Classification.SeventeenCentral.SourceRods.Word) (j : Fin 39) : Nat :=
  let i := j.val
  if i < 17 then
    if w.single && decide (i = 0) then
      ((1 <<< (Central.Classification.SeventeenCentral.SourceRods.site 0).val) ||| (1 <<< (Central.Classification.SeventeenCentral.SourceRods.site 1).val)) ||| (1 <<< (Central.Classification.SeventeenCentral.SourceRods.site 2).val)
    else if w.single && decide (i = 1) then
      ((1 <<< (Central.Classification.SeventeenCentral.SourceRods.shellAt w.ear.val).val) ||| (1 <<< (Central.Classification.SeventeenCentral.SourceRods.site 0).val)) ||| (1 <<< (Central.Classification.SeventeenCentral.SourceRods.site 2).val)
    else
      ((1 <<< (Central.Classification.SeventeenCentral.SourceRods.site i).val) ||| (1 <<< (Central.Classification.SeventeenCentral.SourceRods.site ((i + 1) % 17)).val)) |||
        (1 <<< (Central.Classification.SeventeenCentral.SourceRods.shellAt (w.ear.val + (Central.Classification.SeventeenCentral.SourceRods.turnAt w i).getD 0)).val)
  else if i < 27 then
    let s := i - 17
    let t := (s + 10 - w.ear.val) % 10
    ((1 <<< (Central.Classification.SeventeenCentral.SourceRods.shellAt s).val) ||| (1 <<< (Central.Classification.SeventeenCentral.SourceRods.shellAt (s + 1)).val)) |||
      (1 <<< (Central.Classification.SeventeenCentral.SourceRods.ownerAtCut (Central.Classification.SeventeenCentral.SourceRods.read w (if w.single then (t + 1) % 10 else t + 1))).val)
  else
    let code := Central.Classification.SeventeenCentral.Catalog.patterns[w.shape.val]?.getD 0
    triplesMask.getD (Central.Classification.SeventeenCentral.Catalog.numberAt code (i - 27)) 0

theorem rowMask_testBit (w : Central.Classification.SeventeenCentral.SourceRods.Word) (j : Fin 39) (u : Fin 29) :
    (rowMask w j).testBit u.val = true ↔ u ∈ Central.Classification.SeventeenCentral.SourceRods.row w j := by
  unfold rowMask Central.Classification.SeventeenCentral.SourceRods.row
  dsimp only
  split_ifs
  · rw [testBit_zero_shiftLeft_or3]; simp [Fin.ext_iff]
  · rw [testBit_zero_shiftLeft_or3]; simp [Fin.ext_iff]
  · rw [testBit_zero_shiftLeft_or3]; simp [Fin.ext_iff]
  · rw [testBit_zero_shiftLeft_or3]; simp [Fin.ext_iff]
  · rw [testBit_zero_shiftLeft_or3]; simp [Fin.ext_iff]
  · exact triplesMask_testBit _ u

theorem rowMask_lt (w : Central.Classification.SeventeenCentral.SourceRods.Word) (j : Fin 39) {k : Nat} (hk : 29 ≤ k) :
    (rowMask w j).testBit k = false := by
  unfold rowMask
  dsimp only
  have hsite : ∀ v, (1 <<< (Central.Classification.SeventeenCentral.SourceRods.site v).val).testBit k = false := by
    intro v; rw [testBit_one_shiftLeft]; have := (Central.Classification.SeventeenCentral.SourceRods.site v).isLt; simp; omega
  split_ifs
  · simp [Nat.testBit_or, hsite]
  · simp [Nat.testBit_or, Central.Classification.SeventeenCentral.SourceRods.shellAt, hsite]
  · simp [Nat.testBit_or, Central.Classification.SeventeenCentral.SourceRods.shellAt, hsite]
  · simp [Nat.testBit_or, Central.Classification.SeventeenCentral.SourceRods.shellAt, Central.Classification.SeventeenCentral.SourceRods.ownerAtCut, hsite]
  · simp [Nat.testBit_or, Central.Classification.SeventeenCentral.SourceRods.shellAt, Central.Classification.SeventeenCentral.SourceRods.ownerAtCut, hsite]
  · unfold triplesMask
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray]
    cases Central.Classification.SeventeenCentral.Catalog.triples[Central.Classification.SeventeenCentral.Catalog.numberAt (Central.Classification.SeventeenCentral.Catalog.patterns[w.shape.val]?.getD 0) (j.val - 27)]? with
    | none => simp
    | some f =>
      simp only [Option.map_some, Option.getD_some]
      cases hb : (tripleMaskOf f).testBit k with
      | false => rfl
      | true =>
        unfold tripleMaskOf at hb
        rw [testBit_foldl_or_if] at hb
        rcases hb with hz | ⟨x, _, _, hx⟩
        · simp at hz
        · rw [testBit_one_shiftLeft, decide_eq_true_eq] at hx
          have := x.isLt; omega

def rowMasksOf (w : Central.Classification.SeventeenCentral.SourceRods.Word) : Array Nat :=
  Array.ofFn (rowMask w)

def rodsFastFrom (rm : Array Nat) : List (Nat × Nat) :=
  (List.range 17).flatMap (fun i => [(i, 17 + i), (i, 17 + (i + 1) % 17)]) ++
    (List.finRange 39).flatMap (fun j =>
      let m := rm.getD j.val 0
      ((List.finRange 29).filter (fun u => m.testBit u.val)).map (fun u => (46 + j.val, 17 + u.val)))

def rodsFast (w : Central.Classification.SeventeenCentral.SourceRods.Word) : List (Nat × Nat) :=
  rodsFastFrom (rowMasksOf w)

theorem rodsFast_eq (w : Central.Classification.SeventeenCentral.SourceRods.Word) : rodsFast w = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w := by
  unfold rodsFast rodsFastFrom rowMasksOf DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods
  refine congrArg _ (List.flatMap_congr fun j _ => ?_)
  have hm : (Array.ofFn (rowMask w)).getD j.val 0 = rowMask w j := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some]
  refine congrArg (List.map fun u : Fin 29 => (46 + j.val, 17 + u.val)) ?_
  rw [hm]
  apply List.filter_congr
  intro u _
  exact Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using rowMask_testBit w j u)

/-! ## 2. Bipartite 56-bit / 29-bit mask BFS -/

/-- Left side index `l < 56` maps to graph node: `l` if `l < 17`, `46 + (l - 17)` otherwise. -/
def nodeL (l : Nat) : Nat := if l < 17 then l else 29 + l

def adjLOf (rm : Array Nat) : Array Nat :=
  Array.ofFn fun l : Fin 56 =>
    if l.val < 17 then
      (1 <<< l.val) ||| (1 <<< ((l.val + 1) % 17))
    else
      rm.getD (l.val - 17) 0

private theorem adjLOf_testBit (w : Central.Classification.SeventeenCentral.SourceRods.Word) (l : Fin 56) (u : Fin 29) :
    ((adjLOf (rowMasksOf w)).getD l.val 0).testBit u.val = true ↔
      (nodeL l.val, 17 + u.val) ∈ Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w) := by
  have hget : (adjLOf (rowMasksOf w)).getD l.val 0 =
      if l.val < 17 then (1 <<< l.val) ||| (1 <<< ((l.val + 1) % 17))
      else (rowMasksOf w).getD (l.val - 17) 0 := by
    unfold adjLOf
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left l.isLt, Option.getD_some]
  rw [hget]
  by_cases hl : l.val < 17
  · simp only [hl, ite_true, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_eq_true_eq,
      nodeL, Central.Classification.SeventeenCentral.SourceRods.rods, Central.Classification.SeventeenCentral.SourceRods.anchors, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      left
      refine ⟨l.val, hl, ?_⟩
      rcases h with h1 | h2
      · left; exact ⟨rfl, by omega⟩
      · right; exact ⟨rfl, by omega⟩
    · rintro (⟨i, hi, heq⟩ | ⟨j, x, _, heq⟩)
      · rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; omega
        · right; omega
      · omega
  · simp only [hl, ite_false, nodeL]
    let j : Fin 39 := ⟨l.val - 17, by have := l.isLt; omega⟩
    have hj : (rowMasksOf w).getD (l.val - 17) 0 = rowMask w j := by
      unfold rowMasksOf
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some]
    rw [hj, rowMask_testBit]
    simp only [Central.Classification.SeventeenCentral.SourceRods.rods, Central.Classification.SeventeenCentral.SourceRods.anchors, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hu
      right
      exact ⟨j, u, hu, by dsimp [j]; omega, rfl⟩
    · rintro (⟨i, hi, heq⟩ | ⟨j', x, hx, heq1, heq2⟩)
      · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · have hjj : j' = j := Fin.ext (by dsimp [j]; omega)
        have hxx : x = u := Fin.ext (by omega)
        rwa [← hjj, ← hxx]

private theorem adjLOf_lt (w : Central.Classification.SeventeenCentral.SourceRods.Word) (l : Fin 56) {k : Nat} (hk : 29 ≤ k) :
    ((adjLOf (rowMasksOf w)).getD l.val 0).testBit k = false := by
  unfold adjLOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left l.isLt, Option.getD_some]
  by_cases hl : l.val < 17
  · simp only [hl, ite_true, Nat.testBit_or, testBit_one_shiftLeft]
    have h1 : decide (l.val = k) = false := by simp; omega
    have h2 : decide ((l.val + 1) % 17 = k) = false := by simp; omega
    simp [h1, h2]
  · simp only [hl, ite_false]
    let j : Fin 39 := ⟨l.val - 17, by have := l.isLt; omega⟩
    have hj : (rowMasksOf w).getD (l.val - 17) 0 = rowMask w j := by
      unfold rowMasksOf
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some]
    rw [hj]
    exact rowMask_lt w j hk

def adjROf (adjL : Array Nat) : Array Nat :=
  Array.ofFn fun u : Fin 29 =>
    (List.finRange 56).foldl (fun m l => if (adjL.getD l.val 0).testBit u.val then m ||| (1 <<< l.val) else m) 0

private theorem adjROf_testBit (w : Central.Classification.SeventeenCentral.SourceRods.Word) (u : Fin 29) (l : Fin 56) :
    ((adjROf (adjLOf (rowMasksOf w))).getD u.val 0).testBit l.val = true ↔
      (nodeL l.val, 17 + u.val) ∈ Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w) := by
  unfold adjROf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left u.isLt, Option.getD_some,
    testBit_foldl_or_if]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and,
    testBit_one_shiftLeft, decide_eq_true_eq]
  constructor
  · rintro ⟨l', hl', heq⟩
    have : l' = l := Fin.ext heq
    subst this
    exact (adjLOf_testBit w l' u).mp hl'
  · intro h
    exact ⟨l, (adjLOf_testBit w l u).mpr h, rfl⟩

private theorem adjROf_lt (w : Central.Classification.SeventeenCentral.SourceRods.Word) (u : Fin 29) {k : Nat} (hk : 56 ≤ k) :
    ((adjROf (adjLOf (rowMasksOf w))).getD u.val 0).testBit k = false := by
  unfold adjROf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left u.isLt, Option.getD_some]
  cases hb : ((List.finRange 56).foldl _ 0).testBit k with
  | false => rfl
  | true =>
    rw [testBit_foldl_or_if] at hb
    rcases hb with hz | ⟨l, _, _, hl⟩
    · simp at hz
    · rw [testBit_one_shiftLeft, decide_eq_true_eq] at hl
      have := l.isLt; omega

def stepLR (adjL : Array Nat) (mL : Nat) : Nat :=
  (List.finRange 56).foldl (fun acc l => if mL.testBit l.val then acc ||| adjL.getD l.val 0 else acc) 0

def stepRL (adjR : Array Nat) (mR : Nat) : Nat :=
  (List.finRange 29).foldl (fun acc u => if mR.testBit u.val then acc ||| adjR.getD u.val 0 else acc) 0

/-- Representation invariant: `(mL, mR)` exactly encodes a subset `S ⊆ {0..84}`. -/
def Rep (mL mR : Nat) (S : Finset Nat) : Prop :=
  (∀ x, x ∈ S → x < 85) ∧
  (∀ l : Fin 56, mL.testBit l.val = true ↔ nodeL l.val ∈ S) ∧
  (∀ u : Fin 29, mR.testBit u.val = true ↔ 17 + u.val ∈ S) ∧
  (∀ k, 56 ≤ k → mL.testBit k = false) ∧
  (∀ k, 29 ≤ k → mR.testBit k = false)

private theorem rods_ends (w : Central.Classification.SeventeenCentral.SourceRods.Word) {e : Nat × Nat}
    (he : e ∈ Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) :
    (∃ l : Fin 56, e.1 = nodeL l.val) ∧ (∃ u : Fin 29, e.2 = 17 + u.val) := by
  simp only [Central.Classification.SeventeenCentral.SourceRods.rods, Central.Classification.SeventeenCentral.SourceRods.anchors, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and,
    Finset.mem_image] at he
  rcases he with ⟨i, hi, heq⟩ | ⟨j, x, _, rfl⟩
  · rcases heq with rfl | rfl
    · exact ⟨⟨⟨i, by omega⟩, by simp [nodeL, hi]⟩, ⟨⟨i, by omega⟩, rfl⟩⟩
    · exact ⟨⟨⟨i, by omega⟩, by simp [nodeL, hi]⟩, ⟨⟨(i + 1) % 17, by omega⟩, rfl⟩⟩
  · exact ⟨⟨⟨17 + j.val, by have := j.isLt; omega⟩, by simp [nodeL]; omega⟩, ⟨x, rfl⟩⟩

private theorem nodeL_lt_85 (l : Fin 56) : nodeL l.val < 85 := by
  unfold nodeL; have := l.isLt; split_ifs <;> omega

private theorem nodeL_ne_mid (l : Fin 56) (u : Fin 29) : nodeL l.val ≠ 17 + u.val := by
  unfold nodeL; have := l.isLt; have := u.isLt; split_ifs <;> omega

private theorem rep_spread (w : Central.Classification.SeventeenCentral.SourceRods.Word) {mL mR : Nat} {S : Finset Nat} (hR : Rep mL mR S) :
    let adjL := adjLOf (rowMasksOf w)
    let adjR := adjROf adjL
    Rep (mL ||| stepRL adjR mR) (mR ||| stepLR adjL mL)
      (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.spread (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) S) := by
  intro adjL adjR
  let es := Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)
  have memS_iff_nodeL (l : Fin 56) : mL.testBit l.val = true ↔ nodeL l.val ∈ S := hR.2.1 l
  have memS_iff_mid (u : Fin 29) : mR.testBit u.val = true ↔ 17 + u.val ∈ S := hR.2.2.1 u
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.spread, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hx
    rcases hx with (hS | ⟨e, ⟨he, _⟩, rfl⟩) | ⟨e, ⟨he, _⟩, rfl⟩
    · exact hR.1 x hS
    · obtain ⟨_, ⟨u, hu⟩⟩ := rods_ends w he; have := u.isLt; omega
    · obtain ⟨⟨l, hl⟩, _⟩ := rods_ends w he; rw [hl]; exact nodeL_lt_85 l
  · intro l
    rw [Nat.testBit_or, Bool.or_eq_true, memS_iff_nodeL l]
    unfold stepRL
    rw [testBit_foldl_or_if]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and,
      DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.spread, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (hS | ⟨u, huS, hadj⟩)
      · left; left; exact hS
      · right
        exact ⟨(nodeL l.val, 17 + u.val), ⟨(adjROf_testBit w u l).mp hadj, (memS_iff_mid u).mp huS⟩, rfl⟩
    · rintro ((hS | ⟨e, ⟨he, _⟩, hsnd⟩) | ⟨e, ⟨he, hmem⟩, hfst⟩)
      · left; exact hS
      · obtain ⟨_, ⟨u, hu⟩⟩ := rods_ends w he
        have := nodeL_ne_mid l u
        omega
      · obtain ⟨_, ⟨u, hu⟩⟩ := rods_ends w he
        right
        have heq : e = (nodeL l.val, 17 + u.val) := Prod.ext hfst hu
        rw [heq] at he hmem
        exact ⟨u, (memS_iff_mid u).mpr hmem, (adjROf_testBit w u l).mpr he⟩
  · intro u
    rw [Nat.testBit_or, Bool.or_eq_true, memS_iff_mid u]
    unfold stepLR
    rw [testBit_foldl_or_if]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and,
      DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.spread, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (hS | ⟨l, hlS, hadj⟩)
      · left; left; exact hS
      · left; right
        exact ⟨(nodeL l.val, 17 + u.val), ⟨(adjLOf_testBit w l u).mp hadj, (memS_iff_nodeL l).mp hlS⟩, rfl⟩
    · rintro ((hS | ⟨e, ⟨he, hmem⟩, hsnd⟩) | ⟨e, ⟨he, _⟩, hfst⟩)
      · left; exact hS
      · obtain ⟨⟨l, hl⟩, _⟩ := rods_ends w he
        right
        have heq : e = (nodeL l.val, 17 + u.val) := Prod.ext hl hsnd
        rw [heq] at he hmem
        exact ⟨l, (memS_iff_nodeL l).mpr hmem, (adjLOf_testBit w l u).mpr he⟩
      · obtain ⟨⟨l, hl⟩, _⟩ := rods_ends w he
        have := nodeL_ne_mid l u
        omega
  · intro k hk
    rw [Nat.testBit_or, hR.2.2.2.1 k hk, Bool.false_or]
    unfold stepRL
    cases hb : ((List.finRange 29).foldl _ 0).testBit k with
    | false => rfl
    | true =>
      rw [testBit_foldl_or_if] at hb
      rcases hb with hz | ⟨u, _, _, hu⟩
      · simp at hz
      · rw [adjROf_lt w u hk] at hu; contradiction
  · intro k hk
    rw [Nat.testBit_or, hR.2.2.2.2 k hk, Bool.false_or]
    unfold stepLR
    cases hb : ((List.finRange 56).foldl _ 0).testBit k with
    | false => rfl
    | true =>
      rw [testBit_foldl_or_if] at hb
      rcases hb with hz | ⟨l, _, _, hl⟩
      · simp at hz
      · rw [adjLOf_lt w l hk] at hl; contradiction

private theorem rep_singleton (i : Fin 17) : Rep (1 <<< i.val) 0 {i.val} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp at hx; have := i.isLt; omega
  · intro l
    rw [testBit_one_shiftLeft, decide_eq_true_eq, Finset.mem_singleton]
    unfold nodeL
    have hi := i.isLt; have hl := l.isLt
    split_ifs <;> omega
  · intro u
    simp [Finset.mem_singleton]
    have := i.isLt; omega
  · intro k hk
    rw [testBit_one_shiftLeft]; have := i.isLt; simp; omega
  · intro k _; simp

structure ReachData where
  l2 : Array Nat
  r1 : Array Nat
  l4 : Array Nat
  r3 : Array Nat
  l6 : Array Nat
  l8 : Array Nat

def buildReachFrom (rm : Array Nat) : ReachData :=
  let adjL := adjLOf rm
  let adjR := adjROf adjL
  let s (a : Fin 17) :=
    let l0 := 1 <<< a.val
    let r1 := stepLR adjL l0
    let l2 := l0 ||| stepRL adjR r1
    let r3 := r1 ||| stepLR adjL l2
    let l4 := l2 ||| stepRL adjR r3
    let r5 := r3 ||| stepLR adjL l4
    let l6 := l4 ||| stepRL adjR r5
    let r7 := r5 ||| stepLR adjL l6
    let l8 := l6 ||| stepRL adjR r7
    (l2, r1, l4, r3, l6, l8)
  let all := Array.ofFn s
  { l2 := all.map (·.1)
    r1 := all.map (·.2.1)
    l4 := all.map (·.2.2.1)
    r3 := all.map (·.2.2.2.1)
    l6 := all.map (·.2.2.2.2.1)
    l8 := all.map (·.2.2.2.2.2) }

private theorem stepRL_zero (adjR : Array Nat) : stepRL adjR 0 = 0 := by
  unfold stepRL
  have h : ∀ xs : List (Fin 29), xs.foldl (fun acc u => if (0 : Nat).testBit u.val then acc ||| adjR.getD u.val 0 else acc) 0 = 0 := by
    intro xs; induction xs with | nil => rfl | cons x xs ih => simp
  exact h _

private theorem rep_reach_steps (w : Central.Classification.SeventeenCentral.SourceRods.Word) (a : Fin 17) :
    let adjL := adjLOf (rowMasksOf w)
    let adjR := adjROf adjL
    let l0 := 1 <<< a.val
    let r1 := stepLR adjL l0
    let l2 := l0 ||| stepRL adjR r1
    let r3 := r1 ||| stepLR adjL l2
    let l4 := l2 ||| stepRL adjR r3
    let r5 := r3 ||| stepLR adjL l4
    let l6 := l4 ||| stepRL adjR r5
    let r7 := r5 ||| stepLR adjL l6
    let l8 := l6 ||| stepRL adjR r7
    let es := Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)
    Rep l2 r1 (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 2) ∧
    Rep l4 r3 (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 4) ∧
    (∃ r, Rep l6 r (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 6)) ∧
    (∃ r, Rep l8 r (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 8)) := by
  intro adjL adjR l0 r1 l2 r3 l4 r5 l6 r7 l8 es
  have h0 : Rep l0 0 (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 0) := rep_singleton a
  have h1 : Rep l0 r1 (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 1) := by
    have := rep_spread w h0
    simpa [stepRL_zero, Nat.or_zero, Nat.zero_or, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach, l0, r1, adjL, adjR, es] using this
  have h2 : Rep l2 r1 (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 2) := by
    have := rep_spread w h1
    -- wait: r1 ||| stepLR adjL l0 = r1!
    have hrr : r1 ||| stepLR adjL l0 = r1 := Nat.or_self r1
    simpa [hrr, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach, l0, r1, l2, adjL, adjR, es] using this
  have h3 : Rep l2 r3 (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 3) := by
    have := rep_spread w h2
    -- l2 ||| stepRL adjR r1 = l2!
    have hll : l2 ||| stepRL adjR r1 = l2 := by
      change (l0 ||| stepRL adjR r1) ||| stepRL adjR r1 = l0 ||| stepRL adjR r1
      rw [Nat.or_assoc, Nat.or_self]
    simpa [hll, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach, l0, r1, l2, r3, adjL, adjR, es] using this
  have h4 : Rep l4 r3 (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 4) := by
    have := rep_spread w h3
    have hrr : r3 ||| stepLR adjL l2 = r3 := by
      change (r1 ||| stepLR adjL l2) ||| stepLR adjL l2 = r1 ||| stepLR adjL l2
      rw [Nat.or_assoc, Nat.or_self]
    simpa [hrr, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach, l0, r1, l2, r3, l4, adjL, adjR, es] using this
  have h5 : Rep l4 r5 (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 5) := by
    have := rep_spread w h4
    have hll : l4 ||| stepRL adjR r3 = l4 := by
      change (l2 ||| stepRL adjR r3) ||| stepRL adjR r3 = l2 ||| stepRL adjR r3
      rw [Nat.or_assoc, Nat.or_self]
    simpa [hll, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach, l0, r1, l2, r3, l4, r5, adjL, adjR, es] using this
  have h6 : Rep l6 r5 (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 6) := by
    have := rep_spread w h5
    have hrr : r5 ||| stepLR adjL l4 = r5 := by
      change (r3 ||| stepLR adjL l4) ||| stepLR adjL l4 = r3 ||| stepLR adjL l4
      rw [Nat.or_assoc, Nat.or_self]
    simpa [hrr, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach, l0, r1, l2, r3, l4, r5, l6, adjL, adjR, es] using this
  have h7 : Rep l6 r7 (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 7) := by
    have := rep_spread w h6
    have hll : l6 ||| stepRL adjR r5 = l6 := by
      change (l4 ||| stepRL adjR r5) ||| stepRL adjR r5 = l4 ||| stepRL adjR r5
      rw [Nat.or_assoc, Nat.or_self]
    simpa [hll, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach, l0, r1, l2, r3, l4, r5, l6, r7, adjL, adjR, es] using this
  have h8 : Rep l8 r7 (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 8) := by
    have := rep_spread w h7
    have hrr : r7 ||| stepLR adjL l6 = r7 := by
      change (r5 ||| stepLR adjL l6) ||| stepLR adjL l6 = r5 ||| stepLR adjL l6
      rw [Nat.or_assoc, Nat.or_self]
    simpa [hrr, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach, l0, r1, l2, r3, l4, r5, l6, r7, l8, adjL, adjR, es] using this
  exact ⟨h2, h4, ⟨r5, h6⟩, ⟨r7, h8⟩⟩

private theorem reachData_reps (w : Central.Classification.SeventeenCentral.SourceRods.Word) (a : Fin 17) :
    let rd := buildReachFrom (rowMasksOf w)
    let es := Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)
    Rep (rd.l2.getD a.val 0) (rd.r1.getD a.val 0) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 2) ∧
    Rep (rd.l4.getD a.val 0) (rd.r3.getD a.val 0) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 4) ∧
    (∃ r, Rep (rd.l6.getD a.val 0) r (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 6)) ∧
    (∃ r, Rep (rd.l8.getD a.val 0) r (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 8)) := by
  have := rep_reach_steps w a
  simpa [buildReachFrom, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_ofFn, a.isLt] using this

/-! ## 3. Fast mirrors of WordCycles.named, WordCycles.rawEdges, and Radial.edges -/

def maskFor (rd : ReachData) (start path : Nat) : Nat :=
  match path / 2 - 2 with
  | 0 => rd.l4.getD start 0
  | 1 => rd.l6.getD start 0
  | 2 => rd.l8.getD start 0
  | _ => 0

def moveValidFast (rd : ReachData) (v : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Move) : Bool :=
  if v.path = 2 then decide (v.span = 1)
  else ChordWalk.admissible v.span v.path && (maskFor rd v.start.val v.path).testBit v.stop

theorem moveValidFast_eq (w : Central.Classification.SeventeenCentral.SourceRods.Word) (v : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Move) :
    moveValidFast (buildReachFrom (rowMasksOf w)) v =
      v.valid (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.cache (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))) := by
  unfold moveValidFast DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Move.valid
  by_cases h2 : v.path = 2
  · simp [h2]
  · simp only [h2, ite_false]
    refine congrArg (ChordWalk.admissible v.span v.path && ·) ?_
    let es := Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)
    have hstop : v.stop < 17 := Nat.mod_lt _ (by decide)
    have hrow : (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.cache es).getD v.start.val #[] =
        #[DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es v.start.val 4,
          DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es v.start.val 6,
          DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es v.start.val 8] := by
      rw [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.cache, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
        dite_eq_left v.start.isLt, Option.getD_some]
      rfl
    rw [hrow]
    obtain ⟨_, h4, ⟨_, h6⟩, ⟨_, h8⟩⟩ := reachData_reps w v.start
    have hnode : nodeL v.stop = v.stop := by simp [nodeL, hstop]
    let lstop : Fin 56 := ⟨v.stop, by omega⟩
    unfold maskFor
    cases hidx : v.path / 2 - 2 with
    | zero =>
      simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero,
        Option.getD_some]
      exact Bool.eq_iff_iff.mpr (by simpa [lstop, hnode] using h4.2.1 lstop)
    | succ k =>
      cases k with
      | zero =>
        simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some]
        exact Bool.eq_iff_iff.mpr (by simpa [lstop, hnode] using h6.2.1 lstop)
      | succ k' =>
        cases k' with
        | zero =>
          simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD_some]
          exact Bool.eq_iff_iff.mpr (by simpa [lstop, hnode] using h8.2.1 lstop)
        | succ _ =>
          simp [Array.getD_eq_getD_getElem?]

def fitsFast (rd : ReachData) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (d, k) :: xs, start => moveValidFast rd ⟨Fin.ofNat 17 start, d, k⟩ && fitsFast rd xs (start + d)

private theorem fitsFast_eq (w : Central.Classification.SeventeenCentral.SourceRods.Word) (xs : List (Nat × Nat)) (start : Nat) :
    fitsFast (buildReachFrom (rowMasksOf w)) xs start =
      DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.fits (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.cache (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))) xs start := by
  induction xs generalizing start with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨d, k⟩
    simp [fitsFast, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.fits, moveValidFast_eq, ih]

def auditedSeeds : List (List (Nat × Nat)) :=
  B17Unit22.ChordData.seeds.toList.flatMap fun xs =>
    (if DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.auditSeed xs then [xs] else []) ++
    (if DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.auditSeed xs.reverse then [xs.reverse] else [])

def namedFastFrom (rd : ReachData) : Bool :=
  auditedSeeds.any fun xs => (List.finRange 17).any fun i => fitsFast rd xs i.val

def namedFast (w : Central.Classification.SeventeenCentral.SourceRods.Word) : Bool :=
  namedFastFrom (buildReachFrom (rowMasksOf w))

theorem namedFast_eq (w : Central.Classification.SeventeenCentral.SourceRods.Word) : namedFast w = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.named w := by
  unfold namedFast namedFastFrom DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.named auditedSeeds
  simp only [List.any_flatMap, List.any_append]
  congr 1
  funext xs
  have h1 : (if DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.auditSeed xs then [xs] else []).any (fun ys => (List.finRange 17).any fun i => fitsFast (buildReachFrom (rowMasksOf w)) ys i.val) =
      DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.declared (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.cache (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))) xs := by
    unfold DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.declared
    cases ha : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.auditSeed xs with
    | false => simp
    | true => simp [fitsFast_eq]
  have h2 : (if DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.auditSeed xs.reverse then [xs.reverse] else []).any (fun ys => (List.finRange 17).any fun i => fitsFast (buildReachFrom (rowMasksOf w)) ys i.val) =
      DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.declared (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.cache (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))) xs.reverse := by
    unfold DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.declared
    cases ha : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.auditSeed xs.reverse with
    | false => simp
    | true => simp [fitsFast_eq]
  rw [h1, h2]

def rawEdgesFastFrom (rd : ReachData) : List DiskCovering.Exact.Root.IntegerDifferenceClosure.Edge :=
  (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.candidates.filter (moveValidFast rd)).map fun v =>
    ⟨v.start.val, v.stop, 1000 * (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.numerator v.path - 1000000 * ((v.start.val + v.span) / 17 : Int))⟩

theorem rawEdgesFast_eq (w : Central.Classification.SeventeenCentral.SourceRods.Word) :
    rawEdgesFastFrom (buildReachFrom (rowMasksOf w)) = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rawEdges w := by
  unfold rawEdgesFastFrom DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rawEdges DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.edges
  rw [List.map_map]
  have hf : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.candidates.filter (moveValidFast (buildReachFrom (rowMasksOf w))) =
      DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.candidates.filter (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Move.valid (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.cache (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)))) := by
    apply List.filter_congr
    intro v _
    exact moveValidFast_eq w v
  rw [hf]
  rfl

def radialEdgesFastFrom (rd : ReachData) : List DiskCovering.Exact.Root.IntegerDifferenceClosure.Edge :=
  let midL := (List.finRange 17).foldl (fun acc a => acc ||| rd.l2.getD a.val 0) 0
  let midR := (List.finRange 17).foldl (fun acc a => acc ||| rd.r1.getD a.val 0) 0
  let ms := (List.finRange 17).flatMap fun a =>
    let la := rd.l4.getD a.val 0 &&& midL
    let ra := rd.r3.getD a.val 0 &&& midR
    (List.finRange 17).filterMap fun b =>
      let k : Nat := (b.val + 17 - a.val) % 17
      if k > 0 && decide ((k : ℚ) * turnCap < 1 - B17Unit22.RadialChord.tariff) &&
          ((la &&& rd.l4.getD b.val 0 != 0) || (ra &&& rd.r3.getD b.val 0 != 0))
      then some (a, b) else none
  ms.map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.edge

theorem radialEdgesFast_eq (w : Central.Classification.SeventeenCentral.SourceRods.Word) :
    radialEdgesFastFrom (buildReachFrom (rowMasksOf w)) =
      DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.edges (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) := by
  unfold radialEdgesFastFrom DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.edges DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.moves
  refine congrArg (List.map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.edge) ?_
  let rd := buildReachFrom (rowMasksOf w)
  let es := Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)
  let midL := (List.finRange 17).foldl (fun acc a => acc ||| rd.l2.getD a.val 0) 0
  let midR := (List.finRange 17).foldl (fun acc a => acc ||| rd.r1.getD a.val 0) 0
  have hmidL (l : Fin 56) : midL.testBit l.val = true ↔ nodeL l.val ∈ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.middle es := by
    rw [testBit_foldl_or_aux]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and,
      DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.middle, Finset.mem_biUnion, Finset.mem_univ]
    exact exists_congr fun c => (reachData_reps w c).1.2.1 l
  have hmidR (u : Fin 29) : midR.testBit u.val = true ↔ 17 + u.val ∈ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.middle es := by
    rw [testBit_foldl_or_aux]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and,
      DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.middle, Finset.mem_biUnion, Finset.mem_univ]
    exact exists_congr fun c => (reachData_reps w c).1.2.2.1 u
  apply List.flatMap_congr
  intro a _
  apply List.filterMap_congr
  intro b _
  have hbank (x : Fin 17) :
      (Array.ofFn (fun i : Fin 17 => DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es i.val 4)).getD x.val ∅ = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es x.val 4 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left x.isLt, Option.getD_some]
  rw [hbank a, hbank b]
  have hra := (reachData_reps w a).2.1
  have hrb := (reachData_reps w b).2.1
  have hne : (((rd.l4.getD a.val 0 &&& midL) &&& rd.l4.getD b.val 0 != 0) ||
      ((rd.r3.getD a.val 0 &&& midR) &&& rd.r3.getD b.val 0 != 0)) = true ↔
      ((DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 4 ∩ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es b.val 4) ∩ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.middle es).Nonempty := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Finset.Nonempty, Finset.mem_inter,
      ne_zero_iff_exists_testBit, Nat.testBit_and, Bool.and_eq_true]
    constructor
    · rintro (⟨k, ⟨ha, hm⟩, hb⟩ | ⟨k, ⟨ha, hm⟩, hb⟩)
      · have hk : k < 56 := by by_contra h; rw [hra.2.2.2.1 k (by omega)] at ha; contradiction
        let l : Fin 56 := ⟨k, hk⟩
        exact ⟨nodeL k, ⟨(hra.2.1 l).mp ha, (hrb.2.1 l).mp hb⟩, (hmidL l).mp hm⟩
      · have hk : k < 29 := by by_contra h; rw [hra.2.2.2.2 k (by omega)] at ha; contradiction
        let u : Fin 29 := ⟨k, hk⟩
        exact ⟨17 + k, ⟨(hra.2.2.1 u).mp ha, (hrb.2.2.1 u).mp hb⟩, (hmidR u).mp hm⟩
    · rintro ⟨x, ⟨hxa, hxb⟩, hxm⟩
      have hlt := hra.1 x hxa
      by_cases h17 : x < 17
      · left
        let l : Fin 56 := ⟨x, by omega⟩
        have hnl : nodeL l.val = x := by simp [nodeL, l, h17]
        exact ⟨x, ⟨(hra.2.1 l).mpr (by simpa [hnl] using hxa), (hmidL l).mpr (by simpa [hnl] using hxm)⟩,
          (hrb.2.1 l).mpr (by simpa [hnl] using hxb)⟩
      · by_cases h46 : x < 46
        · right
          let u : Fin 29 := ⟨x - 17, by omega⟩
          have hxu : 17 + u.val = x := by dsimp [u]; omega
          exact ⟨u.val, ⟨(hra.2.2.1 u).mpr (by simpa [hxu] using hxa), (hmidR u).mpr (by simpa [hxu] using hxm)⟩,
            (hrb.2.2.1 u).mpr (by simpa [hxu] using hxb)⟩
        · left
          let l : Fin 56 := ⟨x - 29, by omega⟩
          have hnl : nodeL l.val = x := by simp [nodeL, l]; split_ifs <;> omega
          exact ⟨l.val, ⟨(hra.2.1 l).mpr (by simpa [hnl] using hxa), (hmidL l).mpr (by simpa [hnl] using hxm)⟩,
            (hrb.2.1 l).mpr (by simpa [hnl] using hxb)⟩
  change (if ((decide ((b.val + 17 - a.val) % 17 > 0) &&
        decide ((((b.val + 17 - a.val) % 17 : Nat) : ℚ) * turnCap < 1 - B17Unit22.RadialChord.tariff)) &&
        (((rd.l4.getD a.val 0 &&& midL) &&& rd.l4.getD b.val 0 != 0) ||
         ((rd.r3.getD a.val 0 &&& midR) &&& rd.r3.getD b.val 0 != 0))) = true
      then some (a, b) else none) =
    if (b.val + 17 - a.val) % 17 > 0 ∧
        (((b.val + 17 - a.val) % 17 : Nat) : ℚ) * turnCap < 1 - B17Unit22.RadialChord.tariff ∧
        ((DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 4 ∩ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es b.val 4) ∩ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.middle es).Nonempty
    then some (a, b) else none
  have hcond :
      ((decide ((b.val + 17 - a.val) % 17 > 0) &&
        decide ((((b.val + 17 - a.val) % 17 : Nat) : ℚ) * turnCap < 1 - B17Unit22.RadialChord.tariff)) &&
        (((rd.l4.getD a.val 0 &&& midL) &&& rd.l4.getD b.val 0 != 0) ||
         ((rd.r3.getD a.val 0 &&& midR) &&& rd.r3.getD b.val 0 != 0))) = true ↔
      ((b.val + 17 - a.val) % 17 > 0 ∧ (((b.val + 17 - a.val) % 17 : Nat) : ℚ) * turnCap < 1 - B17Unit22.RadialChord.tariff ∧
        ((DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 4 ∩ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es b.val 4) ∩ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.middle es).Nonempty) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hne, and_assoc]
  by_cases hc : ((b.val + 17 - a.val) % 17 > 0 ∧ (((b.val + 17 - a.val) % 17 : Nat) : ℚ) * turnCap < 1 - B17Unit22.RadialChord.tariff ∧
      ((DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es a.val 4 ∩ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.reach es b.val 4) ∩ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial.middle es).Nonempty)
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc]

/-! ## 4. Fast placements (lazy install + precomputed bank recipes/zipIdx + precomputed counts) -/

def bankRecipes : Array B17Unit22.Sector.Tariff.Recipe :=
  (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank.map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.Spec.recipe).toArray

def bankZipped : List (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.Spec × Nat) :=
  DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank.zipIdx

def countsArr (w : Central.Classification.SeventeenCentral.SourceRods.Word) : Array Int :=
  Array.ofFn fun j : Fin 10 => DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.counts w j.val

def shapeFast (w : Central.Classification.SeventeenCentral.SourceRods.Word) (cnt : Array Int) (s : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.Spec) (first : Nat) (rev : Bool) : Bool :=
  let runs := if rev then s.runs.reverse else s.runs
  let wEar := w.single && (first == 0 || decide (10 < first + runs.length))
  let pos := if rev then s.recipe.span - 1 - s.marked else s.marked
  decide ((wEar = true ↔ 0 < s.marked) ∧ (wEar = true → DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.mod17 (1 - DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.raw w first) = pos)) &&
    runs.zipIdx.all (fun p => decide ((p.1 : Int) = cnt.getD ((first + p.2) % 10) 0))

private theorem counts_mod10 (w : Central.Classification.SeventeenCentral.SourceRods.Word) (j : Nat) :
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.counts w j = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.counts w (j % 10) := by
  simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.counts]

private theorem shapeFast_eq (w : Central.Classification.SeventeenCentral.SourceRods.Word) (s : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.Spec) (first : Nat) (rev : Bool) :
    shapeFast w (countsArr w) s first rev = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.shape w s first rev := by
  unfold shapeFast DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.shape countsArr
  dsimp only
  refine congrArg (_ && ·) ?_
  apply List.all_congr rfl
  intro p
  congr 1
  have hm : (first + p.2) % 10 < 10 := Nat.mod_lt _ (by decide)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hm, Option.getD_some]
  simp only [← counts_mod10]

def placementsFastFrom (w : Central.Classification.SeventeenCentral.SourceRods.Word) (graph : List (Nat × Nat)) : List DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.Move :=
  let cnt := countsArr w
  bankZipped.flatMap fun (s, id) => (List.range 10).flatMap fun i =>
    [false, true].filterMap fun rev =>
      if shapeFast w cnt s i rev then
        let m := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.install w s id i rev
        if DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.validOn bankRecipes graph m then some m else none
      else none

theorem placementsFast_eq (w : Central.Classification.SeventeenCentral.SourceRods.Word) :
    placementsFastFrom w (rodsFast w) = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.placements w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank := by
  rw [rodsFast_eq]
  unfold placementsFastFrom DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.placements bankZipped bankRecipes
  apply List.flatMap_congr
  intro sp _
  apply List.flatMap_congr
  intro i _
  apply List.filterMap_congr
  intro rev _
  rw [shapeFast_eq]
  cases DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.shape w sp.1 i rev <;> simp

/-! ## 5. Fast network, check, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.closed, MarkedAddress.group, chartCheck -/

def networkFastFrom (w : Central.Classification.SeventeenCentral.SourceRods.Word) (graph : List (Nat × Nat)) (rd : ReachData) :=
  (((List.finRange 17).map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.baseline ++ (List.finRange 17).map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.backwards) ++
    (rawEdgesFastFrom rd ++ radialEdgesFastFrom rd)) ++
    (placementsFastFrom w graph).map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.edge

def networkFast (w : Central.Classification.SeventeenCentral.SourceRods.Word) :=
  networkFastFrom w (rodsFast w) (buildReachFrom (rowMasksOf w))

theorem networkFast_eq (w : Central.Classification.SeventeenCentral.SourceRods.Word) :
    networkFast w = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank := by
  unfold networkFast networkFastFrom DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network
  rw [rawEdgesFast_eq, radialEdgesFast_eq, placementsFast_eq]

def closedFast (w : Central.Classification.SeventeenCentral.SourceRods.Word) : Bool :=
  let m := DiskCovering.Exact.Root.IntegerDifferenceClosure.run (B := 17) (2 * Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale) (networkFast w)
  (List.finRange 17).any fun i =>
    decide (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet (2 * Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale) m i i < 0)

theorem closedFast_eq (w : Central.Classification.SeventeenCentral.SourceRods.Word) :
    closedFast w = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.closed w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank := by
  simp [closedFast, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.closed, networkFast_eq]

def metricCheckFast (w : Central.Classification.SeventeenCentral.SourceRods.Word) (book : List B17Unit22.VariableRadius.Ledger.Tariff) (R : Recipe) : Bool :=
  if decide (R.sites.Perm (R.path.map Hop.target) ∧ R.sites.length = R.path.length ∧ (R.path.map Hop.price).sum < 0) then
    let rm := rowMasksOf w
    let G := rodsFastFrom rm
    let ps := arcs R
    let g := if ps.any (fun p => p.2.anchor) then networkFastFrom w G (buildReachFrom rm) else []
    ps.all (fun (a, b) => if b.anchor then outer g a b else B17Unit22.VariableRadius.Ledger.edge book G (use a b))
  else false

theorem metricCheckFast_eq (w : Central.Classification.SeventeenCentral.SourceRods.Word) (book : List B17Unit22.VariableRadius.Ledger.Tariff) (R : Recipe) :
    metricCheckFast w book R = check w book R := by
  unfold metricCheckFast check
  by_cases ht : decide (R.sites.Perm (R.path.map Hop.target) ∧ R.sites.length = R.path.length ∧ (R.path.map Hop.price).sum < 0) = true
  · simp only [ht, ite_true, Bool.true_and]
    have hG : rodsFastFrom (rowMasksOf w) = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w := rodsFast_eq w
    have hg : networkFastFrom w (rodsFastFrom (rowMasksOf w)) (buildReachFrom (rowMasksOf w)) = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank := networkFast_eq w
    rw [hg, hG]
    by_cases ha : (arcs R).any (fun p => p.2.anchor) = true
    · simp [ha]
    · simp only [ha, Bool.false_eq_true, ite_false]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      apply forall₂_congr
      intro p hp
      have hna : p.2.anchor = false := by
        cases hpa : p.2.anchor with
        | false => rfl
        | true => exact absurd (List.any_eq_true.mpr ⟨p, hp, hpa⟩) ha
      simp [hna]
  · have hf : decide (R.sites.Perm (R.path.map Hop.target) ∧ R.sites.length = R.path.length ∧ (R.path.map Hop.price).sum < 0) = false :=
      Bool.eq_false_iff.mpr ht
    simp [hf]

end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric
