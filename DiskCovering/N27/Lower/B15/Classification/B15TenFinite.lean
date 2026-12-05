module

public import DiskCovering.N27.Lower.B15.Classification.B15TenLeftMaskSound
public import DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks
public import DiskCovering.N27.Lower.B15.Residual.B15TenAnnulus
public import DiskCovering.N27.Lower.B15.Residual.AdditionalOrdinary.TwoDeep.Catalog
public import DiskCovering.N27.Lower.B15.Residual.OrdinaryActual

@[expose] public section

/-! Full finite B15/k10/d2/a0 census.  Sources retain their exact scope;
literal path certificates and ordinary prices share one required-edge
interface.  TwoDeepGraph.reconstruct_exact is the only central compression.
-/
namespace DiskCovering.N27.Classification.B15TenFinite
open Residual B15TenRelabel B15TenAnnulus Exact.TwoDeepGraph
open BoundarySourceRealization
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 65536

inductive Kind (p : ℕ) where
  | legacy : Fin 574 → Kind p
  | ordinary : Fin 1118 → Kind p
  | path : Fin p → Kind p
  deriving DecidableEq, Repr

structure Source (p : ℕ) where
  kind : Kind p
  relative : B15TenRelabel.Data
  center : Fin 27 → Fin 27
  required : List (Fin 27 × Fin 27)

def Source.data {p : ℕ} (s : Source p) (paths : Fin p → ActualPathFarkas.Certificate 15) : Residual.Data :=
  match s.kind with
  | .legacy i => B15Ordinary.allData i
  | .ordinary i => AdditionalOrdinary.B15TwoDeep.data i
  | .path i => (paths i).data

/-- Physical face arms in source order, with one running weight address per row. -/
@[noinline] def faceArmRows (d : Residual.Data) : Array (List ℕ) := Id.run do
  let weights := d.weights.toArray
  let mut offset := 0
  let mut rows := #[]
  for face in d.geometry.faces do
    let active := (face.zipIdx.filter fun vi =>
      !d.positiveScope || decide (0 < (weights[offset + vi.2]?).getD 0)).map Prod.fst
    rows := rows.push active
    offset := offset + face.length
  return rows

def Source.mapping {p : ℕ} (s : Source p) (paths : Fin p → ActualPathFarkas.Certificate 15) :
    SourceGraphMap.Map 27 :=
  let rows := faceArmRows (s.data paths)
  { center := fun v => s.center (BoundarySourceRealization.label v)
    image := fun f j =>
      let vs := (rows[f]?).getD []
      s.center (BoundarySourceRealization.label (vs.getD j.val (vs.getD 0 0))) }
def Source.faces {p : ℕ} (s : Source p) : Finset (Finset ℕ) :=
  s.required.toFinset.image (fun p => {p.1.val,p.2.val})
def Source.check {p : ℕ} (s : Source p) (paths : Fin p → ActualPathFarkas.Certificate 15) : Bool :=
  B15B16FramedMapChecks.check (s.mapping paths)
    (B15B16FramedMapChecks.canonical (owner s.relative) s.faces) (s.data paths)

private def toOwnerDihedral (r : B15TenRelabel.Data) : Exact.BoundaryDihedral.Data 15 10 :=
  ⟨r.ownerReverse, r.ownerBase, r.shellReverse, r.shellBase⟩

theorem Source.mapping_checked {p : ℕ} (s : Source p)
    (paths : Fin p → ActualPathFarkas.Certificate 15) (hs : s.check paths=true)
    (r : B15TenRelabel.Data) :
    (s.mapping paths).check (faceGraph (ownerEquiv r) (frame (compose r s.relative)) s.faces)
      (s.data paths)=true :=
  B15B16FramedMapChecks.check_target (s.mapping paths) (s.data paths) (owner s.relative)
    s.faces (ownerEquiv r) (toBoundary (compose r s.relative))
    (Exact.BoundaryDihedral.owner_compose (by decide) (toOwnerDihedral r)
      (toOwnerDihedral s.relative)) hs

def annulusAdj (w : Fin 2967) (e : EarChoice) (a b : Fin 27) : Bool :=
  decide (a≠b ∧ ∃ f∈annulus w e,a.val∈f ∧ b.val∈f)
def adjacency (w : Fin 2967) (e : EarChoice) (d : Exact.TwoDeepGraph.Data 10)
    (a b : Fin 27) : Bool :=
  if ha : 15≤a.val then
    if hb : 15≤b.val then d.adj ⟨a.val-15,by have := a.isLt;omega⟩
      ⟨b.val-15,by have := b.isLt;omega⟩
    else annulusAdj w e a b
  else annulusAdj w e a b
def Source.supported {p : ℕ} (s : Source p) (w : Fin 2967) (e : EarChoice)
    (d : Exact.TwoDeepGraph.Data 10) : Bool :=
  s.required.all (fun p => decide (p.1=p.2) || adjacency w e d p.1 p.2)

def shellOnly (s : Fin 10 → Fin 10 → Bool) : Exact.TwoDeepGraph.Data 10 :=
  ⟨s,fun _ => false,fun _ => false,false⟩
def rimOnly : Exact.TwoDeepGraph.Data 10 := shellOnly rim
def singleChord (a b : Fin 10) : Exact.TwoDeepGraph.Data 10 :=
  shellOnly (fun x y => rim x y || decide ((x=a ∧ y=b) ∨ (x=b ∧ y=a)))
def earIndex : EarChoice → Fin 16
  | none => 0
  | some a => ⟨a.val+1,by have := a.isLt;omega⟩

structure Table (p n m : ℕ) where
  paths : Fin p → ActualPathFarkas.Certificate 15
  source : Fin n → Source p
  wordEarly : Fin 2967 → List (Fin n)
  outerEarly : Fin 2967 → Fin 16 → List (Fin n)
  slot : Fin 2967 → Fin 16 → Option (Fin m)
  word : Fin m → Fin 2967
  ear : Fin m → EarChoice
  chordCount : Fin m → Fin 14
  chord : Fin m → Fin 13 → Fin 10 × Fin 10
  blocked : Fin m → List ((Fin 10 × Fin 10) × Fin n)
  late : Fin m → List (Fin n)

variable {p n m : ℕ}
def Table.frontCovered (t : Table p n m) (w : Fin 2967) (e : EarChoice) : Bool :=
  ((t.wordEarly w)++(t.outerEarly w (earIndex e))).any
    (fun i => (t.source i).supported w e rimOnly)
def Table.frontCheck (t : Table p n m) (w : Fin 2967) : Bool := decide (
  ∀ e : EarChoice,GoodSupport (present e) w → t.frontCovered w e=true ∨
    ∃ s : Fin m,t.slot w (earIndex e)=some s ∧ t.word s=w ∧ t.ear s=e)

def AllowedChord (w : Fin 2967) (e : EarChoice) (a b : Fin 10) : Prop :=
  a<b ∧ rim a b=false ∧ Disjoint (near w e a) (near w e b) ∧
    ∀ i∈near w e a,∀ j∈near w e b,ShortPaths.cyclicSpan i j≤5
instance (w : Fin 2967) (e : EarChoice) (a b : Fin 10) : Decidable (AllowedChord w e a b) :=
  decidable_of_iff ((decide (a < b ∧ rim a b = false ∧ Disjoint (near w e a) (near w e b)) &&
    (near w e a).checkAll (fun i => (near w e b).checkAll (fun j =>
      decide (ShortPaths.cyclicSpan i j ≤ 5)))) = true)
    (by simp [AllowedChord, Bool.and_eq_true, and_assoc])

def blockedChord {n : ℕ} (rows : List ((Fin 10 × Fin 10) × Fin n)) (a b : Fin 10) : Bool :=
  rows.any (fun z => decide (z.1 = (a,b)))

private theorem blockedChord_sound {n : ℕ} (rows : List ((Fin 10 × Fin 10) × Fin n))
    (a b : Fin 10) (h : blockedChord rows a b = true) : ∃ j : Fin n, ((a,b),j) ∈ rows := by
  obtain ⟨⟨pair,j⟩, hm, hpair⟩ := List.any_eq_true.mp h
  have he : pair = (a,b) := of_decide_eq_true hpair
  exact ⟨j, he ▸ hm⟩

def Table.formatAt (t : Table p n m) (s : Fin m) : Bool :=
  decide (∀ a b, AllowedChord (t.word s) (t.ear s) a b →
    (∃ i : Fin 13, i.val < (t.chordCount s).val ∧ t.chord s i = (a,b)) ∨
    blockedChord (t.blocked s) a b = true) &&
  (t.blocked s).all (fun z =>
    (t.source z.2).supported (t.word s) (t.ear s) (singleChord z.1.1 z.1.2))

def Table.formatCheck (t : Table p n m) : Bool := (List.finRange m).all t.formatAt

theorem Table.format_sound (t : Table p n m) (h : t.formatCheck = true) :
    (∀ s a b, AllowedChord (t.word s) (t.ear s) a b →
      (∃ i : Fin 13, i.val < (t.chordCount s).val ∧ t.chord s i = (a,b)) ∨
      (∃ j : Fin n, ((a,b),j) ∈ t.blocked s)) ∧
    (∀ s z, z ∈ t.blocked s →
      (t.source z.2).supported (t.word s) (t.ear s) (singleChord z.1.1 z.1.2) = true) := by
  have each (s : Fin m) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp h s (List.mem_finRange s))
  constructor
  · intro s a b hc
    rcases (of_decide_eq_true (each s).1) a b hc with hl | hr
    · exact Or.inl hl
    · exact Or.inr (blockedChord_sound (t.blocked s) a b hr)
  · intro s z hz
    exact List.all_eq_true.mp (each s).2 z hz

def Table.selected (t : Table p n m) (s : Fin m) (flags : Fin 8192) (i : Fin 13) : Bool :=
  decide (i.val<(t.chordCount s).val) && mask flags i
def Table.shell (t : Table p n m) (s : Fin m) (flags : Fin 8192)
    (a b : Fin 10) : Bool :=
  rim a b || decide (∃ i : Fin 13,t.selected s flags i=true ∧
    (t.chord s i=(a,b) ∨ t.chord s i=(b,a)))
def Table.skeletonGood (t : Table p n m) (s : Fin m) (flags : Fin 8192) : Prop :=
  (∀ i j : Fin 13,t.selected s flags i=true → t.selected s flags j=true →
    ¬Crossing (t.chord s i).1 (t.chord s i).2 (t.chord s j).1 (t.chord s j).2) ∧
  (∀ a b : Fin 10,t.shell s flags a b=true →
    (thirds (t.shell s flags) a b).card≤target a b)
instance (t : Table p n m) (s : Fin m) (flags : Fin 8192) :
    Decidable (t.skeletonGood s flags) := by unfold Table.skeletonGood;infer_instance

abbrev NoSplitAt := B15TenLeftMasks.NoSplitAt

def Table.coreGood (t : Table p n m) (s : Fin m) (flags : Fin 8192)
    (d : Exact.TwoDeepGraph.Data 10) : Prop :=
  IncidenceValid d ∧
  (∀ i : Fin 13,t.selected s flags i=true →
    NoSplitAt (t.chord s i) d.left ∧ NoSplitAt (t.chord s i) d.right) ∧
  4≤leftDegree d ∧ 4≤rightDegree d ∧
  (∀ j : Fin 10,4≤(near (t.word s) (t.ear s) j).card+shellDegree d j)
instance (t : Table p n m) (s : Fin m) (flags : Fin 8192)
    (d : Exact.TwoDeepGraph.Data 10) : Decidable (t.coreGood s flags d) := by
  unfold Table.coreGood
  infer_instance
def Table.covered (t : Table p n m) (s : Fin m) (d : Exact.TwoDeepGraph.Data 10) : Bool :=
  (t.late s).any (fun i => (t.source i).supported (t.word s) (t.ear s) d)
theorem widthBound (width : Fin 14) : 2^width.val ≤ 8192 := by
  have hb : ∀ n : Fin 14, 2^n.val ≤ 8192 := by decide
  exact hb width

def widenFlags (width : Fin 14) (code : Fin (2^width.val)) : Fin 8192 :=
  ⟨code.val, lt_of_lt_of_le code.isLt (widthBound width)⟩

def restrictFlags (width : Fin 14) (f : Fin 8192) : Fin (2^width.val) :=
  encodeMask14 (k := width.val) (by have := width.isLt; omega)
    (fun j : Fin width.val => mask (k := 13) f ⟨j.val, by have := j.isLt; have := width.isLt; omega⟩)

theorem selected_restrict (t : Table p n m) (s : Fin m) (flags : Fin 8192) :
    t.selected s (widenFlags (t.chordCount s) (restrictFlags (t.chordCount s) flags)) =
      t.selected s flags := by
  funext i
  by_cases hi : i.val < (t.chordCount s).val
  · let j : Fin (t.chordCount s).val := ⟨i.val, hi⟩
    have h := congrFun (mask_encode14 (k := (t.chordCount s).val)
      (by have := (t.chordCount s).isLt; omega)
      (fun z => mask (k := 13) flags ⟨z.val, by have := z.isLt; have := (t.chordCount s).isLt; omega⟩)) j
    simp only [Table.selected, decide_eq_true hi, Bool.true_and]
    unfold mask at h ⊢
    dsimp only [widenFlags, restrictFlags, j] at h ⊢
    exact h
  · simp only [Table.selected, decide_eq_false hi, Bool.false_and]

theorem shell_congr (t : Table p n m) (s : Fin m) {u v : Fin 8192}
    (h : t.selected s u = t.selected s v) : t.shell s u = t.shell s v := by
  funext a b
  simp only [Table.shell, h]

theorem noSplitAt_of_unsplit {d : Exact.TwoDeepGraph.Data 10} {x : Fin 10 → Bool}
    (hu : Unsplit d.shell x) (a b : Fin 10) (hab : d.shell a b=true) : NoSplitAt (a,b) x := by
  rintro ⟨⟨c,hac,hcb,hc⟩,⟨v,hv,hx⟩⟩
  apply hu a b c v ?_ hab ⟨hc,hx⟩
  rcases hv with hva|hbv
  · exact Or.inr (Or.inr (Or.inr ⟨hva,hac,hcb⟩))
  · exact Or.inl ⟨hac,hcb,hbv⟩

end DiskCovering.N27.Classification.B15TenFinite
