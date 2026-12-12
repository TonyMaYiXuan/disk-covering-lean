module

public import DiskCovering.N28.Lower.B16.K10.Core.Data
public import DiskCovering.N28.Lower.B16.K9.ShellGraph
public import Init.Data.BitVec.Lemmas
meta import DiskCovering.N28.Lower.B16.K10.Core.Data
meta import DiskCovering.N28.Lower.B16.K9.ShellGraph

@[expose] public section

/-! Ten labelled shell sites and two deep sites. At most two shell chords
are available. For each first-layer graph filter each possible deep link
before pairing the two neighbor sets. -/
namespace DiskCovering.N28.Lower.B16.K10.Core.TenCore
open Geometry.Basic (length)
open scoped BigOperators

abbrev Shell := Fin 10
abbrev Mask := Fin 1024
abbrev Chord := Shell × Shell

def has (m : Mask) (i : Shell) : Bool := m.val.testBit i.val
def encodeMask (f : Shell → Bool) : Mask :=
  ⟨(BitVec.ofBoolListLE (List.ofFn f)).toNat,by
    have h := (BitVec.ofBoolListLE (List.ofFn f)).isLt
    simpa using h⟩
@[simp] theorem encode_has (f : Shell → Bool) (i : Shell) : has (encodeMask f) i=f i := by
  simp only [has,encodeMask,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,Option.getD_some,dite_eq_left]

def around (i j : Shell) : Bool := decide (j=finRotate 10 i ∨ i=finRotate 10 j)
def chord (i j : Shell) : Chord := (min i j,max i j)
def chordNo (c : Chord) : Nat := 10*c.1.val+c.2.val+1

def candidates : List Chord := (List.finRange 10).flatMap fun i =>
  ((List.finRange 10).filter (fun j => decide (i<j) && !around i j)).map fun j => (i,j)
def chords : List (List Chord) := []::(candidates.flatMap fun x =>
  [x]::((candidates.filter (fun y => decide (chordNo x<chordNo y))).map (fun y => [x,y])))

theorem stencil (T : Finset Chord) (hnum : T.card≤2) (hmem : ∀ x∈T,x∈candidates) :
    ∃ cs∈chords,cs.toFinset=T := by
  have elt {x y : Chord} (hx : x∈T) (hy : y∈T) (hlt : chordNo x<chordNo y)
      (eq : T={x,y}) : ∃ cs∈chords,cs.toFinset=T := by
    refine ⟨[x,y],List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,hmem x hx,
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hmem y hy,decide_eq_true hlt⟩,rfl⟩)⟩),?_⟩
    simp [eq]
  by_cases h0 : T.card=0
  · exact ⟨[],List.mem_cons_self,by simp [Finset.card_eq_zero.mp h0]⟩
  by_cases h1 : T.card=1
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h1
    refine ⟨[x],List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,hmem x (by simp [hx]),List.mem_cons_self⟩),by simp [hx]⟩
  have h2 : T.card=2 := by omega
  obtain ⟨x,y,hne,eq⟩ := Finset.card_eq_two.mp h2
  have hc : chordNo x≠chordNo y := by
    intro h
    apply hne
    apply Prod.ext <;> apply Fin.ext
    all_goals unfold chordNo at h; have hx := x.2.isLt; have hy := y.2.isLt; omega
  rcases lt_or_gt_of_ne hc with h|h
  · exact elt (by simp [eq]) (by simp [eq]) h eq
  · exact elt (by simp [eq]) (by simp [eq]) h (eq.trans (Finset.pair_comm _ _))

def shellAdj (cs : List Chord) (i j : Shell) : Bool := around i j || cs.contains (chord i j)
def size (m : Mask) : Nat := (Finset.univ.filter (fun i : Shell => has m i=true)).card

def shellDeg (cs : List Chord) (i : Shell) : Nat :=
  (Finset.univ.filter fun j : Shell => shellAdj cs i j=true).card
def link (cs : List Chord) (m : Mask) (i : Shell) : Nat :=
  (Finset.univ.filter fun j : Shell => shellAdj cs i j=true ∧ has m j=true).card

structure CoreGraph where
  cs : List Chord
  dd : Bool
  a : Mask
  b : Mask
  deriving DecidableEq

def CoreGraph.mask (s : CoreGraph) (c : Fin 2) : Mask := if c=0 then s.a else s.b

def bit (t : Bool) : Nat := if t then 1 else 0
def CoreGraph.degree (s : CoreGraph) (i : Shell) : Nat := shellDeg s.cs i + bit (has s.a i) + bit (has s.b i)
def commonSS (cs : List Chord) (i j : Shell) : Nat := (Finset.univ.filter (fun x : Shell =>
  shellAdj cs i x=true ∧ shellAdj cs j x=true)).card
def bitPair (m : Mask) (i j : Shell) := bit (has m i && has m j)

def single (cs : List Chord) (dd : Bool) (m : Mask) : Bool :=
  decide (size m+bit dd=6 ∧ ∀ i,has m i=true → link cs m i≤2 ∧ 2≤link cs m i+bit dd)

/-- Exactly those shell neighbors with only one neighbor in the current
deep link must also be adjacent to the other deep vertex when they meet. -/
def needed (cs : List Chord) (m : Mask) : Mask :=
  encodeMask (fun i => has m i && decide (link cs m i=1))
def overlap (a b : Mask) : Mask := ⟨a.val &&& b.val,lt_of_le_of_lt Nat.and_le_left a.isLt⟩
@[simp] theorem has_overlap (a b : Mask) (i : Shell) : has (overlap a b) i=(has a i && has b i) := by
  simp [has,overlap,Nat.testBit_and]

def compatible (dd : Bool) (a b left right : Mask) : Bool :=
  !dd || decide (overlap a b=left ∧ overlap a b=right ∧ size (overlap a b)=2)

def finalCheck (s : CoreGraph) : Bool := decide
    ((∀ i,s.degree i≤5) ∧ ∀ i j : Shell,shellAdj s.cs i j=true →
      commonSS s.cs i j+bitPair s.a i j+bitPair s.b i j=(if around i j then 1 else 2))

def admissible (s : CoreGraph) : Prop :=
  s.cs∈chords ∧ s.a≤s.b ∧ single s.cs s.dd s.a=true ∧ single s.cs s.dd s.b=true ∧
  compatible s.dd s.a s.b (needed s.cs s.a) (needed s.cs s.b)=true ∧ finalCheck s=true

def options (cs : List Chord) (dd : Bool) : List (Mask×Mask) :=
  ((List.finRange 1024).filter (single cs dd)).map (fun m => (m,needed cs m))

def forLayer (cs : List Chord) (dd : Bool) : List CoreGraph :=
  let opts := options cs dd
  opts.flatMap fun x => (opts.filterMap fun y =>
    let s := CoreGraph.mk cs dd x.1 y.1
    if x.1≤y.1 && compatible dd x.1 y.1 x.2 y.2 && finalCheck s then some s else none)

def allCores : List CoreGraph := chords.flatMap (fun cs => forLayer cs false ++ forLayer cs true)

theorem complete (s : CoreGraph) (h : admissible s) : s∈allCores := by
  obtain ⟨hc,hab,ha,hb,hk,hf⟩ := h
  apply List.mem_flatMap.mpr
  refine ⟨s.cs,hc,?_⟩
  have mem (m) (hm : single s.cs s.dd m=true) : (m,needed s.cs m)∈options s.cs s.dd :=
    List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨List.mem_finRange m,hm⟩,rfl⟩
  have hh : s∈forLayer s.cs s.dd :=
    List.mem_flatMap.mpr ⟨(s.a,needed s.cs s.a),mem _ ha,List.mem_filterMap.mpr
      ⟨(s.b,needed s.cs s.b),mem _ hb,by simp [hab,hk,hf]⟩⟩
  cases he : s.dd
  · exact List.mem_append_left _ (he ▸ hh)
  · exact List.mem_append_right _ (he ▸ hh)

def key (s : CoreGraph) : Nat :=
  ((bit s.dd*1024+s.a.val)*1024+s.b.val)*10000+
    (s.cs[0]?.map chordNo).getD 0*100+(s.cs[1]?.map chordNo).getD 0

structure Row where
  key : Nat
  graph : Nat
  shift : Fin 16
  reverse : Bool
  raw : Fin 28 → Fin 28

def readFin (n : Nat) : Exact.Certificate.CompactData.Reader (Fin n) := fun c => do
  let (k,c) ← Exact.Certificate.CompactData.readNat c
  if h : k<n then return (⟨k,h⟩,c) else none

def readRow : Exact.Certificate.CompactData.Reader Row := fun c => do
  let (k,c) ← Exact.Certificate.CompactData.readNat c
  let (g,c) ← Exact.Certificate.CompactData.readNat c
  let (p,c) ← readFin 16 c
  let (b,c) ← readFin 2 c
  let (sites,c) ← Exact.Certificate.CompactData.readMany (readFin 28) 28 c
  let table := sites.toArray
  return (⟨k,g,p,decide (b.val=1),fun j => table.getD j.val 0⟩,c)

def rows : List Row := (Exact.Certificate.CompactData.parse Data.payload (Exact.Certificate.CompactData.readList readRow)).getD []
theorem original_count : rows.length=195 := by native_decide

/-- One fixed reading per possible labelled source. The only comparison is an
ordinary sort of the numeric keys after local incidence filtering. -/
private theorem coverage : ((allCores.map key).mergeSort (fun a b => decide (a≤b)))=rows.map Row.key := by native_decide

theorem at_source (s : CoreGraph) (h : admissible s) : ∃ r∈rows,r.key=key s := by
  apply List.mem_map.mp
  rw [←coverage,List.mem_mergeSort]
  exact List.mem_map_of_mem (complete s h)

end DiskCovering.N28.Lower.B16.K10.Core.TenCore
