module

public import DiskCovering.Exact.Root.IntegerDifferenceClosure
public import Mathlib.Algebra.Field.Rat
public import DiskCovering.N29.Lower.B15.Four.CrossedRing
public import DiskCovering.N29.Lower.B16.K11.WordFaces
public import DiskCovering.N29.Lower.B16.RingElevenPair
public import DiskCovering.N29.Lower.Classification.OriginalAnchorPathBounds
public import DiskCovering.N29.Lower.B16.K11.Search
public import DiskCovering.N29.Lower.B16.K11.CellData
public import DiskCovering.N29.Lower.B16.K10.Joint
public import DiskCovering.N29.Lower.B16.K11.CatalogPoses
public import DiskCovering.N29.Lower.Classification.OriginalFaceArea
public import DiskCovering.N29.Lower.B16.K11.PortRows
public import DiskCovering.N29.Lower.Residual.Twelve.AreaForm
public import DiskCovering.N29.Lower.B16.DeepFourTax
public import DiskCovering.N29.Lower.Classification.OriginalSmallStar

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Crossed
def rate : ℚ:=146/5
def ceiling : ℚ:=8321/500
def mean : ℚ:=647/125
def fuel : Nat:=15
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Crossed
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price
def profileFloor : Nat→Nat→Nat→Nat
  | 1,5,0=>11516
  | 3,4,0=>12000
  | 4,2,1=>12787
  | 5,3,0=>12484
  | 6,1,1=>13271
  | 7,2,0=>12971
  | 8,0,1=>13755
  | 9,1,0=>13459
  | 11,0,0=>13946
  | _,_,_=>0
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular

def anchor (j : Fin 16) : Node:=⟨j.val,by omega⟩
def center (j : Site) : Node:=⟨16+j.val,by omega⟩
def face (j : Fin 27) : Node:=⟨43+j.val,by omega⟩
def inn (j : S) :=center (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j)
def own (j : Fin 16) :=center (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=11) j)
def apex (w : S→Nat) (j : Fin 16) :=inn (support w j)
namespace Direct

def pairs : List (Fin 16 × Fin 16):=(List.finRange 16).flatMap (fun i=>((List.finRange 16).filter (fun j=>decide (i<j))).map (fun j=>(i,j)))

end Direct

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (Two)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm)

open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B17.K10.Classification.SeventeenTen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven Geometry.Rod.TwoLayerBoundaryCount
def coreRadius : ℚ := (7-B18.Classification.Eighteen.Chord.q)/B18.Classification.Eighteen.Chord.q

noncomputable section
open scoped Classical
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)}

theorem deepRadius (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (core : Two D Q)
    {i j : Fin n} (di : i∈B15.Classification.FifteenOuter.deep D Q) (dj : j∈B15.Classification.FifteenOuter.deep D Q) (ne : i≠j)
    (edge : j∈neighbors D.labels.1 i) : sqNorm (d i) ≤ (coreRadius:ℝ)^2 := by
  rw [core.labels,Finset.mem_insert,Finset.mem_singleton] at di dj
  have xy : core.y∈neighbors D.labels.1 core.x := by
    rcases di with hx|hy <;> rcases dj with kx|ky <;> subst i <;> subst j
    · exact (ne rfl).elim
    · exact edge
    · exact neighbor_symm edge
    · exact (ne rfl).elim
  have order := core.pair.1
  have upper : length (scaled d core.y) ≤ 7-(B18.Classification.Eighteen.Chord.q:ℝ) := by
    by_cases small : length (scaled d core.x) ≤ (eccentricity:ℝ)
    · have rod := DiskCovering.N29.Lower.Classification.Eighteen.edge_length D M.covering xy
      have tri := length_vsub_triangle (d core.y) (d core.x) (0,0)
      rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (d core.y) _] at tri
      rw [B17.K10.Classification.SeventeenTen.radial] at small ⊢
      norm_num [eccentricity,B18.Classification.Eighteen.Chord.q,Root.cap] at cap small ⊢
      linarith only [rod,tri,small,cap]
    · have hi := (core.pair.2.2.2 (lt_of_not_ge small)).2
      norm_num [B17.K10.Classification.SeventeenTen.shellR,B18.Classification.Eighteen.Chord.q] at hi ⊢
      linarith only [hi]
  have hi : length (scaled d i) ≤ 7-(B18.Classification.Eighteen.Chord.q:ℝ) := by
    rcases di with hx|hy
    · simpa only [hx] using order.trans upper
    · simpa only [hy] using upper
  rw [B17.K10.Classification.SeventeenTen.radial] at hi
  have bound : length (d i) ≤ (coreRadius:ℝ) := by
    norm_num [coreRadius,B18.Classification.Eighteen.Chord.q] at hi ⊢
    linarith only [hi]
  simpa only [length_sq] using pow_le_pow_left₀ (length_nonneg _) bound 2

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct

open scoped Classical

abbrev T := Array (Array Int)
abbrev scale : Int := 10 ^ 9
abbrev boundInt := DiskCovering.N29.Lower.Classification.SeventeenTen.FanLength.ZeroSource.Window.boundInt
abbrev box := Exact.Root.IntegerDifferenceClosure.matrixOfFn (B := 16)
abbrev get (t : T) (i j : Fin 16) := Exact.Root.IntegerDifferenceClosure.matrixGet (2 * scale) t i j

def endsAt (i : Fin 16) : Finset Site := {DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite i, DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (i + 1)}

def faces (w : S → Nat) : Finset (Finset Site) :=
  (Finset.univ : Finset (Fin 27)).image fun t =>
    let f := (table w).get t
    {f.1, f.2.1, f.2.2}

def enlarge (fs : Finset (Finset Site)) (reached : Finset Site) :=
  reached ∪ fs.biUnion (fun f => if Disjoint reached f then ∅ else f)

def reach (fs : Finset (Finset Site)) (i : Fin 16) : Nat → Finset Site
  | 0 => endsAt i
  | k + 1 => enlarge fs (reach fs i k)

def firstIntersection (sets : Array (Finset Site)) (j : Fin 16) :=
  (List.finRange 4).find? (fun k => decide (¬ Disjoint (sets.getD k.val ∅) (endsAt j)))

def radius (k : Option (Fin 4)) := k.elim scale boundInt

def short (w : S → Nat) : T :=
  let fs := faces w
  Array.ofFn fun i : Fin 16 =>
    let sets := Array.ofFn (fun k : Fin 4 => reach fs i k.val)
    Array.ofFn fun j : Fin 16 => radius (firstIntersection sets j)

theorem short_entry (w : S → Nat) (i j : Fin 16) :
    get (short w) i j = radius (firstIntersection
      (Array.ofFn (fun k : Fin 4 => reach (faces w) i k.val)) j) := by
  simp [short, get, Exact.Root.IntegerDifferenceClosure.matrixGet, i.isLt, j.isLt]

def wrap (i j : Fin 16) : Int := if j.val < i.val then scale else 0

def initial : T := box fun i j =>
  if i = j then 0
  else if j = i + 1 then 71150021 - wrap i j
  else if i = j + 1 then wrap j i
  else 2 * scale

def narrow (s m : T) : T := box fun i j =>
  let x := get m i j
  if i < j then
    let c := get s i j
    if c < x ∧ x < scale - c then c else x
  else if j < i then
    let c := get s j i
    if c < -x ∧ -x < scale - c then c - scale else x
  else x

def close (m : T) := Exact.Root.IntegerDifferenceClosure.closeFrom 16 (2 * scale) m

def pass (s : T) : Nat → T
  | 0 => close initial
  | k + 1 =>
    let old := pass s k
    let tight := narrow s old
    if tight = old then old else close tight

def upper (m : T) (i j : Fin 16) : ℚ := (get m i j : ℚ) / (scale : ℚ)

def lower (m : T) (i j : Fin 16) : ℚ := -(get m j i : ℚ) / (scale : ℚ)

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk

def template (i : Nat) := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.unpack (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.codes[i]?.getD 0)
def pos (i : Fin 44) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.Pose := (⟨i.val/4,by omega⟩,decide (i.val%4≥2),decide (i.val%2=1))
def inv (p : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.Pose) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.Pose :=
  (if p.2.1 then p.1 else ⟨(11-p.1.val)%11,by omega⟩,p.2.1,p.2.2)
def bitFace (f : Face) := f.sum (fun i=>2^i.val)
def rankMap : Array Nat := (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.triples.zipIdx).foldl (fun a row=>a.setIfInBounds (bitFace row.1) row.2) (Array.replicate 8192 286)
def valueTable (p : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.Pose) : Array Nat := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.triples.foldl (fun a f=>
  let k:=rankMap[bitFace (f.map (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.embedding (inv p)))]?.getD 286
  a.setIfInBounds (bitFace f) (if k<286 then 2^(285-k) else 0)) (Array.replicate 8192 0)
def tables : Vector (Array Nat) 44 := Vector.ofFn (fun i=>valueTable (pos i))
def fingerprint (s : Complex) (table : Array Nat) := s.sum (fun f=>table[bitFace f]?.getD 0)
def canonical (s : Complex) := (List.finRange 44).foldl (fun pair i=>
  let key:=fingerprint s (tables.get i)
  if pair.1<key then (key,i) else pair) (0,(0:Fin 44))
def keys : Array Nat := Array.ofFn fun j : Fin 2574=>fingerprint (template j.val) (tables.get 0)
-- The original graph list orders the sorted triple ranks lexicographically; keys descend.
def seek (target : Nat) : Nat→Nat→Nat→Option Nat
  | 0,_,_=>none
  | n+1,lo,hi=>if lo≥hi then none else
    let j:=(lo+hi)/2
    let m:=keys[j]?.getD 0
    if m=target then some j else if target<m then seek target n (j+1) hi else seek target n lo j
def candidate (s : Complex) : Option (Nat × DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.Pose) :=
  let pick:=canonical s
  (seek pick.1 13 0 2574).map (fun j=>(j,pos pick.2))
def verifyCandidate (s : Complex) : Option (Nat × DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.Pose) → Bool
  | none => false
  | some (j,p) => decide (j<2574 ∧ (template j).image (fun f : Face => f.map (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.embedding p))=s)
def located (s : Complex) := verifyCandidate s (candidate s)

def Matches (s : Complex) := ∃ (k : Fin 2574) (p : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.Pose),DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.moved (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.codes[k.val]?.getD 0) p=s

private theorem verifyCandidate_sound {s : Complex} (entry : Option (Nat × DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.Pose))
    (hit : verifyCandidate s entry=true) : Matches s := by
  cases entry with
  | none => contradiction
  | some entry =>
    obtain ⟨j,p⟩:=entry
    unfold verifyCandidate at hit
    obtain ⟨bound,h⟩:=of_decide_eq_true hit
    exact ⟨⟨j,bound⟩,p,by simpa only [template,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Catalog.moved] using h⟩

theorem located_sound {s : Complex} (hit : located s=true) : Matches s :=
  verifyCandidate_sound (candidate s) hit
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint
open Geometry.Basic (cross length)

open K10.Classification.SixteenRingCore.TenJoint (Row Group Leg Form)
open Exact.Certificate.CompactData DiskCovering.Energy.Schur.Exact.HermitianSchur
abbrev Hub := K10.Classification.SixteenRingCore.TenJoint.Node

def readQ : Reader ℚ := fun c => do
  let (a,c) ← readInt c
  let (d,c) ← readNat c
  guard (0 < d)
  return ((a : ℚ) / d,c)

def readNode : Reader Hub := fun c => do
  let (a,c) ← readNat c
  if h : a < 96 then return (⟨a,h⟩,c) else none

def readTerm : Reader (ℚ × Atom 96) := fun c => do
  let (k,c) ← readNat c
  let (a,c) ← readNode c
  let (b,c) ← readNode c
  let (q,c) ← readQ c
  let atom : Atom 96 ← match k with
    | 0 => if a = b then some (.norm a) else none
    | 1 => if a ≠ b then some (.rod a b) else none
    | 2 => if a ≠ b then some (.cross a b) else none
    | _ => none
  return ((q,atom),c)

def readGroup : Reader Group := fun c => do
  let (q,c) ← readQ c
  let (ts,c) ← readList readTerm c
  return (⟨ts,q⟩,c)

def readLeg : Reader Leg := fun c => do
  let (a,c) ← readNode c
  let (b,c) ← readNode c
  let (q,c) ← readQ c
  let (w,c) ← readNat c
  guard (a ≠ b ∧ 0 < q ∧ 0 < w)
  return (⟨a,b,q,w⟩,c)

def readPaid (groups : Array Group) : Reader (Group × Nat) := fun c => do
  let (id,c) ← readNat c
  let (w,c) ← readNat c
  let g ← groups[id]?
  guard (0 < w)
  return ((g,w),c)

def readRow (groups : Array Group) : Reader Row := fun c => do
  let (k,c) ← readNat c
  let (word,c) ← readList readNat c
  let (tag,c) ← readList readNat c
  let (n,c) ← readNat c
  let (den,c) ← readNat c
  guard (k < 10 ∧ 0 < word.length ∧ word.length ≤ 11 ∧ word.sum ≤ 16 ∧
    (k ≥ 2 → word.length = 11 ∧ word.sum = 16) ∧ 16 ≤ n ∧ n ≤ 96 ∧ 0 < den)
  let (rods,c) ← readList readLeg c
  let (diag,c) ← readMany readInt 16 c
  let (fees,c) ← readList (readPaid groups) c
  return (⟨k, word, tag, n, den, rods, diag.toArray, fees⟩,c)

def readRows : Reader (List Row) := fun c => do
  let (groups,c) ← readArray readGroup c
  readList (readRow groups) c

def checkBlock (p : Payload) (count : Nat) : Bool :=
  match parse p readRows with
  | none => false
  | some rows => decide (rows.length = count) && rows.all K10.Classification.SixteenRingCore.TenJoint.checkRow

theorem checked_row {p : Payload} {count : Nat} {rows : List Row} (ok : checkBlock p count = true)
    (decoded : parse p readRows = some rows) {row : Row} (mem : row ∈ rows) :
    K10.Classification.SixteenRingCore.TenJoint.checkRow row = true := by
  have h : (decide (rows.length = count) && rows.all K10.Classification.SixteenRingCore.TenJoint.checkRow) = true := by
    simpa only [checkBlock,decoded] using ok
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ mem

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (Two)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Marked Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}
private theorem realizePatch (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=11)
    {v o : Fin 11→Fin n} (lab : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (third : InnerThirds D.labels.1 Q v) (inc : RingIncidence D.labels.1 Q v) :
    ∃ P' : ShellPatch (positiveOwners d) Q D.labels.1,∃ sz : P'.size=11,
      ∀ i : Fin 11,P'.vertices (finCongr sz.symm i)=v i := by
  choose x xq obs using third
  have q (i : Fin 11) : v i∈Q := (Finset.mem_filter.mp (lab.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))).1
  let patch : ShellPatch (positiveOwners d) Q D.labels.1 :=
    { size:=11,size_ge:=by decide,vertices:=⟨v,lab.1⟩,vertex_set:=lab.2.1,
      inside:=fun j=>{v j,v (finRotate 11 j),x j},
      inside_mem:=fun j=>Finset.mem_filter.mpr ⟨obs j,Finset.insert_subset_iff.mpr ⟨q j,Finset.insert_subset_iff.mpr
        ⟨q (finRotate 11 j),Finset.singleton_subset_iff.mpr (xq j)⟩⟩⟩,
      inside_edge:=fun _=>by simp,
      supporter:=o,genuine_owner:=lab.2.2.1,outside:=lab.2.2.2,incidence:=inc,
      face_count:=by simpa only [hs] using P.face_count,edge_count:=by simpa only [hs] using P.edge_count }
  exact ⟨patch,rfl,fun _=>rfl⟩

theorem actual_flag {P : ShellPatch (positiveOwners d) Q D.labels.1} (L : Labels D Q P) : Flag L.faces L.edges := by
  intro i j k a b c
  have link {i j : Fin 13} (e : ({i,j}:Finset (Fin 13))∈L.edges) : L.core j∈neighbors D.labels.1 (L.core i) :=
    mem_neighbors.mpr (by simpa using (Finset.mem_filter.mp e).2)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using original_three D (link a) (link b) (link c)⟩

theorem rim_present (L : Labels D Q P) (sz : P.size=11) : Catalog.boundary⊆L.edges := by
  intro e m
  have raw:=(rim_iff L sz e).mpr m
  obtain ⟨j,_,bound⟩:=Finset.mem_image.mp raw
  have diff : P.vertices j≠P.vertices (finRotate P.size j) := by
    apply P.vertices.injective.ne
    have z {b : ℕ} (s : b=11) (i : Fin b) : i≠finRotate b i := by subst b;fin_cases i <;> decide
    exact z sz j
  have source:=adjacent_of_face (P.outside j) diff (by simp) (by simp)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [←bound];exact mem_neighbors.mp source⟩


structure Realization (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) where
  patch : ShellPatch (positiveOwners d) Q D.labels.1
  eleven : patch.size=11
  names : Labels D Q patch
  rules : Disk.required names.faces

theorem original_rules (D : PhysicalDiagram d mark r) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=16) (hn : n=29)
    (hs : P.size=11) (q : Q.card=13) (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (core : Two D Q) :
    Nonempty (Realization D Q) :=by
  obtain ⟨v,o,a,lab,geom,_,third,inc,_⟩:=original_with_oriented_incidence D A cap (by omega) (P.size_eq.symm.trans hs)
  obtain ⟨R,sz,real⟩:=realizePatch P hs lab third inc
  obtain ⟨L⟩:=labels D R q
  obtain ⟨count,edges⟩:=L.counts sz q
  have at_rim {i : Fin 13} {x : Fin 11} (id : i.val=x.val) : L.core i=v x := by
    let j:=finCongr sz.symm x
    have e : i=⟨j.val,by have:=j.isLt;omega⟩ := Fin.ext id
    rw [e];exact (L.shell_at j).trans (real x)
  have restrict {i j : Fin 13} (diff : i≠j) (edge : L.core j∈neighbors D.labels.1 (L.core i)) : allowed i j := by
    refine ⟨diff,fun x y hx hy=>?_⟩
    rw [at_rim hx,at_rim hy] at edge
    exact Chord.short M W cap lab geom (by omega) edge
  have triangle {f : Finset (Fin 13)} (h : f∈L.faces) : f∈admissible := by
    have orig:=(Finset.mem_filter.mp h).2
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · rw [all_triples]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simpa using (D.incidences.faces (f.map L.core) orig).1⟩
    · intro i mi j mj ne
      exact restrict ne (adjacent_of_face orig (L.core.injective.ne ne)
        (Finset.mem_map.mpr ⟨i,mi,rfl⟩) (Finset.mem_map.mpr ⟨j,mj,rfl⟩))
  have noFour : noShortCycle L.edges=true := by
    apply List.all_eq_true.mpr;intro i _
    apply List.all_eq_true.mpr;intro ks member
    obtain ⟨turn,steps,locals⟩:=of_decide_eq_true (List.all_eq_true.mp actualCuts ks member)
    have lift' (j : Fin 11) (ls : List Nat) (ok : edgeTrace L.edges j ls=true) : Chord.trace D.labels.1 v j ls := by
      induction ls generalizing j with
      | nil => trivial
      | cons k ls ih =>
        obtain ⟨prev,next⟩:=Bool.and_eq_true_iff.mp ok
        have raw:= (Finset.mem_filter.mp (of_decide_eq_true prev)).2
        have pair : L.core (shellSite (slot j k))∈neighbors D.labels.1 (L.core (shellSite j)) :=
          mem_neighbors.mpr (by simpa using raw)
        refine ⟨?_,ih _ next⟩
        have a := at_rim (show (shellSite j).val=j.val from rfl)
        have b := at_rim (show (shellSite (slot j k)).val=(slot j k).val from rfl)
        rw [a,b] at pair
        exact pair
    cases test : edgeTrace L.edges i ks
    · rfl
    · exact (Chord.no_short_cycle M W cap lab geom i ks turn steps locals (lift' i ks test)).elim

  have degree (i : Fin 13) (hi : 11≤ i.val) : 4≤atVertex L.faces i ∧ atVertex L.faces i≤9:=by
    have x:=L.rest_at i (by omega)
    have m:=edge_count L ({i}:Face)
    have eq : atVertex L.faces i=(neighbors D.labels.1 (L.core i)).card:=by
      refine Eq.trans ?_ (B.star _ x).2.1
      simpa [atVertex,atEdge] using m
    rw [eq];exact ⟨(B.star _ x).1,(core.stars _ x).2.1⟩
  refine ⟨⟨R,sz,L,?_⟩⟩
  rw [required,true_skeleton L sz]
  exact ⟨count,fun _ h=>triangle h,edges,rim_present L sz,fun _ h=>original_incidence L sz h,
    actual_flag L,degree,noFour⟩
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
def chargedFloor : ℚ:=21037183305472319683218419466569/6250000000000000000000000000000
def sinLower : ℚ:=38268343236508977172845998402991/100000000000000000000000000000000
def cosUpper : ℚ:=18477590650225735122563663787941/20000000000000000000000000000000
def rounds : Nat:=1
def firstId : Id:=108
set_option maxHeartbeats 2000000 in
def windows : Array (Int×Int×Int×Int×Int×Int×Int):=#[(0,50459475,987461501143,157860013178,11078167613804422852,23267866518204840332,98746150114288921832386195577148),(0,67845774,977370729537,211533583728,32732368632154107528,33432650585238559892,97737072953667267631367845892472),(0,71150021,975122265149,221667697266,36650722562739828795,42201648558811725836,97512226514863349277437260171205),(3304247,71150021,972768725633,231777924814,26507673229733982849,47319319844121422055,97737072953667267631367845892472),(3899706,142300042,896363017582,443320810150,39224534643023357926,6541053699592027888,90695536822790532991377899187668),(12661840,71150021,965535642161,260270866054,5312993600169712410,27577428774220655998,98316613941829614005501047333204),(12661840,138995795,888630245936,458624340836,6999722617899464142,37531261397048388216,92226769647655682011948526936721),(12661840,142300042,883821658922,467823978886,3788088519119302185,46132297203990047162,91820543976439702902390875767772),(21423974,71150021,958006267463,286747260669,33877800372818055057,37250518999247400238,98782260990415590363822275512181),(21423974,138995795,875670608858,482908878343,16943292965703783584,6412429581562168670,93255758881746677343557364959215),(21423974,142300042,870610636586,491972681624,43058903232469618982,24399548863306864147,92875979534424327320414194995505),(38810273,71150021,940923015829,338620552070,41717976870837872268,21720145013370043421,99484332920149512419815272110150),(47572407,71150021,931246501697,364389836681,31925684887989231765,13571917648193555866,99725797833104364970917369562918),(56930000,121609496,846777567964,531947131202,47991476057070774700,23656388742938434812,97942649931342880261943540499579),(56930000,142300042,810436416643,585826607947,16484901638751509500,8665553521910190159,96425000872642888257759876019722),(65692134,121609496,831815680930,555051955189,35879071226681581811,38344679869197429902,98460973994877262438490092203347),(65692134,138995795,800272926036,599635926086,23021432928551076118,32982468217360159396,97360018514228255853984647080094),(65692134,142300042,794005341226,607910781369,16760999013673415910,14916149140944144386,97117829563675401365950403725652),(74454268,142300042,776972655143,629534346291,14134620220857779275,17437815464108007311,97737072953667267631367845892472),(75049727,213450063,616624271745,787257586496,25024361733885926036,15872462249148520707,90695536822790532991377899187668),(83811861,142300042,758132713910,652100289909,9205597642056800750,15015066019754168698,98316613941829614005501047333204),(83811861,210145816,603035612405,797714265995,2402117119372176643,36731948121561235619,92226769647655682011948526936721),(83811861,213450063,594722519620,803931044715,18282626022837170908,4348870252194030333,91820543976439702902390875767772),(92573995,142300042,739897364556,672719770724,28964219576891170615,21859291843234419906,98782260990415590363822275512181),(92573995,210145816,580851203033,814009754202,46261752413314171352,21278686356719433916,93255758881746677343557364959215),(92573995,213450063,572370151622,819995371653,30260000261058006480,13020392726516730926,92875979534424327320414194995505),(109960294,142300042,702067791413,712110115264,33343705805329749708,25758059080773013595,99484332920149512419815272110150),(118722428,142300042,682201996799,731163754273,48725892580247849673,13981134157276128673,99725797833104364970917369562918),(128080021,192759517,533598030435,845738223043,11261361836543461196,4598251487679303674,97942649931342880261943540499579),(128080021,213450063,477535805410,878612289096,6098629866012848362,48445028754399121374,96425000872642888257759876019722),(136842155,192759517,510118135974,860104346780,24691538942074229077,17976811051612900004,98460973994877262438490092203347),(136842155,210145816,462401258853,886670782089,33757382762167477378,29874492623150636524,97360018514228255853984647080094),(136842155,213450063,453172337898,891422925532,30435346229737535046,17227770897965125727,97117829563675401365950403725652),(146199748,231569790,374630594395,927174157180,14845999598285762563,37447857725512021067,96425000872642888257759876019722),(146199748,284600084,215690324044,976461819076,36716869782559162590,37979337677289310533,90695536822790532991377899187668),(154961882,213450063,401721627024,915761832783,3733886418246959832,46901985449286370477,98316613941829614005501047333204),(154961882,231569790,348969515617,937134076411,31392635549514410476,46988739936566615185,97117829563675401365950403725652),(154961882,281295837,198916577345,980016426014,4690846698137358741,5885542482642935810,92226769647655682011948526936721),(154961882,284600084,188732886185,982028460724,41910963929407300927,8799439364901469018,91820543976439702902390875767772),(163724016,213450063,376364392949,926471717712,34309105502204077127,18961719938523684031,98782260990415590363822275512181),(163724016,231569790,323044025794,946383937627,11416923401138528837,26088759368993611898,97737072953667267631367845892472),(163724016,284600084,161632447126,986851028289,41023898589387788587,44156624719773777197,92875979534424327320414194995505),(181110315,213450063,325223759871,945637090017,30807098356910506828,34369157627136343857,99484332920149512419815272110150),(199230042,231569790,215690324044,976461819076,36716869782559162590,37979337677289310533,99484332920149512419815272110150),(199230042,263909538,115541789253,993302620019,40697819231345547002,24595315947851635450,97942649931342880261943540499579),(199230042,284600084,50777311855,998710000251,32016621903287383996,30281961919511955448,96425000872642888257759876019722),(207992176,231569790,188732886185,982028460724,41910963929407300927,8799439364901469018,99725797833104364970917369562918),(207992176,263909538,88158773090,996106435441,26775396379747474609,12226668600646819470,98460973994877262438490092203347),(207992176,281295837,33646348054,999433801341,36757934593996425022,13388959809851624065,97360018514228255853984647080094),(207992176,284600084,23270000962,999729216866,41874208379149235531,12886065830034193322,97117829563675401365950403725652),(217349769,302719811,-63008678703,998012979078,14289925777212457070,1219608660590176293,96425000872642888257759876019722),(217349769,346987971,-200749534779,979642600281,1695332939017605871,35172081942135985268,91820543976439702902390875767772),(217349769,355750105,-227636752765,973746121323,43405221171397606483,40193122540029649456,90695536822790532991377899187668),(226111903,284600084,-33646348054,999433801341,36757934593996425029,13388959809851624066,98316613941829614005501047333204),(226111903,302719811,-90453697771,995900661994,3102031110875180903,26570653127483972966,97117829563675401365950403725652),(226111903,346987971,-227636752765,973746121323,43405221171397606483,40193122540029649456,92875979534424327320414194995505),(226111903,352445858,-244298769440,969700010957,28908297418912957737,2343157608359484123,92226769647655682011948526936721),(226111903,355750105,-254351492441,967111843735,49383311116088011883,14147626015818616573,91820543976439702902390875767772),(234874037,284600084,-61141597022,998129102428,49931361265484257255,9348110710297724276,98782260990415590363822275512181),(234874037,302719811,-117830180890,993033759986,42322945506680934381,30337051119075854755,97737072953667267631367845892472),(234874037,346987971,-254351492441,967111843735,49383311116088011883,14147626015818616573,93861043802768416174237877655722),(234874037,355750105,-280873512293,959744794251,17919052624302960597,10367104223484480397,92875979534424327320414194995505),(252260336,284600084,-115541789253,993302620019,40697819231345547027,24595315947851635452,99484332920149512419815272110150),(270380063,302719811,-227636752765,973746121323,43405221171397606483,40193122540029649456,99484332920149512419815272110150),(270380063,335059559,-325223759871,945637090017,30807098356910506894,34369157627136343879,97942649931342880261943540499579),(270380063,346987971,-360424138819,932788529173,48204290073466833597,10775487142310468583,97117829563675401365950403725652),(270380063,355750105,-385961273049,922514984001,8029921258158584597,1734632910180153677,96425000872642888257759876019722),(279142197,302719811,-254351492441,967111843735,49383311116088011883,14147626015818616573,99725797833104364970917369562918),(279142197,335059559,-351127867993,936327517655,28316936724453099425,48855061294149591081,98460973994877262438490092203347),(279142197,346987971,-385961273049,922514984001,8029921258158584597,1734632910180153677,97737072953667267631367845892472),(279142197,355750105,-411205967914,911542457570,2927910807542638656,47662470191693139664,97117829563675401365950403725652),(288499790,346987971,-412910460430,910771624321,29346446583929858363,32115921538411229789,98316613941829614005501047333204),(288499790,373869832,-488263830895,872696070485,29758097987015162212,29325254921309305329,96425000872642888257759876019722),(288499790,418137992,-604526832177,796584778400,45568502515933911910,948959265911570788,91820543976439702902390875767772),(288499790,426900126,-626222674436,779644253504,32507321072601908244,448882489657717944,90695536822790532991377899187668),(291070609,355750105,-445068610362,895496472394,34158313789733065603,35973229521020246552,97942649931342880261943540499579),(297261924,346987971,-437821726423,899061808705,44668245390119875094,26075204717062233058,98782260990415590363822275512181),(297261924,355750105,-462401258853,886670782089,33757382762167477468,29874492623150636574,98316613941829614005501047333204),(297261924,373869832,-512098574070,858926685134,37078499560509778672,33233568248408168592,97117829563675401365950403725652),(297261924,418137992,-626222674436,779644253504,32507321072601908244,448882489657717944,92875979534424327320414194995505),(297261924,423595879,-639498103827,768792673744,28327388829577704600,26963888234548031291,92226769647655682011948526936721),(297261924,426900126,-647444033440,762112999209,20152917709385537181,8667686607576000893,91820543976439702902390875767772),(306024058,355750105,-486630434033,873607933042,34441865913974596454,41569609673284413564,98782260990415590363822275512181),(306024058,373869832,-535545304786,844506498804,26179386222602893453,47394122177854526595,97737072953667267631367845892472),(306024058,418137992,-647444033440,762112999209,20152917709385537181,8667686607576000893,93861043802768416174237877655722),(306024058,426900126,-668174829955,744004298788,19236055890477905327,45282301428861637480,92875979534424327320414194995505),(323410357,346987971,-510118135974,860104346780,24691538942074229174,17976811051612900063,99725797833104364970917369562918),(323410357,355750105,-533598030435,845738223043,11261361836543461302,4598251487679303738,99484332920149512419815272110150),(341530084,373869832,-626222674436,779644253504,32507321072601908244,448882489657717944,99484332920149512419815272110150),(341530084,418137992,-728254406036,685306880229,15441995076599065476,20211262485420173206,97117829563675401365950403725652),(341530084,426900126,-746840608582,665003086740,28697084065983230675,32439918878566089268,96425000872642888257759876019722),(350292218,373869832,-647444033440,762112999209,20152917709385537181,8667686607576000893,99725797833104364970917369562918),(350292218,418137992,-746840608582,665003086740,28697084065983230675,32439918878566089268,97737072953667267631367845892472),(350292218,426900126,-764860936753,644195426427,23784706236853219885,39186557563189406528,97117829563675401365950403725652),(359649811,418137992,-766064687441,642763482672,46712186742709918201,17405054550207047,98316613941829614005501047333204),(359649811,424329307,-778421121620,627742429198,12216036432678399940,21102702672249016754,97942649931342880261943540499579),(359649811,445019853,-817552547351,575854002609,43225709939737329458,18102690759451816845,96425000872642888257759876019722),(359649811,489288013,-889486634358,456961187956,24037125915515199051,11900307681619307195,91820543976439702902390875767772),(359649811,498050147,-901726863977,432306214137,20376256021321169249,42997848250914972556,90695536822790532991377899187668),(362220630,426900126,-788459012030,615087299778,33949211238380453499,4086802088621146125,97942649931342880261943540499579),(368411945,418137992,-783465619145,621435132269,1581649692877265691,38016758143280056768,98782260990415590363822275512181),(368411945,424329307,-795403938985,606079676154,19432305226486307559,8270340377631486887,98460973994877262438490092203347),(368411945,426900126,-800272926036,599635926086,23021432928551076246,32982468217360159560,98316613941829614005501047333204),(368411945,445019853,-833092384715,553133870351,4011831436325604309,29894479341573112822,97117829563675401365950403725652),(368411945,489288013,-901726863977,432306214137,20376256021321169249,42997848250914972556,92875979534424327320414194995505),(368411945,498050147,-913283863307,407323685811,34880683257462771299,31231059724273003806,91820543976439702902390875767772),(394560378,418137992,-831815680930,555051955189,35879071226681581942,38344679869197430082,99725797833104364970917369562918),(394560378,426900126,-846777567964,531947131202,47991476057070774829,23656388742938434997,99484332920149512419815272110150),(412680105,445019853,-901726863977,432306214137,20376256021321169249,42997848250914972556,99484332920149512419815272110150),(412680105,489288013,-952948984647,303130718768,39248636852097542566,32245135217731429615,97117829563675401365950403725652),(412680105,498050147,-960931206685,276787311881,34854416519595219592,12646240429142245763,96425000872642888257759876019722),(421442239,445019853,-913283863307,407323685811,34880683257462771299,31231059724273003806,99725797833104364970917369562918),(421442239,489288013,-960931206685,276787311881,34854416519595219592,12646240429142245763,97737072953667267631367845892472),(421442239,498050147,-968185339840,250234185751,29782920195784080359,27768067222259345158,97117829563675401365950403725652),(430799832,489288013,-968651755989,248422574697,15047682233669595283,9809638625886460212,98316613941829614005501047333204),(430799832,495479328,-973300189872,229535923974,24257544987427603371,12774298480775086357,97942649931342880261943540499579),(430799832,516169874,-986154358423,165829977278,29390610704495788946,36505389840102813630,96425000872642888257759876019722),(430799832,560438034,-999621154522,27523579549,44327305989223095380,49880234999464657039,91820543976439702902390875767772),(430799832,569200168,-1000000000000,0,81,367,90695536822790532991377899187668),(433370651,498050147,-976880734224,213785011408,29360840596415582868,38911575970476608328,97942649931342880261943540499579),(439561966,489288013,-975122265149,221667697266,36650722562739828901,42201648558811726126,98782260990415590363822275512181),(439561966,495479328,-979249109760,202660260126,2601308397895403087,9761710261894708162,98460973994877262438490092203347),(439561966,498050147,-980853932988,194744864226,31635400634236974542,48634133744006011160,98316613941829614005501047333204),(439561966,516169874,-990344992875,138624655409,13736041672007535940,43232614136519623563,97117829563675401365950403725652),(439561966,560438034,-1000000000000,0,81,367,92875979534424327320414194995505),(439561966,569200168,-999621154522,-27523579549,44327305989223095388,49880234999464657049,91820543976439702902390875767772),(465710399,489288013,-990022954769,140906171014,24849366574983716812,49656271624441426715,99725797833104364970917369562918),(465710399,498050147,-993526131257,113603813797,8959435032876783036,42662029985088245108,99484332920149512419815272110150),(483830126,516169874,-1000000000000,0,81,367,99484332920149512419815272110150),(483830126,560438034,-990344992875,-138624655409,13736041672007535981,43232614136519623608,97117829563675401365950403725652),(483830126,569200168,-986154358423,-165829977278,29390610704495788992,36505389840102813687,96425000872642888257759876019722),(501949853,534289601,-993526131257,-113603813797,8959435032876783067,42662029985088245151,99484332920149512419815272110150),(501949853,560438034,-980853932988,-194744864226,31635400634236974598,48634133744006011232,98316613941829614005501047333204),(501949853,566629349,-976880734224,-213785011408,29360840596415582933,38911575970476608403,97942649931342880261943540499579),(501949853,578557761,-968185339840,-250234185751,29782920195784080437,27768067222259345240,97117829563675401365950403725652),(501949853,587319895,-960931206685,-276787311881,34854416519595219679,12646240429142245854,96425000872642888257759876019722),(501949853,631588055,-913283863307,-407323685811,34880683257462771446,31231059724273003944,91820543976439702902390875767772),(501949853,640350189,-901726863977,-432306214137,20376256021321169404,42997848250914972722,90695536822790532991377899187668),(504520672,569200168,-973300189872,-229535923974,24257544987427603442,12774298480775086441,97942649931342880261943540499579),(510711987,534289601,-990022954769,-140906171014,24849366574983716850,49656271624441426765,99725797833104364970917369562918),(510711987,560438034,-975122265149,-221667697266,36650722562739828964,42201648558811726208,98782260990415590363822275512181),(510711987,566629349,-970626518607,-240591274522,46555839688011309894,35132238526356524274,98460973994877262438490092203347),(510711987,569200168,-968651755989,-248422574697,15047682233669595360,9809638625886460306,98316613941829614005501047333204),(510711987,578557761,-960931206685,-276787311881,34854416519595219679,12646240429142245854,97737072953667267631367845892472),(510711987,587319895,-952948984647,-303130718768,39248636852097542661,32245135217731429726,97117829563675401365950403725652),(510711987,631588055,-901726863977,-432306214137,20376256021321169404,42997848250914972722,92875979534424327320414194995505),(510711987,640350189,-889486634358,-456961187956,24037125915515199224,11900307681619307350,91820543976439702902390875767772),(536860420,560438034,-953644907609,-300934195782,39776967662957636681,49166021274948780326,99725797833104364970917369562918),(536860420,569200168,-945000837272,-327067909699,19815494014008473705,4396004685300887364,99484332920149512419815272110150),(554980147,587319895,-901726863977,-432306214137,20376256021321169404,42997848250914972722,99484332920149512419815272110150),(554980147,631588055,-833092384715,-553133870351,4011831436325604546,29894479341573113036,97117829563675401365950403725652),(554980147,640350189,-817552547351,-575854002609,43225709939737329706,18102690759451817045,96425000872642888257759876019722),(573099874,605439622,-846777567964,-531947131202,47991476057070775049,23656388742938435182,99484332920149512419815272110150),(573099874,631588055,-800272926036,-599635926086,23021432928551076512,32982468217360159792,98316613941829614005501047333204),(573099874,637779370,-788459012030,-615087299778,33949211238380453779,4086802088621146341,97942649931342880261943540499579),(573099874,649707782,-764860936753,-644195426427,23784706236853220188,39186557563189406759,97117829563675401365950403725652),(573099874,658469916,-746840608582,-665003086740,28697084065983230995,32439918878566089500,96425000872642888257759876019722),(573099874,693975942,-668174829955,-744004298788,19236055890477905730,45282301428861637751,92875979534424327320414194995505),(573099874,702738076,-647444033440,-762112999209,20152917709385537600,8667686607576001172,91820543976439702902390875767772),(573099874,711500210,-626222674436,-779644253504,32507321072601908691,448882489657718274,90695536822790532991377899187668),(575670693,640350189,-778421121620,-627742429198,12216036432678400231,21102702672249016998,97942649931342880261943540499579),(581862008,605439622,-831815680930,-555051955189,35879071226681582174,38344679869197430294,99725797833104364970917369562918),(581862008,631588055,-783465619145,-621435132269,1581649692877265977,38016758143280056987,98782260990415590363822275512181),(581862008,637779370,-771230903674,-636555491075,6787783937526935914,27195560807476632858,98460973994877262438490092203347),(581862008,640350189,-766064687441,-642763482672,46712186742709918501,17405054550207302,98316613941829614005501047333204),(581862008,649707782,-746840608582,-665003086740,28697084065983230995,32439918878566089500,97737072953667267631367845892472),(581862008,658469916,-728254406036,-685306880229,15441995076599065817,20211262485420173453,97117829563675401365950403725652),(581862008,693975942,-647444033440,-762112999209,20152917709385537600,8667686607576001172,93861043802768416174237877655722),(581862008,702738076,-626222674436,-779644253504,32507321072601908691,448882489657718274,92875979534424327320414194995505),(581862008,711500210,-604526832177,-796584778400,45568502515933912370,948959265911571131,91820543976439702902390875767772),(626130168,649707782,-647444033440,-762112999209,20152917709385537600,8667686607576001172,99725797833104364970917369562918),(626130168,658469916,-626222674436,-779644253504,32507321072601908691,448882489657718274,99484332920149512419815272110150),(626130168,693975942,-535545304786,-844506498804,26179386222602894011,47394122177854526916,97737072953667267631367845892472),(626130168,702738076,-512098574070,-858926685134,37078499560509779230,33233568248408168985,97117829563675401365950403725652),(626130168,711500210,-488263830895,-872696070485,29758097987015162821,29325254921309305667,96425000872642888257759876019722),(644249895,676589643,-533598030435,-845738223043,11261361836543461836,4598251487679304121,99484332920149512419815272110150),(644249895,693975942,-486630434033,-873607933042,34441865913974597041,41569609673284413903,98782260990415590363822275512181),(644249895,702738076,-462401258853,-886670782089,33757382762167478116,29874492623150636991,98316613941829614005501047333204),(644249895,708929391,-445068610362,-895496472394,34158313789733066234,35973229521020246983,97942649931342880261943540499579),(644249895,720857803,-411205967914,-911542457570,2927910807542639382,47662470191693140029,97117829563675401365950403725652),(644249895,729619937,-385961273049,-922514984001,8029921258158585361,1734632910180154055,96425000872642888257759876019722),(644249895,765125963,-280873512293,-959744794251,17919052624302961610,10367104223484480931,92875979534424327320414194995505),(644249895,773888097,-254351492441,-967111843735,49383311116088012987,14147626015818617128,91820543976439702902390875767772),(644249895,782650231,-227636752765,-973746121323,43405221171397607373,40193122540029649896,90695536822790532991377899187668),(647554142,773888097,-244298769440,-969700010957,28908297418912958884,2343157608359484558,92226769647655682011948526936721),(653012029,676589643,-510118135974,-860104346780,24691538942074229759,17976811051612900457,99725797833104364970917369562918),(653012029,702738076,-437821726423,-899061808705,44668245390119875733,26075204717062233492,98782260990415590363822275512181),(653012029,708929391,-420252729737,-907407098908,17872721547903308245,10088089580744921634,98460973994877262438490092203347),(653012029,711500210,-412910460430,-910771624321,29346446583929859027,32115921538411230158,98316613941829614005501047333204),(653012029,720857803,-385961273049,-922514984001,8029921258158585361,1734632910180154055,97737072953667267631367845892472),(653012029,729619937,-360424138819,-932788529173,48204290073466834323,10775487142310469063,97117829563675401365950403725652),(653012029,765125963,-254351492441,-967111843735,49383311116088012987,14147626015818617128,93861043802768416174237877655722),(653012029,773888097,-227636752765,-973746121323,43405221171397607373,40193122540029649896,92875979534424327320414194995505),(653012029,782650231,-200749534779,-979642600281,1695332939017607232,35172081942135985873,91820543976439702902390875767772),(664940441,729619937,-325223759871,-945637090017,30807098356910507786,34369157627136344282,97942649931342880261943540499579),(697280189,720857803,-254351492441,-967111843735,49383311116088012987,14147626015818617128,99725797833104364970917369562918),(697280189,729619937,-227636752765,-973746121323,43405221171397607373,40193122540029649896,99484332920149512419815272110150),(697280189,765125963,-117830180890,-993033759986,42322945506680936439,30337051119075855250,97737072953667267631367845892472),(697280189,773888097,-90453697771,-995900661994,3102031110875181985,26570653127483973475,97117829563675401365950403725652),(697280189,782650231,-63008678703,-998012979078,14289925777212458192,1219608660590176817,96425000872642888257759876019722),(715399916,747739664,-115541789253,-993302620019,40697819231345549114,24595315947851635948,99484332920149512419815272110150),(715399916,765125963,-61141597022,-998129102428,49931361265484260193,9348110710297724803,98782260990415590363822275512181),(715399916,773888097,-33646348054,-999433801341,36757934593996426199,13388959809851624601,98316613941829614005501047333204),(715399916,792007824,23270000962,-999729216866,41874208379149241039,12886065830034193911,97117829563675401365950403725652),(715399916,800769958,50777311855,-998710000251,32016621903287385315,30281961919511956075,96425000872642888257759876019722),(715399916,836275984,161632447126,-986851028289,41023898589387790161,44156624719773779872,92875979534424327320414194995505),(715399916,845038118,188732886185,-982028460724,41910963929407302579,8799439364901472280,91820543976439702902390875767772),(715399916,853800252,215690324044,-976461819076,36716869782559193169,37979337677289314549,90695536822790532991377899187668),(718704163,845038118,198916577345,-980016426014,4690846698137384834,5885542482642939337,92226769647655682011948526936721),(736090462,800769958,115541789253,-993302620019,40697819231345548460,24595315947851636170,97942649931342880261943540499579),(768430210,792007824,188732886185,-982028460724,41910963929407302579,8799439364901472280,99725797833104364970917369562918),(768430210,800769958,215690324044,-976461819076,36716869782559193169,37979337677289314549,99484332920149512419815272110150),(768430210,836275984,323044025794,-946383937627,11416923401138615329,26088759368993621952,97737072953667267631367845892472),(768430210,845038118,348969515617,-937134076411,31392635549514412948,46988739936566616379,97117829563675401365950403725652),(768430210,853800252,374630594395,-927174157180,14845999598285765282,37447857725512037370,96425000872642888257759876019722),(786549937,818889685,325223759871,-945637090017,30807098356910509116,34369157627136344985,99484332920149512419815272110150),(786549937,836275984,376364392949,-926471717712,34309105502204079865,18961719938523685309,98782260990415590363822275512181),(786549937,845038118,401721627024,-915761832783,3733886418247149640,46901985449286371838,98316613941829614005501047333204),(786549937,863157845,453172337898,-891422925532,30435346229737856168,17227770897965161177,97117829563675401365950403725652),(786549937,871919979,477535805410,-878612289096,6098629866012852892,48445028754399166895,96425000872642888257759876019722),(786549937,907426005,572370151622,-819995371653,30260000261059145267,13020392726516856493,92875979534424327320414194995505),(786549937,916188139,594722519620,-803931044715,18282626022837182046,4348870252194191486,91820543976439702902390875767772),(786549937,924950273,616624271745,-787257586496,25024361733887790564,15872462249148523782,90695536822790532991377899187668),(789854184,907426005,580851203033,-814009754202,46261752413315421529,21278686356719436463,93255758881746677343557364959215),(789854184,916188139,603035612405,-797714265995,2402117119373776565,36731948121561238469,92226769647655682011948526936721),(807240483,871919979,533598030435,-845738223043,11261361836544209072,4598251487679385926,97942649931342880261943540499579),(857699958,890039706,702067791413,-712110115264,33343705805334841215,25758059080773019260,99484332920149512419815272110150),(857699958,907426005,739897364556,-672719770724,28964219576891225113,21859291843234427977,98782260990415590363822275512181),(857699958,916188139,758132713910,-652100289909,9205597642067180978,15015066019755352285,98316613941829614005501047333204),(857699958,925545732,776972655143,-629534346291,14134620220857868039,17437815464108019411,97737072953667267631367845892472),(857699958,934307866,794005341226,-607910781369,16760999013690318494,14916149140946089845,97117829563675401365950403725652),(857699958,943070000,810436416643,-585826607947,16484901638751652153,8665553521910208542,96425000872642888257759876019722),(857699958,978576026,870610636586,-491972681624,43058903232524126214,24399548863306909336,92875979534424327320414194995505),(857699958,987338160,883821658922,-467823978886,3788088519119773769,46132297203990103941,91820543976439702902390875767772),(857699958,996100294,896363017582,-443320810150,39224534643109335467,6541053699592099320,90695536822790532991377899187668),(861004205,978576026,875670608858,-482908878343,16943292965763201625,6412429581569182168,93255758881746677343557364959215),(861004205,987338160,888630245936,-458624340836,6999722617899979459,37531261397057238996,92226769647655682011948526936721),(878390504,943070000,846777567964,-531947131202,47991476057107727111,23656388742938465674,97942649931342880261943540499579),(928849979,952427593,931246501697,-364389836681,31925684887990471366,13571917648214575251,99725797833104364970917369562918),(928849979,961189727,940923015829,-338620552070,41717976871055561719,21720145013370229304,99484332920149512419815272110150),(928849979,978576026,958006267463,-286747260669,33877800372820521218,37250518999247694364,98782260990415590363822275512181),(928849979,987338160,965535642161,-260270866054,5312993600172811998,27577428774272384802,98316613941829614005501047333204),(928849979,996695753,972768725633,-231777924814,26507673230265716650,47319319844121895687,97737072953667267631367845892472),(928849979,1000000000,975122265149,-221667697266,36650722563317159133,42201648558883148359,97512226514863349277437260171205),(932154226,1000000000,977370729537,-211533583728,32732368632780856058,33432650585316228524,97737072953667267631367845892472),(949540525,1000000000,987461501143,-157860013178,11078167614767756804,23267866518325291885,98746150114288921832386195577148)]
def firstEntries : Array Nat:=#[2,10,25,41,61,79,104,124,145,168,192,205,220,232,243,2,10,25,41,55,79,104,124,145,168,181,205,220,232,2,10,25,38,57,79,104,124,145,158,182,205,220,2,10,22,38,55,79,104,124,136,158,181,205,2,7,22,38,57,79,104,117,136,158,182,2,7,22,38,55,79,97,117,136,158,2,10,25,41,61,79,104,124,145,2,10,25,41,55,79,104,124,2,10,25,38,57,79,104,2,10,22,38,55,79,2,7,22,38,57,2,7,22,38,2,10,25,2,10,2]
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price


open Fin.NatCast

def freq (w : S → Nat) (j : Fin 16) : Nat :=
  ((Finset.univ : Finset S).filter (fun s => ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt w s.val + w s : Nat) : Fin 16) = j)).card

def multiple (w : S → Nat) (t : Nat) : Nat :=
  ((Finset.univ : Finset (Fin 16)).filter (fun j => freq w j = t)).card

def requested (w : S → Nat) : ℚ := (profileFloor (multiple w 1) (multiple w 2) (multiple w 3) : ℚ) / 1000

def floor (w : S → Nat) : ℚ := min (requested w) (137 / 5 - 11 * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap)

def outerCap : ℚ := 40 * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap - 27 / 100

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular

open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Fin.NatCast
open scoped BigOperators

namespace Price
abbrev R := Terms 70

def sq (a b : Node) : R:=atom (.sq a b)
def xy (a b : Node) : R:=atom (.scalar a b)
def det (a b : Node) : R:=atom (.determinant a b)
def poly {m : Nat} [NeZero m] (x : Fin m→Node) : R:=all fun i=>weight (1/2) (det (x i) (x (i+1)))
def centralForm (p : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Port) : R:=all fun i : S=>all fun j : S=>
  weight (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.rr p i j) (xy (inn i) (inn j))++weight (-(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.ii p i j:ℚ)) (det (inn i) (inn j))

end Price

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk

instance requiredDecidable (s : Complex) : Decidable (required s) := by unfold required Flag;infer_instance
def search (s : Complex) (remaining : ℕ) : Bool :=
  match remaining with
  | 0 => !decide (required s) || located s
  | n+1=> !fits s || (branches s).all (fun f=>search (insert f s) n)

theorem search_sound {s g : Complex} (good : required g) (sub : s⊆g) (remaining : ℕ)
    (size : s.card+remaining=g.card) (run : search s remaining=true) : Matches g := by
  induction remaining generalizing s with
  | zero =>
    have same : s=g := Finset.eq_of_subset_of_card_le sub (by omega)
    subst g
    exact located_sound (by simpa [search,good] using run)
  | succ n ih =>
    have all : (branches s).all (fun f=>search (insert f s) n)=true := by simpa [search,always_fits good sub] using run
    obtain ⟨t,hit,m⟩:=has_branch good sub (by omega)
    obtain ⟨gm,sm⟩:=Finset.mem_sdiff.mp m
    exact ih (Finset.insert_subset_iff.mpr ⟨gm,sub⟩) (by rw [Finset.card_insert_of_notMem sm];omega)
      (List.all_eq_true.mp all t hit)

theorem all_original {g : Complex} (good : required g) (done : search ∅ 13=true) : Matches g :=
  search_sound good (Finset.empty_subset _) 13 (by simp [good.1]) done

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)

open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators

def degree (s : Fin 2574) (j : Fin 13) : Nat := ((DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.template s.val).filter (fun f => j∈f)).card
def amount (s : Fin 2574) (j : Fin 13) : ℚ :=
  if degree s j=4 then 133/100 else if degree s j=5 then 27/100 else 0

noncomputable section
open scoped Classical
variable {n k : Nat} [NeZero k] {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin k→Fin n}

omit [NeZero k] in
theorem physical (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size=11)
    (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (R : Full D Q v o) (s : Fin 2574) (e : Fin 13 ↪ Fin n)
    (image : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.template s.val).image (fun f => f.map e)=onBlock D.labels.1 Q)
    (j : Fin 13) (deep : e j∈B15.Classification.FifteenOuter.deep D Q) :
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four.Loss D (onBlock D.labels.1 Q) (amount s j:ℝ) := by
  have imageStar : (((DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Disk.template s.val).filter (fun f => j∈f)).image (fun f => f.map e)) =
      (onBlock D.labels.1 Q).filter (fun f => e j∈f) := by
    rw [←image]
    ext f
    constructor
    · intro h
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨kg,mj⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ kg,Finset.mem_map.mpr ⟨j,mj,rfl⟩⟩
    · intro h
      obtain ⟨known,atJ⟩ := Finset.mem_filter.mp h
      obtain ⟨g,kg,rfl⟩ := Finset.mem_image.mp known
      obtain ⟨y,hy,same⟩ := Finset.mem_map.mp atJ
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨kg,e.injective same ▸ hy⟩)
  have deg : degree s j=(neighbors D.labels.1 (e j)).card := by
    rw [←(B.star _ deep).2.1,←imageStar,Finset.card_image_of_injective _ (Finset.map_injective e)]
    rfl
  by_cases four : degree s j=4
  · have charge := (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four.observations P (Or.inr (Or.inl size)) B M A R deep (deg.symm.trans four)).1
    simpa [amount,four] using charge
  by_cases five : degree s j=5
  · have no := Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
    have full : D.labels.1.filter (fun f => e j∈f) ⊆ onBlock D.labels.1 Q := by
      intro f hf
      obtain ⟨mem,contains⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨mem,B.incident_in A deep mem contains⟩
    intro T pos
    have charge := DiskCovering.N29.Lower.Classification.SmallStar.contained M T pos (e j) no (deg.symm.trans five).le (onBlock D.labels.1 Q)
      (Finset.filter_subset _ _) full
    simpa [amount,four,five] using charge
  · intro T _
    have bound := Finset.sum_le_sum (s:=onBlock D.labels.1 Q)
      (fun f hf => raw_cap T M.covering (Finset.mem_filter.mp hf).1)
    simpa [amount,four,five,nsmul_eq_mul,mul_assoc] using bound

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar
