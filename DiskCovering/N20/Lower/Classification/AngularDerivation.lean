module

public import DiskCovering.N20.Lower.Classification.AngularGeometry
public import DiskCovering.N20.Lower.Residual.RecordChecks

@[expose] public section

/-! Proof-producing difference closure for the exact supplied domain20
matrices.  The producer is untrusted: a small recursive checker validates
each resulting inequality, its endpoints, its integer value, its actual
face path, and equality with the original matrix.  The semantic proof is
therefore independent of all imperative loops in both producers. -/

namespace DiskCovering.N20.Lower.Classification.AngularDomain
open Geometry.Basic (length)

open DiskCovering.N20.Lower.Classification.AngularGeometry Residual.Forest DiskCovering.N20.Lower.Classification.LiteralTransport Geometry.UnitDiskVoronoi

noncomputable def realBound (z : ℤ) : ℝ := (z : ℝ) / 10000000

theorem realBound_add (a b : ℤ) :
    realBound (a+b) = realBound a+realBound b := by
  simp [realBound,add_div]

theorem realBound_sub (a b : ℤ) :
    realBound (a-b) = realBound a-realBound b := by
  simp [realBound,sub_div]

theorem realBound_arc : realBound oneArc = arcUpper := by
  norm_num [realBound,oneArc,arcUpper,arcUpperQ]

theorem realBound_turn : realBound denominator = 1 := by
  norm_num [realBound,denominator]

theorem realBound_cap (k : ℕ) : realBound (capNumerator k) = cap k := by
  simp [realBound,cap,capQ,denominator]

private theorem numeric_branch (steps hops : ℕ)
    (h : (steps : ℤ)*oneArc < denominator-capNumerator hops) :
    (steps : ℝ)*arcUpper < 1-cap hops := by
  have h' : (steps : ℝ)*873043 < 10000000-(capNumerator hops : ℝ) := by
    exact_mod_cast h
  simp only [arcUpper,arcUpperQ,cap,capQ,denominator,
    Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] at ⊢
  norm_num
  nlinarith

/-- All indices are typed.  A transitivity node still checks its shared
endpoint; the constructor does not silently identify different anchors. -/
inductive Derivation (n F : ℕ) where
  | wide (i j : Fin (n+1))
  | diagonal (i : Fin (n+1))
  | cyclic (i : Fin (n+1)) (backward : Bool)
  | short (i j : Fin (n+1)) (path : ShortPath F) (backward : Bool)
  | add (left right : Derivation n F)
  deriving Repr

namespace Derivation
open Geometry.Basic (length)

def source {n F : ℕ} : Derivation n F → Fin (n+1)
  | .wide i _ => i
  | .diagonal i => i
  | .cyclic i back => if back then finRotate (n+1) i else i
  | .short i j _ back => if back then j else i
  | .add a _ => a.source

def target {n F : ℕ} : Derivation n F → Fin (n+1)
  | .wide _ j => j
  | .diagonal i => i
  | .cyclic i back => if back then i else finRotate (n+1) i
  | .short i j _ back => if back then i else j
  | .add _ b => b.target

def value {n F : ℕ} : Derivation n F → ℤ
  | .wide _ _ => 10^9
  | .diagonal _ => 0
  | .cyclic i back =>
      let wrap := if (finRotate (n+1) i).val = 0 then denominator else 0
      if back then wrap else oneArc-wrap
  | .short _ _ p back =>
      if back then capNumerator p.hops.length-denominator else capNumerator p.hops.length
  | .add a b => a.value+b.value

def check {n F : ℕ} (G : Network 20 (n+1) F) : Derivation n F → Bool
  | .wide _ _ => true
  | .diagonal _ => true
  | .cyclic _ _ => true
  | .short i j p back =>
      p.check G i j && decide (i.val ≤ j.val ∧
        ((if back then (n+1-(j.val-i.val) : ℕ) else (j.val-i.val) : ℕ) : ℤ)*
          (oneArc : ℤ) < denominator-capNumerator p.hops.length)
  | .add a b => (a.check G && b.check G) && decide (a.target = b.source)

theorem sound {n F : ℕ} {G : Network 20 (n+1) F} {r : ℝ}
    (x : Realization G r) (u : Fin n → ℝ)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (hu : OrderedAngles u)
    (ha : ∀ i, x.anchor i = boundaryPoint (fullAngle u i))
    (d : Derivation n F) (hd : d.check G = true) :
    fullAngle u d.target-fullAngle u d.source ≤ realBound d.value := by
  induction d with
  | wide i j =>
    have hi := (hu.bounds i).1
    have hj := (hu.bounds j).2
    norm_num [source,target,value,realBound]
    linarith
  | diagonal i => simp [source,target,value,realBound]
  | cyclic i back =>
    cases back with
    | false =>
      have h := hu.next_gap i
      change fullAngle u (finRotate (n+1) i) - fullAngle u i ≤
        realBound (oneArc - if (finRotate (n+1) i).val = 0 then denominator else 0)
      rw [realBound_sub, realBound_arc]
      split_ifs at h ⊢
      · rwa [realBound_turn]
      · simpa [realBound] using h
    | true =>
      have h := hu.next_reverse i
      change fullAngle u i - fullAngle u (finRotate (n+1) i) ≤
        realBound (if (finRotate (n+1) i).val = 0 then denominator else 0)
      split_ifs at h ⊢
      · rwa [realBound_turn]
      · simpa [realBound] using h
  | short i j p back =>
    unfold check at hd
    have hp : p.check G i j = true := (Bool.and_eq_true_iff.mp hd).1
    have hc := of_decide_eq_true (Bool.and_eq_true_iff.mp hd).2
    have hij : i ≤ j := hc.1
    have hor := p.short_arc x u hr hrU ha i j hp
    cases back with
    | false =>
      have hc' : ((j.val-i.val : ℕ) : ℤ)* (oneArc : ℤ) <
          denominator-capNumerator p.hops.length := by simpa using hc.2
      have hn := numeric_branch (j.val-i.val) p.hops.length hc'
      have hf := hu.forward i j hij
      have hshort : fullAngle u j-fullAngle u i ≤ cap p.hops.length := by
        rcases hor with h | h
        · exact h
        · linarith
      simpa [source,target,value,realBound_cap] using hshort
    | true =>
      have hc' : ((n+1-(j.val-i.val) : ℕ) : ℤ)* (oneArc : ℤ) <
          denominator-capNumerator p.hops.length := by simpa using hc.2
      have hn := numeric_branch (n+1-(j.val-i.val)) p.hops.length hc'
      have hb := hu.backward i j hij
      have hshort : fullAngle u i-fullAngle u j ≤ cap p.hops.length-1 := by
        rcases hor with h | h
        · linarith
        · linarith
      simpa [source,target,value,realBound_sub,realBound_cap,realBound_turn] using hshort
  | add a b iha ihb =>
    unfold check at hd
    have hh := Bool.and_eq_true_iff.mp hd
    have hs := Bool.and_eq_true_iff.mp hh.1
    have he : a.target = b.source := of_decide_eq_true hh.2
    have ha' := iha hs.1
    have hb' := ihb hs.2
    rw [← he] at hb'
    simp only [source,target,value,realBound_add]
    linarith

end Derivation

/-- A cached integer keeps Floyd updates cubic.  The final gate rechecks
this cache against the recursive derivation; it is not trusted metadata. -/
structure Entry (n F : ℕ) where
  bound : ℤ
  proof : Derivation n F
  deriving Repr

abbrev Entries (n F : ℕ) := Array (Array (Entry n F))

def getEntry {n F : ℕ} (M : Entries n F) (i j : Fin (n+1)) : Entry n F :=
  (M.getD i.val #[]).getD j.val ⟨10^9,.wide i j⟩

def minEntry {n F : ℕ} (M : Entries n F) (i j : Fin (n+1))
    (e : Entry n F) : Entries n F :=
  if e.bound < (getEntry M i j).bound then
    M.set! i.val ((M.getD i.val #[]).set! j.val e)
  else M

abbrev CenterPaths (F : ℕ) := Array (Array (Option (List (Hop F))))

def getPath {F : ℕ} (M : CenterPaths F) (i j : Fin 20) : Option (List (Hop F)) :=
  (M.getD i.val #[]).getD j.val none

def setPath {F : ℕ} (M : CenterPaths F) (i j : Fin 20)
    (p : List (Hop F)) : CenterPaths F :=
  M.set! i.val ((M.getD i.val #[]).set! j.val (some p))

/-- Explicit paths with zero, one, or two face hops.  The two-hop pass
reads the frozen one-hop table, so a longer walk can never enter unnoticed. -/
def centerPaths {n F : ℕ} (G : Network 20 (n+1) F) : CenterPaths F := Id.run do
  let mut M : CenterPaths F := Array.ofFn (fun i : Fin 20 =>
    Array.ofFn (fun j : Fin 20 => if i = j then some [] else none))
  for f in List.finRange F do
    for a in List.finRange 3 do
      for b in List.finRange 3 do
        let i := G.face f a
        let j := G.face f b
        if (getPath M i j).isNone then
          M := setPath M i j [⟨f,a,b⟩]
  let base := M
  for k in List.finRange 20 do
    for i in List.finRange 20 do
      for j in List.finRange 20 do
        if (getPath M i j).isNone then
          match getPath base i k, getPath base k j with
          | some a, some b => M := setPath M i j (a++b)
          | _, _ => pure ()
  return M

def bestPath {n F : ℕ} (G : Network 20 (n+1) F) (M : CenterPaths F)
    (i j : Fin (n+1)) : Option (ShortPath F) :=
  ([(false,false),(false,true),(true,false),(true,true)] : List (Bool×Bool)).foldl
    (fun best sides =>
      match getPath M (endpoint G i sides.1) (endpoint G j sides.2) with
      | none => best
      | some path =>
        let p : ShortPath F := ⟨sides.1,sides.2,path⟩
        match best with
        | none => some p
        | some old => if path.length < old.hops.length then some p else best) none

/-- The same update order and integer thresholds as `rawDifferenceMatrix`.
Its output is accepted only by `check` below, after independently checking
every recursive derivation and equality with the original raw matrix. -/
def derive {n F : ℕ} (G : Network 20 (n+1) F) : Option (Entries n F) := Id.run do
  let paths := centerPaths G
  let mut M : Entries n F := Array.ofFn (fun i : Fin (n+1) =>
    Array.ofFn (fun j : Fin (n+1) => ⟨10^9,.wide i j⟩))
  for i in List.finRange (n+1) do
    M := minEntry M i i ⟨0,.diagonal i⟩
    let j := finRotate (n+1) i
    let wrap := if j.val = 0 then denominator else 0
    M := minEntry M i j ⟨oneArc-wrap,.cyclic i false⟩
    M := minEntry M j i ⟨wrap,.cyclic i true⟩
  for i in List.finRange (n+1) do
    for j in List.finRange (n+1) do
      if i.val < j.val then
        match bestPath G paths i j with
        | none => pure ()
        | some p =>
          let c := capNumerator p.hops.length
          let k := j.val-i.val
          if c < ((min k (n+1-k) : ℕ) : ℤ)*oneArc then
            let fw := (k : ℤ)*oneArc < denominator-c
            let bw := ((n+1-k : ℕ) : ℤ)*oneArc < denominator-c
            if fw ∧ bw then return none
            if fw then M := minEntry M i j ⟨c,.short i j p false⟩
            if bw then M := minEntry M j i ⟨c-denominator,.short i j p true⟩
  for k in List.finRange (n+1) do
    for i in List.finRange (n+1) do
      for j in List.finRange (n+1) do
        let a := getEntry M i k
        let b := getEntry M k j
        M := minEntry M i j ⟨a.bound+b.bound,.add a.proof b.proof⟩
  if !((List.finRange (n+1)).all (fun i => decide ((getEntry M i i).bound = 0))) then
    return none
  return some M

def check {n F : ℕ} (G : Network 20 (n+1) F) (row : RawRecord) : Bool :=
  match rawDifferenceMatrix row, derive G with
  | some M, some E => decide (∀ i j : Fin (n+1),
      let e := getEntry E i j
      e.proof.source = i ∧ e.proof.target = j ∧
      e.proof.check G = true ∧ e.bound = e.proof.value ∧
      matrixGet M i.val j.val = e.bound)
  | _, _ => false

theorem check_sound {n F : ℕ} (G : Network 20 (n+1) F) (row : RawRecord)
    (hc : check G row = true) {r : ℝ} (x : Realization G r) (u : Fin n → ℝ)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (hu : OrderedAngles u)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i)) :
    ∃ M, rawDifferenceMatrix row = some M ∧ InDifference (matrixBounds n M) u := by
  cases hM : rawDifferenceMatrix row with
  | none => simp [check,hM] at hc
  | some M =>
    cases hE : derive G with
    | none => simp [check,hM,hE] at hc
    | some E =>
      have hall : ∀ i j : Fin (n+1),
          let e := getEntry E i j
          e.proof.source = i ∧ e.proof.target = j ∧
          e.proof.check G = true ∧ e.bound = e.proof.value ∧
          matrixGet M i.val j.val = e.bound := by
        unfold check at hc
        simp only [hM, hE, decide_eq_true_eq] at hc
        exact hc
      refine ⟨M,rfl,fun i j => ?_⟩
      obtain ⟨hs,ht,hp,hv,hm⟩ := hall i j
      have hd := Derivation.sound x u hr hrU hu
        (full_anchor_angles x u hbase hangle) (getEntry E i j).proof hp
      rw [hs,ht,← hv,← hm] at hd
      simpa [matrixBounds,realBound] using hd

def rowCheckAt (n : ℕ) (row : RawRecord) : Bool :=
  if h : row.ValidAt n then check (networkAt n row h) row else false

theorem rowCheckAt_sound (n : ℕ) (row : RawRecord) (h : row.ValidAt n)
    (hc : rowCheckAt n row = true) {r : ℝ}
    (x : Realization (networkAt n row h) r) (u : Fin n → ℝ)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper) (hu : OrderedAngles u)
    (hbase : x.anchor 0 = (1,0))
    (hangle : ∀ i, x.anchor i.succ = boundaryPoint (u i)) :
    RowInDifferenceAt n row u :=
  check_sound (networkAt n row h) row (by simpa [rowCheckAt,h] using hc)
    x u hr hrU hu hbase hangle

end DiskCovering.N20.Lower.Classification.AngularDomain
