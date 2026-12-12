module

public import DiskCovering.N24.Lower.B15.Rings.Price
public import Init.Data.Array.BinSearch

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B14

structure Prepared where
  code : ℕ
  allowed : Bool
  fixed : ℤ
  ordinary : Array ℤ
  extra : Array ℤ

def prepare (core : Fin 39) (code : ℕ) : Prepared :=
  let ordinary (j : ℕ) := B14.Leaf.actual.intercept (rateId code) (slot code j)
  let extra (j : ℕ) := B14.Leaf.actual.cut (rateId code) (slot code j)-ordinary j
  ⟨code,validCode code,facePrice core code+B14.Leaf.actual.circle (rateId code)+starPrice code,
    ((List.range 8).map ordinary).toArray,((List.range 8).map extra).toArray⟩

def Prepared.test (p : Prepared) (q : ℕ) := p.allowed && decide (p.fixed <
  ((List.range 8).map fun j =>
    (tDigit q j:ℤ)*p.ordinary[j]!+(earDigit q j:ℤ)*p.extra[j]!).sum)

theorem prepared_sound (core : Fin 39) (code p : ℕ) (ok : (prepare core code).test p=true) :
    validCode code=true ∧ strict core p code := by
  obtain ⟨v,h⟩:=Bool.and_eq_true_iff.mp ok
  refine ⟨v,?_⟩
  have selected (f : ℕ→ℤ) {j : ℕ} (hj : j∈List.range 8) :
      (((List.range 8).map f).toArray)[j]! = f j := by
    have lt:=List.mem_range.mp hj
    simp [getElem!_pos,lt]
  change (prepare core code).fixed < wedgePrice code p
  apply lt_of_lt_of_eq (of_decide_eq_true h)
  unfold wedgePrice
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  simp only [prepare,selected _ hj]

structure Batch where
  group : Fin 39
  codes : Array ℕ
  /-- Stored rows are sorted by profile. The low 11 bits identify the cut;
  zero is the residual marker. -/
  rows : Array ℕ

def batchRead : Reader Batch := fun c=>do
  let (g,c) ← readNat c
  let (cs,c) ← readArray readNat c
  let (ds,c) ← readArray readNat c
  if h : g<39 then
    let (_,rs) := ds.foldl (fun (a : ℕ × Array ℕ) d =>
      let key:=a.1+d/2048
      (key,a.2.push (key*2048+d%2048))) (0,#[])
    return (⟨⟨g,h⟩,cs,rs⟩,c)
  else none


def readBatchMeta : Reader (Fin 39 × Array ℕ × ℕ) := fun c => do
  let (g, c) ← readNat c
  let (cs, c) ← readArray readNat c
  let (nds, c) ← readNat c
  if h : g < 39 then
    return ((⟨g, h⟩, cs, nds), c)
  else none

def pushSlice (kd ci : Array Int) (off stop prev : ℕ) (rs : Array ℕ) : Option (Array ℕ) :=
  if h : off < stop then
    let kdInt := kd[off]!
    let ciInt := ci[off]!
    if kdInt < 0 || ciInt < 0 then none
    else
      let key := prev + kdInt.toNat
      pushSlice kd ci (off + 1) stop key (rs.push (key * 2048 + ciInt.toNat))
  else some rs
termination_by stop - off

def sliceBatch (kd ci : Array Int) : List (Fin 39 × Array ℕ × ℕ) → Nat → List Batch → Option (List Batch)
  | [], _, acc => some acc.reverse
  | (g, cs, nds) :: rest, off, acc => do
      if off + nds > kd.size || off + nds > ci.size then none
      let rs ← pushSlice kd ci off (off + nds) 0 (Array.emptyWithCapacity nds)
      sliceBatch kd ci rest (off + nds) (⟨g, cs, rs⟩ :: acc)

def batchesFrom (metaP kdP ciP : Exact.Certificate.CompactStream.Payload) : Option (List Batch) := do
  let metaList ← parse metaP (readList readBatchMeta)
  let kd ← kdP.decode
  let ci ← ciP.decode
  let total : ℕ := metaList.foldl (fun s e => s + e.2.2) 0
  if kd.size != total || ci.size != total then none
  sliceBatch kd ci metaList 0 []

def Batch.check (b : Batch) :=
  let ps:=b.codes.map (prepare b.group)
  b.rows.all fun e=>
    let n:=e%2048
    if n=0 then true else (ps[n-1]?).any (fun p=>p.test (e/2048))

def Batch.locate (b : Batch) (profile : ℕ) : ℕ → ℕ → ℕ → Option (Fin b.rows.size)
  | 0,_,_ => none
  | fuel+1,lo,hi =>
    let m:=(lo+hi)/2
    if h : lo<hi ∧ m<b.rows.size then
      let v:=b.rows[m]'h.2/2048
      if v < profile then b.locate profile fuel (m+1) hi
      else if profile < v then b.locate profile fuel lo m
      else some ⟨m,h.2⟩
    else none

structure Selection where
  profile : ℕ
  code : Option ℕ
  deriving Inhabited

def Batch.selection (b : Batch) (p : ℕ) : Option Selection :=
  match b.locate p 24 0 b.rows.size with
  | none => none
  | some pos =>
    let e := b.rows[pos]
    if e / 2048 ≠ p then none else
      if e % 2048 = 0 then some ⟨p,none⟩ else
        (b.codes[e % 2048 - 1]?).map (fun code => ⟨p,some code⟩)

theorem Batch.sound (b : Batch) (accepted : b.check=true) (e code : ℕ) (he : e∈b.rows)
    (positive : e%2048≠0) (bind : b.codes[e%2048-1]?=some code) :
    validCode code=true ∧ strict b.group (e/2048) code := by
  have h := Array.all_eq_true_iff_forall_mem.mp accepted e he
  simp only [ite_eq_right positive, Array.getElem?_map, bind, Option.map_some,Option.any_some] at h
  exact prepared_sound _ _ _ h

theorem Batch.selection_sound (b : Batch) (ok : b.check=true) (p c : ℕ)
    (found : b.selection p=some ⟨p,some c⟩) : validCode c=true ∧ strict b.group p c := by
  unfold Batch.selection at found
  cases pos : b.locate p 24 0 b.rows.size with
  | none => simp [pos] at found
  | some k =>
    simp only [pos] at found
    split at found
    · contradiction
    · rename_i matchKey
      have eq : b.rows[k]/2048=p := Classical.not_not.mp matchKey
      split at found
      · have bad := congrArg Selection.code (Option.some.inj found)
        cases bad
      · rename_i nonzero
        cases bind : b.codes[b.rows[k]%2048-1]? with
        | none =>
          change b.codes[b.rows[k.val] % 2048 - 1]? = none at bind
          simp [bind] at found
        | some value =>
          change b.codes[b.rows[k.val] % 2048 - 1]? = some value at bind
          have same : value=c := by simpa [bind] using found
          subst value
          rw [←eq]
          exact b.sound ok _ c (Array.getElem_mem k.isLt) nonzero bind

end DiskCovering.N24.Lower.B15.Rings
