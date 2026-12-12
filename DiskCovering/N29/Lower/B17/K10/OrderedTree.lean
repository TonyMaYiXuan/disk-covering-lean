module

public import DiskCovering.N29.Lower.B17.K10.OrderedWindow
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Tree
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open DiskCovering.Exact.Certificate
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf
open scoped BigOperators

def inside (m : Mat) (i : Vertex) (k : Nat) (lo hi : ℚ) : Bool :=
  if hk:k<9 then
    let v:Span:=⟨i,⟨k,hk⟩⟩
    decide (lo*D≤(lower m v:ℚ) ∧ (upper m v:ℚ)≤hi*D)
  else false

theorem inside_sound {p g} (G : PhysicalGaps p g) (cs : List Gate) (hs : ∀ c∈cs,c.holds g)
    (i : Vertex) (k : Nat) (lo hi : ℚ) (ok : inside (close cs) i k lo hi=true) :
    (lo:ℝ)≤forward g k i ∧ forward g k i≤(hi:ℝ) := by
  unfold inside at ok
  split at ok
  next h =>
    let v:Span:=⟨i,⟨k,h⟩⟩
    have ⟨l,u⟩:=of_decide_eq_true ok
    have bound:=closure G cs hs v
    change (lower (close cs) v:ℝ)≤(D:ℝ)*forward g k i ∧ (D:ℝ)*forward g k i≤(upper (close cs) v:ℝ) at bound
    have a:(lo:ℝ)*D≤(lower (close cs) v:ℝ) := by exact_mod_cast l
    have b:(upper (close cs) v:ℝ)≤(hi:ℝ)*D := by exact_mod_cast u
    have low := bound.1
    have high := bound.2
    norm_num [D] at low high a b
    exact ⟨by linarith only [low, a], by linarith only [high, b]⟩
  next => contradiction

def ledger := (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf.batches.flatMap Leaf.Batch.rows).toArray
attribute [irreducible] ledger

theorem ledger_checked {j : Nat} {c : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf.Record} (h : ledger[j]?=some c) : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf.valid c=true := by
  have mem:c∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf.batches.flatMap Leaf.Batch.rows := by simpa [ledger] using Array.mem_of_getElem? h
  obtain ⟨b,_,inRow⟩:=List.mem_flatMap.mp mem
  exact List.all_eq_true.mp b.checked _ inRow

def termInside (m : Mat) (e : Term) := inside m e.i e.k (catalogue e.index).lo.t (catalogue e.index).hi.t
def cutInside (m : Mat) (e : Cut) := inside m e.i e.k e.lo e.hi

def closes (s : Central.Classification.SeventeenCentral.SourceRods.Word) (m : Mat) (id : Nat) := match ledger[id]? with
  | none=>false
  | some z=>match networks[z.net]? with
    | none=>false
    | some c=>decide (s=c.word) && (z.terms.all (termInside m) && z.cuts.all (cutInside m))

theorem closes_sound {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Dg : PhysicalDiagram d mark r}
    {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout Dg s} (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (hr : 0≤r)
    (cap : r≤(Root.cap:ℝ)) (cs : List Gate) (hs : ∀ c∈cs,c.holds P.gaps) (id : Nat)
    (hit : closes s (close cs) id=true) : False := by
  cases q:ledger[id]? with
  | none=>simp [closes,q] at hit
  | some row=>
    cases e:networks[row.net]? with
    | none=>simp [closes,q,e] at hit
    | some c=>
      simp only [closes,q,e,Bool.and_eq_true_iff,decide_eq_true_eq] at hit
      apply DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf.physical P hr cap row (ledger_checked q) c e hit.1
      constructor
      · intro z mem
        exact inside_sound P.winds cs hs _ _ _ _ (List.all_eq_true.mp hit.2.1 z mem)
      · intro z mem
        exact inside_sound P.winds cs hs _ _ _ _ (List.all_eq_true.mp hit.2.2 z mem)

inductive Trace
  | leaf (j : Nat)
  | fork (v : Span) (cut : Int) (left right : Trace)
  deriving Inhabited

def accepts (s : Central.Classification.SeventeenCentral.SourceRods.Word) (cs : List Gate) : Trace→Bool
  | .leaf j=>closes s (close cs) j
  | .fork v m a b=>
    let bounds:=close cs
    accepts s (⟨v,lower bounds v,m⟩::cs) a && accepts s (⟨v,m,upper bounds v⟩::cs) b

theorem accepts_sound {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Dg : PhysicalDiagram d mark r}
    {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout Dg s} (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (hr : 0≤r)
    (cap : r≤(Root.cap:ℝ)) (t : Trace) (cs : List Gate) (hs : ∀ c∈cs,c.holds P.gaps)
    (hit : accepts s cs t=true) : False := by
  induction t generalizing cs with
  | leaf j=>exact closes_sound P hr cap cs hs j hit
  | fork v m a b left right=>
    obtain ⟨ha,hb⟩:=Bool.and_eq_true_iff.mp hit
    have bound:=closure P.winds cs hs v
    by_cases h:(D:ℝ)*v.turn P.gaps≤(m:ℝ)
    · apply left _ _ ha
      intro c mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact ⟨bound.1,h⟩
      · exact hs _ old
    · apply right _ _ hb
      intro c mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact ⟨le_of_not_ge h,bound.2⟩
      · exact hs _ old

structure Case where
  word : Central.Classification.SeventeenCentral.SourceRods.Word
  root : List Initial
  trace : Trace

def valid (c : Case) := c.root.all (fun gate=>gate.valid c.word) && accepts c.word (c.root.map Initial.gate) c.trace

theorem exclude {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Dg : PhysicalDiagram d mark r}
    {s : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout Dg s} (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (hr : 0≤r)
    (cap : r≤(Root.cap:ℝ)) (c : Case) (paid : valid c=true) (eq : s=c.word) : False := by
  obtain ⟨root,tree⟩:=Bool.and_eq_true_iff.mp paid
  rw [←eq] at root tree
  apply accepts_sound P hr cap c.trace (c.root.map Initial.gate) _ tree
  intro gate h
  obtain ⟨v,mem,rfl⟩:=List.mem_map.mp h
  exact initial_sound P hr cap v (List.all_eq_true.mp root v mem)

def readSpan : CompactStream.Reader Span := fun p=>do
  let (i,p) ← CompactStream.readNat p
  let (k,p) ← CompactStream.readNat p
  if hi:i<17 then
    if hk:k<9 then return (⟨⟨i,hi⟩,⟨k,hk⟩⟩,p) else none
  else none

def readInitial : CompactStream.Reader Initial := fun p=>do
  let (v,p) ← readSpan p
  let (h,p) ← CompactStream.readInt p
  let (k,p) ← CompactStream.readNat p
  let (code,p) ← CompactStream.readNat p
  return (⟨⟨v,0,h⟩,k,code⟩,p)

def readTree : Nat→CompactStream.Reader Trace
  | 0=>fun _=>none
  | fuel+1=>fun p=>do
    let (tag,p) ← CompactStream.readNat p
    if tag=0 then
      let (i,p) ← CompactStream.readNat p
      return (.leaf i,p)
    else if tag=1 then
      let (v,p) ← readSpan p
      let (m,p) ← CompactStream.readInt p
      let (a,p) ← readTree fuel p
      let (b,p) ← readTree fuel p
      return (.fork v m a b,p)
    else none
def readCase : CompactStream.Reader Case := fun p=>do
  let (idx,p) ← CompactStream.readNat p
  let net ← networks[idx]?
  let (root,p) ← CompactStream.readList readInitial p
  let (tree,p) ← readTree 100 p
  return (⟨net.word,root,tree⟩,p)

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Tree
