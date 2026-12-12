module

public import DiskCovering.N29.Lower.B16.K11.JointRoute
public import DiskCovering.N29.Lower.B16.K11.ControllerGate

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (split)
open Geometry.Basic (length)

open DiskCovering.Exact.Certificate.CompactData

inductive Choice where
  | cap (start span copy ears : Nat)
  | fan (ears start first : Nat)
  deriving DecidableEq

def shellLabels := List.range 11

def cyclicMask (start : Nat) (tips : List Nat) : Nat :=
  (tips.map fun j => 2^((start+j)%11)).sum

def chord (w : List Nat) (j h : Nat) : Bool :=
  let anchors := fun i => ((List.range (w.getD i 0+2)).map fun t => ((w.take i).sum+15+t)%16)
  (anchors j).all fun u => (anchors ((j+h)%11)).all fun v =>
    decide (u=v ∨ ((v+16-u)%16)*71150021 ≥ 653012029 ∨ ((u+16-v)%16)*71150021 ≥ 653012029)

def capModels (span : Nat) : List (List Nat × Nat) :=
  if span=3 then [([2],0),([1],0),([],4)]
  else [([3],0),([2],0),([1,3],0),([2],0),([1],0),([],4),([3],4),([2],4),([1],4),([],4),([],5)]

def singleTax (d : Nat) : Nat := [0,0,0,0,119,27,0,20,70,140].getD d 0

def pairTax (d e : Nat) : Nat :=
  let k := (min d e,max d e)
  let pair : Nat := if k=(4,9) ∨ k=(5,9) then 150 else if k=(5,8) ∨ k=(7,8) then 75
    else if k=(7,7) then 27 else 0
  max (max (singleTax d) (singleTax e)) pair

def rootLabels (ears j : Nat) : List Nat :=
  let left := shellLabels.filter fun i => !ears.testBit i
  left.rotateLeft (left.idxOf j)

def choices (word : List Nat) (cents : Nat) : List Choice :=
  let tip := fun i => decide (0 < word.getD i 0) && chord word ((i+10)%11) 2
  let shortCaps := shellLabels.flatMap fun j => [3,4].flatMap fun h =>
    if chord word j h then (capModels h).zipIdx.filterMap fun k =>
      if k.1.1.all (fun t => tip ((j+t)%11)) && decide (k.1.2=0 ∨ singleTax k.1.2<cents)
      then some (.cap j h k.2 (cyclicMask j k.1.1)) else none
    else []
  let fans := (List.range 2048).flatMap fun mask =>
    if shellLabels.all (fun i => !mask.testBit i || (tip i && !mask.testBit ((i+1)%11))) then
      let sites := rootLabels mask 0
      let n := sites.length
      (List.range (n/2+1)).flatMap fun a =>
        if decide (max 2 (n-7) ≤ a ∧ pairTax (a+2) (n-a+2) < cents) then
          sites.map (fun j => Choice.fan mask j a)
        else []
    else []
  shortCaps ++ fans

structure Contact where
  address : Nat
  kind : Nat
  tag : List Nat

structure Menu where
  word : Id
  cents : Nat
  contacts : List Contact

def readMenu : Reader Menu := fun c => do
  let (i,c) ← readNat c
  let (f,c) ← readNat c
  let (s,c) ← readList (fun v => do
    let (a,v) ← readNat v
    let (k,v) ← readNat v
    let (tag,v) ← readList readNat v
    return (Contact.mk a k tag,v)) c
  if h : i < 9312 then return (⟨⟨i,h⟩,f,s⟩,c) else none

def read (p : Payload) : List Menu := (parse p (readList readMenu)).getD []

def hasSegment (ears j a : Nat) (want : List Nat) : Bool :=
  let root := rootLabels ears j
  let n := root.length
  let l := want.length-1
  decide (2 ≤ l ∧ l ≤ 5) && (List.range n).any fun i =>
    decide ((i+l ≤ a ∨ (a ≤ i ∧ i+l ≤ n)) ∧ ((root++root).drop i).take (l+1)=want)

def «matches» (c : Contact) : Choice → Bool
  | .cap j h _ mask =>
    if c.kind=3 then decide (c.tag=[j,h])
    else decide (c.kind=4 ∧ c.tag≠[]) && c.tag.all (fun t => mask.testBit t)
  | .fan mask j a =>
    if c.kind=4 then decide (c.tag≠[]) && c.tag.all (fun t => mask.testBit t)
    else if c.kind=5 then hasSegment mask j a c.tag
    else if c.kind=6 then
      match c.tag with
      | t::xs => let rem := xs.drop t
                 let tips := xs.take t
                 decide (tips.length=t ∧ cyclicMask 0 tips=mask ∧ rem.head?=some j ∧
                   (rem.drop 2).length=rem.getD 1 0 ∧ a ∈ rem.drop 2)
      | [] => false
    else false

def page (c : Contact) : Block := ⟨c.address%matrixBlockCount,Nat.mod_lt _ (by decide)⟩
def slot (c : Contact) := c.address/matrixBlockCount

private structure RowHeader where
  kind : Nat
  word : List Nat
  tag : List Nat

private def toRowHeader (r : K10.Classification.SixteenRingCore.TenJoint.Row) : RowHeader :=
  ⟨r.kind, r.word, r.tag⟩

private def skip (k : Nat) (c : Cursor) : Option Cursor :=
  if c.offset + k ≤ c.data.size then some { c with offset := c.offset + k } else none

private def skipGroup (c : Cursor) : Option Cursor := do
  let c ← skip 2 c
  let (n, c) ← readNat c
  skip (n * 5) c

private def skipManyGroup : Nat → Cursor → Option Cursor
  | 0, c => some c
  | n + 1, c => do
    let c ← skipGroup c
    skipManyGroup n c

private def readRowHeader : Reader RowHeader := fun c => do
  let (k, c) ← readNat c
  let (word, c) ← readList readNat c
  let (tag, c) ← readList readNat c
  let c ← skip 2 c
  let (nr, c) ← readNat c
  let c ← skip (nr * 5) c
  let c ← skip 16 c
  let (nf, c) ← readNat c
  let c ← skip (nf * 2) c
  some (RowHeader.mk k word tag, c)

private def readRowHeaders : Reader (List RowHeader) := fun c => do
  let (ng, c) ← readNat c
  let c ← skipManyGroup ng c
  readList readRowHeader c

private def Advances (k : Nat) (c c' : Cursor) : Prop :=
  c' = { c with offset := c.offset + k } ∧ c.offset + k ≤ c.data.size

private theorem advances_skip {k : Nat} {c c' : Cursor} (h : Advances k c c') :
    skip k c = some c' := by
  unfold skip
  simp [h.2, h.1]

private theorem advances_trans {a b : Nat} {c c₁ c₂ : Cursor}
    (h1 : Advances a c c₁) (h2 : Advances b c₁ c₂) : Advances (a + b) c c₂ := by
  rcases h1 with ⟨rfl, h1le⟩
  rcases h2 with ⟨rfl, h2le⟩
  dsimp only at h2le
  exact ⟨by simp [Nat.add_assoc], by omega⟩

private theorem bind_guard_some {α : Type} {p : Prop} [Decidable p] {f : Unit → Option α} {x : α}
    (h : ((guard p : Option Unit).bind f) = some x) : p ∧ f () = some x := by
  by_cases hp : p
  · simp [hp] at h; exact ⟨hp, h⟩
  · simp [hp] at h

private theorem readInt_adv {c : Cursor} {v : Int} {c' : Cursor}
    (h : readInt c = some (v, c')) : Advances 1 c c' := by
  unfold readInt at h
  cases hk : c.data[c.offset]? with
  | none => simp [hk] at h
  | some x =>
    simp [hk] at h
    rcases h with ⟨_, rfl⟩
    have hlt : c.offset < c.data.size := by
      by_contra hge
      have hne : c.data[c.offset]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hge)
      rw [hk] at hne; cases hne
    exact ⟨rfl, hlt⟩

private theorem readNat_adv {c : Cursor} {v : Nat} {c' : Cursor}
    (h : readNat c = some (v, c')) : Advances 1 c c' := by
  unfold readNat at h
  cases hi : readInt c with
  | none => simp [hi] at h
  | some p =>
    rcases p with ⟨x, c₁⟩
    simp [hi] at h
    rcases h with ⟨_, _, rfl⟩
    exact readInt_adv hi

private theorem readQ_adv {c : Cursor} {q : ℚ} {c' : Cursor}
    (h : readQ c = some (q, c')) : Advances 2 c c' := by
  unfold readQ at h
  cases hi : readInt c with
  | none => simp [hi] at h
  | some p =>
    rcases p with ⟨a, c₁⟩
    simp [hi] at h
    cases hd : readNat c₁ with
    | none => simp [hd] at h
    | some p2 =>
      rcases p2 with ⟨d, c₂⟩
      simp [hd] at h
      obtain ⟨_, h2⟩ := bind_guard_some h
      simp at h2
      rcases h2 with ⟨_, rfl⟩
      exact advances_trans (readInt_adv hi) (readNat_adv hd)

private theorem readNode_adv {c : Cursor} {u : Hub} {c' : Cursor}
    (h : readNode c = some (u, c')) : Advances 1 c c' := by
  unfold readNode at h
  cases hn : readNat c with
  | none => simp [hn] at h
  | some p =>
    rcases p with ⟨a, c₁⟩
    simp [hn] at h
    rcases h with ⟨_, _, rfl⟩
    exact readNat_adv hn

private theorem readTerm_adv {c : Cursor} {t : ℚ × DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom 96} {c' : Cursor}
    (h : readTerm c = some (t, c')) : Advances 5 c c' := by
  unfold readTerm at h
  cases hk : readNat c with
  | none => simp [hk] at h
  | some p =>
    rcases p with ⟨k, c₁⟩; simp [hk] at h
    cases ha : readNode c₁ with
    | none => simp [ha] at h
    | some p =>
      rcases p with ⟨a, c₂⟩; simp [ha] at h
      cases hb : readNode c₂ with
      | none => simp [hb] at h
      | some p =>
        rcases p with ⟨b, c₃⟩; simp [hb] at h
        cases hq : readQ c₃ with
        | none => simp [hq] at h
        | some p =>
          rcases p with ⟨q, c₄⟩; simp [hq] at h
          have h5 : Advances 5 c c₄ :=
            advances_trans (readNat_adv hk)
              (advances_trans (readNode_adv ha)
                (advances_trans (readNode_adv hb) (readQ_adv hq)))
          match k with
          | 0 => simp at h; rcases h with ⟨_, _, rfl⟩; exact h5
          | 1 => simp at h; rcases h with ⟨_, _, rfl⟩; exact h5
          | 2 => simp at h; rcases h with ⟨_, _, rfl⟩; exact h5
          | _ + 3 => simp at h

private theorem readLeg_adv {c : Cursor} {l : K10.Classification.SixteenRingCore.TenJoint.Leg} {c' : Cursor}
    (h : readLeg c = some (l, c')) : Advances 5 c c' := by
  unfold readLeg at h
  cases ha : readNode c with
  | none => simp [ha] at h
  | some p =>
    rcases p with ⟨a, c₁⟩; simp [ha] at h
    cases hb : readNode c₁ with
    | none => simp [hb] at h
    | some p =>
      rcases p with ⟨b, c₂⟩; simp [hb] at h
      cases hq : readQ c₂ with
      | none => simp [hq] at h
      | some p =>
        rcases p with ⟨q, c₃⟩; simp [hq] at h
        cases hw : readNat c₃ with
        | none => simp [hw] at h
        | some p =>
          rcases p with ⟨w, c₄⟩; simp [hw] at h
          obtain ⟨_, h2⟩ := bind_guard_some h
          simp at h2
          rcases h2 with ⟨_, rfl⟩
          exact advances_trans (readNode_adv ha)
            (advances_trans (readNode_adv hb)
              (advances_trans (readQ_adv hq) (readNat_adv hw)))

private theorem readPaid_adv {groups : Array K10.Classification.SixteenRingCore.TenJoint.Group} {c : Cursor}
    {p : K10.Classification.SixteenRingCore.TenJoint.Group × Nat} {c' : Cursor}
    (h : readPaid groups c = some (p, c')) : Advances 2 c c' := by
  unfold readPaid at h
  cases hi : readNat c with
  | none => simp [hi] at h
  | some p1 =>
    rcases p1 with ⟨id, c₁⟩; simp [hi] at h
    cases hw : readNat c₁ with
    | none => simp [hw] at h
    | some p2 =>
      rcases p2 with ⟨w, c₂⟩; simp [hw] at h
      cases hg : groups[id]? with
      | none => simp [hg] at h
      | some g =>
        simp [hg] at h
        obtain ⟨_, h2⟩ := bind_guard_some h
        simp at h2
        rcases h2 with ⟨_, rfl⟩
        exact advances_trans (readNat_adv hi) (readNat_adv hw)

private theorem readManyAux_adv {α : Type} {r : Reader α} {k : Nat}
    (hr : ∀ {c : Cursor} {v : α} {c' : Cursor}, r c = some (v, c') → Advances k c c')
    (n : Nat) : ∀ {c : Cursor} {acc : List α} {xs : List α} {c' : Cursor},
    c.offset ≤ c.data.size →
    readManyAux r n c acc = some (xs, c') → Advances (n * k) c c' := by
  induction n with
  | zero =>
    intro c acc xs c' hle h
    simp [readManyAux] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨by simp, by simpa using hle⟩
  | succ n ih =>
    intro c acc xs c' hle h
    simp only [readManyAux] at h
    cases hr0 : r c with
    | none => simp [hr0] at h
    | some p =>
      rcases p with ⟨v, c₁⟩
      simp [hr0] at h
      have h1 := hr hr0
      have h1le : c₁.offset ≤ c₁.data.size := by
        rcases h1 with ⟨rfl, hle1⟩; dsimp only; omega
      have h2 := ih h1le h
      have hsum := advances_trans h1 h2
      simpa [Nat.succ_mul, Nat.add_comm] using hsum

private theorem readList_skip {α : Type} {r : Reader α} {k : Nat}
    (hr : ∀ {c : Cursor} {v : α} {c' : Cursor}, r c = some (v, c') → Advances k c c')
    {c : Cursor} {xs : List α} {c' : Cursor}
    (h : readList r c = some (xs, c')) :
    (do let (n, c₁) ← readNat c; skip (n * k) c₁) = some c' := by
  unfold readList at h
  cases hn : readNat c with
  | none => simp [hn] at h
  | some p =>
    rcases p with ⟨n, c₁⟩
    simp [hn] at h
    rcases h with ⟨_, hrm⟩
    unfold readMany at hrm
    have h1 := readNat_adv hn
    have hle : c₁.offset ≤ c₁.data.size := by
      rcases h1 with ⟨rfl, hle1⟩; dsimp only; omega
    simp only [Bind.bind, Option.bind]
    exact advances_skip (readManyAux_adv hr n hle hrm)

private theorem skipGroup_of_readGroup {c : Cursor} {g : K10.Classification.SixteenRingCore.TenJoint.Group} {c' : Cursor}
    (h : readGroup c = some (g, c')) : skipGroup c = some c' := by
  unfold readGroup at h
  cases hq : readQ c with
  | none => simp [hq] at h
  | some p =>
    rcases p with ⟨q, c₁⟩; simp [hq] at h
    cases hl : readList readTerm c₁ with
    | none => simp [hl] at h
    | some p =>
      rcases p with ⟨ts, c₂⟩; simp [hl] at h
      rcases h with ⟨_, rfl⟩
      unfold skipGroup
      simp only [Bind.bind, Option.bind]
      rw [advances_skip (readQ_adv hq)]
      exact readList_skip (fun h => readTerm_adv h) hl

private theorem skipManyGroup_of_readManyAux (n : Nat) :
    ∀ {c : Cursor} {acc gs : List K10.Classification.SixteenRingCore.TenJoint.Group} {c' : Cursor},
    readManyAux readGroup n c acc = some (gs, c') → skipManyGroup n c = some c' := by
  induction n with
  | zero =>
    intro c acc gs c' h
    simp [readManyAux] at h
    rcases h with ⟨_, rfl⟩
    rfl
  | succ n ih =>
    intro c acc gs c' h
    simp only [readManyAux] at h
    cases hg : readGroup c with
    | none => simp [hg] at h
    | some p =>
      rcases p with ⟨g, c₁⟩; simp [hg] at h
      unfold skipManyGroup
      simp only [Bind.bind, Option.bind]
      rw [skipGroup_of_readGroup hg]
      exact ih h

private theorem readRowHeader_of_readRow {groups : Array K10.Classification.SixteenRingCore.TenJoint.Group} {c : Cursor}
    {row : K10.Classification.SixteenRingCore.TenJoint.Row} {c' : Cursor}
    (h : readRow groups c = some (row, c')) :
    readRowHeader c = some (toRowHeader row, c') := by
  unfold readRow at h
  cases hk : readNat c with
  | none => simp [hk] at h
  | some p =>
    rcases p with ⟨k, c₁⟩; simp [hk] at h
    cases hw : readList readNat c₁ with
    | none => simp [hw] at h
    | some p =>
      rcases p with ⟨word, c₂⟩; simp [hw] at h
      cases ht : readList readNat c₂ with
      | none => simp [ht] at h
      | some p =>
        rcases p with ⟨tag, c₃⟩; simp [ht] at h
        cases hn : readNat c₃ with
        | none => simp [hn] at h
        | some p =>
          rcases p with ⟨n, c₄⟩; simp [hn] at h
          cases hd : readNat c₄ with
          | none => simp [hd] at h
          | some p =>
            rcases p with ⟨den, c₅⟩; simp [hd] at h
            obtain ⟨_, hg⟩ := bind_guard_some h
            cases hr : readList readLeg c₅ with
            | none => simp [hr] at hg
            | some p =>
              rcases p with ⟨rods, c₆⟩; simp [hr] at hg
              cases hdi : readMany readInt 16 c₆ with
              | none => simp [hdi] at hg
              | some p =>
                rcases p with ⟨diag, c₇⟩; simp [hdi] at hg
                cases hf : readList (readPaid groups) c₇ with
                | none => simp [hf] at hg
                | some p =>
                  rcases p with ⟨fees, c₈⟩; simp [hf] at hg
                  rcases hg with ⟨rfl, rfl⟩
                  have hleg := readList_skip (fun h => readLeg_adv h) hr
                  have hpaid := readList_skip (fun h => readPaid_adv h) hf
                  cases hnr : readNat c₅ with
                  | none => simp [hnr] at hleg
                  | some pnr =>
                    rcases pnr with ⟨nr, c₅'⟩
                    simp [hnr] at hleg
                    have hc₆ : c₆.offset ≤ c₆.data.size := by
                      unfold skip at hleg
                      split at hleg <;> simp at hleg
                      rcases hleg with rfl; dsimp only; omega
                    unfold readMany at hdi
                    have h16 := advances_skip (by simpa using readManyAux_adv (fun h => readInt_adv h) 16 hc₆ hdi)
                    cases hnf : readNat c₇ with
                    | none => simp [hnf] at hpaid
                    | some pnf =>
                      rcases pnf with ⟨nf, c₇'⟩
                      simp [hnf] at hpaid
                      have h2 := advances_skip (advances_trans (readNat_adv hn) (readNat_adv hd))
                      simp [readRowHeader, toRowHeader, hk, hw, ht, h2, hnr, hleg, h16, hnf, hpaid]

private theorem readManyAux_readRowHeader {groups : Array K10.Classification.SixteenRingCore.TenJoint.Group} (n : Nat) :
    ∀ {c : Cursor} {acc rows : List K10.Classification.SixteenRingCore.TenJoint.Row} {c' : Cursor},
    readManyAux (readRow groups) n c acc = some (rows, c') →
    readManyAux readRowHeader n c (acc.map toRowHeader) = some (rows.map toRowHeader, c') := by
  induction n with
  | zero =>
    intro c acc rows c' h
    simp [readManyAux] at h
    rcases h with ⟨rfl, rfl⟩
    simp [readManyAux, List.map_reverse]
  | succ n ih =>
    intro c acc rows c' h
    simp only [readManyAux] at h
    cases hr : readRow groups c with
    | none => simp [hr] at h
    | some p =>
      rcases p with ⟨row, c₁⟩; simp [hr] at h
      simp only [readManyAux]
      rw [readRowHeader_of_readRow hr]
      simpa using ih h

private theorem parse_readRowHeaders_of_readRows {p : Payload} {rows : List K10.Classification.SixteenRingCore.TenJoint.Row}
    (h : parse p readRows = some rows) :
    parse p readRowHeaders = some (rows.map toRowHeader) := by
  unfold parse at h ⊢
  cases hp : p.decode with
  | none => simp [hp] at h
  | some values =>
    simp [hp] at h ⊢
    unfold readRows at h
    cases ha : readArray readGroup ⟨values, 0⟩ with
    | none => simp [ha] at h
    | some p1 =>
      rcases p1 with ⟨groups, c₁⟩; simp [ha] at h
      unfold readArray readList readMany at ha
      cases hng : readNat ⟨values, 0⟩ with
      | none => simp [hng] at ha
      | some p2 =>
        rcases p2 with ⟨ng, c₀⟩; simp [hng] at ha
        split at ha
        · simp at ha
        · cases hm : readManyAux readGroup ng c₀ [] with
          | none => simp [hm] at ha
          | some p3 =>
            rcases p3 with ⟨gs, c₁'⟩; simp [hm] at ha
            rcases ha with ⟨rfl, rfl⟩
            have hsk := skipManyGroup_of_readManyAux ng hm
            unfold readList readMany at h
            cases hnr : readNat c₁' with
            | none => simp [hnr] at h
            | some p4 =>
              rcases p4 with ⟨nr, c₂⟩; simp [hnr] at h
              split at h
              · simp at h
              · cases hrm : readManyAux (readRow gs.toArray) nr c₂ [] with
                | none => simp [hrm] at h
                | some p5 =>
                  rcases p5 with ⟨rs, c₃⟩; simp [hrm] at h
                  rcases h with ⟨hoff, rfl⟩
                  have hhm := readManyAux_readRowHeader nr hrm
                  simp at hhm
                  simp [readRowHeaders, readList, readMany, hng, hsk, hnr, ‹¬c₂.data.size - c₂.offset < nr›, hhm, hoff]

private def blockPayloads : Array Payload := payloadArray

private theorem blockPayloads_size : blockPayloads.size = matrixBlockCount := rfl

private theorem blockPayloads_eq (b : Block) :
    blockPayloads[b.val]'(by rw [blockPayloads_size]; exact b.isLt) = payload b := rfl

private def mkHeaderThunk (p : Payload) : Thunk (Array RowHeader) :=
  Thunk.mk fun _ => ((parse p readRowHeaders).getD []).toArray

private theorem mkHeaderThunk_get (p : Payload) :
    (mkHeaderThunk p).get = ((parse p readRowHeaders).getD []).toArray := rfl

@[noinline] private def headerDirectory : Array (Thunk (Array RowHeader)) :=
  blockPayloads.map mkHeaderThunk

private theorem headerDirectory_size : headerDirectory.size = matrixBlockCount := by
  rw [headerDirectory, Array.size_map, blockPayloads_size]

private theorem headerDirectory_get (b : Block) :
    (headerDirectory[b.val]'(by rw [headerDirectory_size]; exact b.isLt)).get =
      ((parse (payload b) readRowHeaders).getD []).toArray := by
  unfold headerDirectory
  rw [Array.getElem_map, blockPayloads_eq b, mkHeaderThunk_get]

private def headerRow (c : Contact) : Option RowHeader :=
  let b := page c
  ((headerDirectory[b.val]'(by rw [headerDirectory_size]; exact b.isLt)).get)[slot c]?

private theorem parse_readRows_isSome_of_checkBlock {p : Payload} {count : Nat}
    (h : checkBlock p count = true) : ∃ rows, parse p readRows = some rows := by
  unfold checkBlock at h
  cases hp : parse p readRows with
  | none => simp [hp] at h
  | some rows => exact ⟨rows, rfl⟩

private theorem header_getElem_of_parse {p : Payload} {rows : List K10.Classification.SixteenRingCore.TenJoint.Row}
    (hp : parse p readRows = some rows) (s : Nat) :
    (((parse p readRowHeaders).getD []).toArray)[s]? = (rows[s]?).map toRowHeader := by
  rw [parse_readRowHeaders_of_readRows hp]
  simp [List.getElem?_map]

private theorem headerRow_eq (c : Contact) :
    headerRow c = (atRow (page c) (slot c)).map toRowHeader := by
  let b := page c
  obtain ⟨rows, hp⟩ := parse_readRows_isSome_of_checkBlock (certified b)
  have hat : atRow b (slot c) = rows[slot c]? := by
    simp [atRow, hp]
  change ((headerDirectory[b.val]'(by rw [headerDirectory_size]; exact b.isLt)).get)[slot c]? =
    (atRow b (slot c)).map toRowHeader
  rw [headerDirectory_get b, header_getElem_of_parse hp, hat]

@[no_expose] private def resolvesWord (w : List Nat) (c : Contact) : Bool :=
  match headerRow c with
  | none => false
  | some row => decide (row.kind=c.kind ∧ row.tag=c.tag ∧ row.word=w)

@[no_expose] def resolves (m : Menu) (c : Contact) : Bool :=
  resolvesWord (List.ofFn (g m.word)) c

@[no_expose] def check (m : Menu) : Bool :=
  let w := List.ofFn (g m.word)
  m.contacts.all (resolvesWord w) &&
    (choices w m.cents).all (fun t => m.contacts.any (fun c => «matches» c t))

def Available (i : Id) (cents : Nat) : Prop := ∀ t ∈ choices (List.ofFn (g i)) cents,
  ∃ (c : Contact) (row : K10.Classification.SixteenRingCore.TenJoint.Row), atRow (page c) (slot c)=some row ∧ row.word=List.ofFn (g i) ∧
    row.kind=c.kind ∧ row.tag=c.tag ∧ «matches» c t=true ∧
    ∀ (z : K10.Classification.SixteenRingCore.TenJoint.Node → Point) (r : ℝ), 0 ≤ r → r ≤ (Root.cap:ℝ) → ¬K10.Classification.SixteenRingCore.TenJoint.Placement row z r

theorem available (m : Menu) (ok : check m = true) : Available m.word m.cents := by
  obtain ⟨priced,all⟩ := Bool.and_eq_true_iff.mp ok
  intro t ht
  obtain ⟨c,hc,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp all t ht)
  have yes := List.all_eq_true.mp priced c hc
  cases h : headerRow c with
  | none => simp [resolvesWord,h] at yes
  | some hd =>
    have H : hd.kind=c.kind ∧ hd.tag=c.tag ∧ hd.word=List.ofFn (g m.word) := by
      simpa [resolvesWord,h] using yes
    have hmap := headerRow_eq c
    rw [h] at hmap
    cases hrow : atRow (page c) (slot c) with
    | none => simp [hrow] at hmap
    | some row =>
      simp [hrow, toRowHeader] at hmap
      rcases hmap with ⟨rfl, rfl, rfl⟩
      exact ⟨c,row,hrow,H.2.2,H.1,H.2.1,hit,fun _ _ hr cap geometry =>
        K10.Classification.SixteenRingCore.TenJoint.exclude row hr cap geometry (atRow_checked _ _ _ hrow)⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint.Choices
