module

public import DiskCovering.N30.Lower.B17.Base16.Geometry002
meta import DiskCovering.N30.Lower.B17.Base16.Geometry002
public import DiskCovering.N30.Lower.B17.Base16.Geometry035
meta import DiskCovering.N30.Lower.B17.Base16.Geometry035
public import DiskCovering.N30.Lower.B17.Base16.Geometry061
meta import DiskCovering.N30.Lower.B17.Base16.Geometry061
public import DiskCovering.N30.Lower.B17.Base16.Geometry247
meta import DiskCovering.N30.Lower.B17.Base16.Geometry247
public import DiskCovering.N30.Lower.B17.Base16.Geometry249
meta import DiskCovering.N30.Lower.B17.Base16.Geometry249
public import DiskCovering.N30.Lower.B17.Base16.Geometry254
meta import DiskCovering.N30.Lower.B17.Base16.Geometry254
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularLanguage (U live)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell deep decode)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit (ordered)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers (valence shellArc widthOf)
open DiskCovering.N30.Lower.B16.Individual
open scoped BigOperators Fin.NatCast
abbrev K:=Fin 2297
abbrev Q:=Fin DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatchData.size

def targets:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatchData.targets.decode.getD #[]
def rates:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatchData.rates.decode.getD #[]
def tariffs:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatchData.tariffs.decode.getD #[]
def pairs:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatchData.pairs.decode.getD #[]
def witnesses:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatchData.witnesses.decode.getD #[]
def residue:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatchData.remainder.decode.getD #[]
def target (q:Q):U:=Fin.ofNat DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularData.liveCount (targets[q.val]?.getD 0).toNat
def word (q:Q):=live (target q)
def rate (q:Q):=(rates[q.val]?.getD 0).toNat
def tariff (q:Q):=(tariffs[q.val]?.getD 0).toNat
def pair (m:K) (q:Q):=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatchData.size*m.val+q.val
def lookup (m:K) (q:Q):=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.search pairs witnesses (pair m q) 24 0 pairs.size
def contains (xs:Array ℤ) (key:ℕ) : ℕ→ℕ→ℕ→Bool
  | 0,_,_=>false
  | n+1,lo,hi=>
    if hi≤lo then false else
      let i:=(lo+hi)/2
      let a:=(xs[i]?.getD (-1)).toNat
      if key=a then true else if key<a then contains xs key n lo i else contains xs key n (i+1) hi

def Open (m:K) (q:Q):Prop:=contains residue (pair m q) 24 0 residue.size=true
instance (m:K) (q:Q):Decidable (Open m q):=by unfold Open;infer_instance

def row (index:ℕ):Option Row:=
  if h:index<6513 then some (entry ⟨index,h⟩) else if index-6513<DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.rows.length then
    DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.rows[index-6513]? else DiskCovering.N30.Lower.B17.Base16.B16.ElevenJointRings.rows[index-6513-DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.rows.length]?

theorem listed {p:Row} {n:ℕ} (look:row n=some p):
    (∃i:Fin 6513,p=entry i) ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenNewRings.rows ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenJointRings.rows := by
  unfold row at look
  split at look
  · exact Or.inl ⟨_,(Option.some.inj look).symm⟩
  · split at look
    · exact Or.inr (Or.inl (List.mem_of_getElem? look))
    · exact Or.inr (Or.inr (List.mem_of_getElem? look))

def Has {α:Type*} (r:Option α) (P:α→Prop):Prop:=match r with | none=>False | some p=>P p
instance {α:Type*} (r:Option α) (P:α→Prop) [DecidablePred P]:Decidable (Has r P):=by
  cases r <;> unfold Has <;> infer_instance

theorem holds {α:Type*} {r:Option α} {P:α→Prop} (h:Has r P):∃p,r=some p ∧ P p:=by
  cases r with
  | none=>exact h.elim
  | some p=>exact ⟨p,rfl,h⟩

def Aligned (q:Q):Prop:=Has (row (tariff q/22)) fun p=>
  p.k=11 ∧ p.debit*p.corePrice≤rate q*(p.ownerPrice+p.corePrice) ∧
    digits 11 p.code=ordered (word q) (Fin.ofNat 11 (tariff q/2%11)) (decide (tariff q%2=1))
instance (q:Q):Decidable (Aligned q):=by unfold Aligned;infer_instance

theorem aligned : ∀q:Q,Aligned q:=by native_decide

def cost (m:K) (d:ℕ):Prop:=d≤DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareLedger.debit m ∨ DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.permitted m d
instance (m:K) (d:ℕ):Decidable (cost m d):=by unfold cost DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.permitted;infer_instance
def allowances:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatchData.allowance.decode.getD #[]
def allowance (m:K):=(allowances[m.val]?.getD 0).toNat

theorem supported : ∀m:K,cost m (allowance m):=by native_decide

def scalar (m:K) (d:ℕ):Prop:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.permitted m d
instance (m:K) (d:ℕ):Decidable (scalar m d):=by unfold scalar DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.permitted;infer_instance

def raw (v:ℕ):=v/8/6/22
def turn (v:ℕ):I:=Fin.ofNat 11 (v/8/6/2%11)
def back (v:ℕ):=decide (v/8/6%2=1)
def ren (v:ℕ) (i:Fin 4):Z:=deep (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.perm (v/8%6) (Fin.ofNat 3 i.val))
def face (m:K) (t:Fin 15):=Finset.univ.filter (fun z:Z=>
  (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.faceData[15*m.val+t.val]?.getD 0).toNat.testBit z.val)
theorem in_disk (m:K) (t:Fin 15):face m t∈decode m:=Finset.mem_image_of_mem _ (Finset.mem_univ t)

def Low (m:K) (q:Q) (v:ℕ):Prop:=valence m (word q) (Fin.ofNat 14 (raw v))<4
def Touch (m:K) (q:Q) (v:ℕ):Prop:=
  let f:=face m (Fin.ofNat 15 (raw v/14/14));let i:Z:=Fin.ofNat 14 (raw v/14%14);let j:Z:=Fin.ofNat 14 (raw v%14)
  i≠j ∧ i∈f ∧ j∈f ∧ valence m (word q) i=4 ∧ valence m (word q) j=4
def Chord (m:K) (q:Q) (v:ℕ):Prop:=
  let i:=turn v;let b:=back v;let f:=face m (Fin.ofNat 15 (raw v))
  DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell i∈f ∧ DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (i+widthOf b)∈f ∧ 5<((shellArc i b).map (word q)).sum
def Cap (m:K) (q:Q) (v:ℕ):Prop:=Has (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.rows[raw v]?) fun p=>
  p.ring.k=11 ∧ scalar m p.ring.debit ∧ digits 11 p.ring.code=ordered (word q) (turn v) (back v) ∧
    let label:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.name (turn v) (back v) (fun _=>11)
    ({label p.a,label p.b,label p.c}:Finset Z)∈decode m
def Patch (m:K) (q:Q) (v:ℕ) (bank:List DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price):Prop:=Has (bank[raw v]?) fun p=>
  p.ring.k=11 ∧ digits 11 p.ring.code=ordered (word q) (turn v) (back v) ∧
    p.matches (DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.name (turn v) (back v) (ren v)) (decode m)=true ∧ cost m p.ring.debit
def Cut (m:K) (q:Q) (v:ℕ):Prop:=Has (DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.rows[raw v]?) fun p=>
  p.ring.k=11 ∧ scalar m p.ring.debit ∧ digits 11 p.ring.code=ordered (word q) (turn v) (back v) ∧
    DiskCovering.N30.Lower.B17.Base16.B16.ElevenOrientedCaps.Prepared m p (turn v) (back v)

def group (v:ℕ):Finset Z:=Finset.univ.filter (fun i:Z=>(((v/8-1)/2)%16384).testBit i.val)
def splitRow (v:ℕ):=8*((v/8-1)/2/16384)
def JointPatch (m:K) (q:Q) (v:ℕ):Prop:=
  let t:=splitRow v
  let z:=group v
  Has (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatchData.rows[raw t]?) fun p=>
    p.ring.k=11 ∧ digits 11 p.ring.code=ordered (word q) (turn t) (back t) ∧
    p.matches (DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.name (turn t) (back t) (ren t)) (decode m)=true ∧
    (∀i∈z,∀j∈z,i≠j → ∀f∈decode m,i∈f → j∉f) ∧
    p.ring.debit*p.ring.corePrice≤(∑i∈z,Individual.MinimumPlacement.siteCredit (valence m (word q) i))*p.ring.ownerPrice+allowance m*p.ring.corePrice
instance (m:K) (q:Q) (v:ℕ):Decidable (JointPatch m q v):=by
  unfold JointPatch
  haveI (i j : Z) : Decidable (∀f∈decode m,i∈f → j∉f) :=
    decidable_of_iff ((decode m).checkAll (fun f => decide (i∈f → j∉f)) = true)
      (by simp only [Finset.checkAll_eq_true, decide_eq_true_eq])
  haveI : DecidablePred (fun p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price=>
      p.ring.k=11 ∧ digits 11 p.ring.code=ordered (word q) (turn (splitRow v)) (back (splitRow v)) ∧
      p.matches (DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.name (turn (splitRow v)) (back (splitRow v)) (ren (splitRow v))) (decode m)=true ∧
      (∀i∈group v,∀j∈group v,i≠j → ∀f∈decode m,i∈f → j∉f) ∧
      p.ring.debit*p.ring.corePrice≤(∑i∈group v,Individual.MinimumPlacement.siteCredit (valence m (word q) i))*p.ring.ownerPrice+allowance m*p.ring.corePrice) :=
    fun _ => inferInstance
  infer_instance

def chordFace (v:ℕ):Fin 15:=Fin.ofNat 15 ((v/8/2-1)/121)
def chordCode (v:ℕ):=(v/8/2-1)%121
def ForbiddenChord (m:K) (q:Q) (v:ℕ):Prop:=
  let u:=target q;let e:=chordCode v;let f:=face m (chordFace v)
  let y:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage.turn (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.shift u) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.flip u)
  e∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.edges (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.leader u) ∧ DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (y (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.first e))∈f ∧ DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (y (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.last e))∈f
instance (m:K) (q:Q) (v:ℕ):Decidable (ForbiddenChord m q v):=by unfold ForbiddenChord;infer_instance

def Marked (m:K) (q:Q) (v:ℕ):Prop:=
  match v%8 with
  | 0=>Low m q v
  | 1=>Touch m q v
  | 2=>Chord m q v
  | 3=>Cap m q v
  | 4=>Patch m q v DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.rows
  | 5=>Cut m q v
  | 6=>Patch m q v DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatchData.rows
  | _=>if v/8=0 then Open m q else if v/8%2=0 then ForbiddenChord m q v else JointPatch m q v

instance (m:K) (q:Q) (v:ℕ):Decidable (Marked m q v):=by
  unfold Marked
  split <;> first
    | unfold Low;infer_instance
    | unfold Touch;infer_instance
    | unfold Chord;infer_instance
    | unfold Cap;infer_instance
    | unfold Patch;infer_instance
    | unfold Cut DiskCovering.N30.Lower.B17.Base16.B16.ElevenOrientedCaps.Prepared;infer_instance
    | infer_instance

def Report (m:K) (q:Q):Prop:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.loc m≠0 ∨ rate q≤allowance m ∨ Marked m q (lookup m q-1)
instance (m:K) (q:Q):Decidable (Report m q):=by unfold Report;infer_instance

private def faceMask (m:K) (t:Fin 15):ℕ:=
  (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.faceData[15*m.val+t.val]?.getD 0).toNat

private def triMask (a b c:Z):ℕ:=
  (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)

private def faceMasksTable:Array (Array ℕ):=
  Array.ofFn (fun m:K=>Array.ofFn (fun t:Fin 15=>faceMask m t))

private def hasFaceMask (m:K) (mask:ℕ):Bool:=
  (faceMasksTable.getD m.val #[]).any (· == mask)

private def starCardMask (m:K) (z:Z):ℕ:=
  ((List.finRange 15).filter fun t => (faceMask m t).testBit z.val).length

private def disjointMask (m:K) (i j:Z):Bool:=
  (faceMasksTable.getD m.val #[]).all (fun fm => !(fm.testBit i.val && fm.testBit j.val))

private theorem faceMasks_ok :
    ∀ m : K, ((List.finRange 15).map (faceMask m)).Nodup ∧ ∀ t : Fin 15, faceMask m t < 2 ^ 14 := by
  native_decide

private theorem mem_face_iff (m:K) (t:Fin 15) (z:Z) :
    z ∈ face m t ↔ (faceMask m t).testBit z.val = true := by
  simp [face, faceMask]

private theorem face_inj (m:K) : Function.Injective (face m) := by
  intro t₁ t₂ h
  have hmask : faceMask m t₁ = faceMask m t₂ := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 14
    · have hm : (⟨i, hi⟩ : Z) ∈ face m t₁ ↔ (⟨i, hi⟩ : Z) ∈ face m t₂ := by rw [h]
      rw [mem_face_iff, mem_face_iff] at hm
      exact Bool.eq_iff_iff.mpr hm
    · have hlt_tb : ∀ n k, n < 2 ^ k → n.testBit k = false := fun n k hlt => by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      have h1 := (faceMasks_ok m).2 t₁
      have h2 := (faceMasks_ok m).2 t₂
      rw [hlt_tb _ _ (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))),
          hlt_tb _ _ (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hnd := (faceMasks_ok m).1
  rw [List.nodup_map_iff_inj_on (List.nodup_finRange 15)] at hnd
  exact hnd t₁ (List.mem_finRange t₁) t₂ (List.mem_finRange t₂) hmask

private theorem starCardMask_eq (m:K) (z:Z) :
    starCardMask m z = (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.star m z).card := by
  unfold starCardMask DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.star
  have hdec : decode m = Finset.univ.image (face m) := rfl
  rw [hdec, Finset.filter_image, Finset.card_image_of_injective _ (face_inj m)]
  have hset : Finset.univ.filter (fun t : Fin 15 => z ∈ face m t) =
      ((List.finRange 15).filter fun t => (faceMask m t).testBit z.val).toFinset := by
    ext t
    simp [mem_face_iff]
  rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange 15).filter _)]

private theorem degree_eq_starCardMask (m:K) (i:Fin 3) :
    DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.degree m i = starCardMask m (deep i) :=
  (starCardMask_eq m (deep i)).symm

private theorem ofFn_getD_val {n : ℕ} {α : Type*} (d : α) (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD, i.isLt]

private theorem disjoint_of_disjointMask (m:K) (i j:Z) (h : disjointMask m i j = true) :
    ∀ f ∈ decode m, i ∈ f → j ∉ f := by
  unfold disjointMask at h
  rw [faceMasksTable, ofFn_getD_val] at h
  intro f hf hi hj
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf
  have ht := Array.all_eq_true.mp h t.val (by simp)
  simp only [Array.getElem_ofFn, Bool.not_eq_true', Bool.eq_false_iff] at ht
  exact ht (Bool.and_eq_true_iff.mpr ⟨(mem_face_iff m t i).mp hi, (mem_face_iff m t j).mp hj⟩)

private def scalarCap (m:K):ℕ:=
  let deg (i:Fin 3):=starCardMask m (deep i)
  let pairCap (i j:Fin 3):ℕ:=
    if i=j then 0 else
      let c1:=if deg i=5 ∧ deg j=5 then 540 else 0
      let c2:=if disjointMask m (deep i) (deep j) then Individual.MinimumPlacement.siteCredit (deg i)+Individual.MinimumPlacement.siteCredit (deg j) else 0
      max c1 c2
  max (max (Individual.MinimumPlacement.siteCredit (deg 0))
           (max (Individual.MinimumPlacement.siteCredit (deg 1)) (Individual.MinimumPlacement.siteCredit (deg 2))))
      (max (max (pairCap 0 1) (pairCap 0 2)) (pairCap 1 2))

private theorem scalarCap_sound (m:K) : scalar m (scalarCap m) := by
  unfold scalarCap
  dsimp only
  have h1 (i : Fin 3) : scalar m (Individual.MinimumPlacement.siteCredit (starCardMask m (deep i))) :=
    Or.inl ⟨i, by rw [degree_eq_starCardMask]⟩
  have hpair (i j : Fin 3) (hne : i ≠ j) :
      scalar m (max (if starCardMask m (deep i) = 5 ∧ starCardMask m (deep j) = 5 then 540 else 0)
        (if disjointMask m (deep i) (deep j) then
          Individual.MinimumPlacement.siteCredit (starCardMask m (deep i)) +
          Individual.MinimumPlacement.siteCredit (starCardMask m (deep j)) else 0)) := by
    have h0 : scalar m 0 := Or.inl ⟨0, Nat.zero_le _⟩
    have ha : scalar m (if starCardMask m (deep i) = 5 ∧ starCardMask m (deep j) = 5 then 540 else 0) := by
      split
      · rename_i h5
        exact Or.inr ⟨i, j, hne, Or.inl ⟨by rw [degree_eq_starCardMask]; exact h5.1,
          by rw [degree_eq_starCardMask]; exact h5.2, le_rfl⟩⟩
      · exact h0
    have hb : scalar m (if disjointMask m (deep i) (deep j) then
        Individual.MinimumPlacement.siteCredit (starCardMask m (deep i)) +
        Individual.MinimumPlacement.siteCredit (starCardMask m (deep j)) else 0) := by
      split
      · rename_i hdj
        exact Or.inr ⟨i, j, hne, Or.inr ⟨disjoint_of_disjointMask m (deep i) (deep j) hdj,
          by rw [degree_eq_starCardMask, degree_eq_starCardMask]⟩⟩
      · exact h0
    rcases max_choice (if starCardMask m (deep i) = 5 ∧ starCardMask m (deep j) = 5 then 540 else 0)
        (if disjointMask m (deep i) (deep j) then
          Individual.MinimumPlacement.siteCredit (starCardMask m (deep i)) +
          Individual.MinimumPlacement.siteCredit (starCardMask m (deep j)) else 0) with hm | hm <;> rw [hm]
    · exact ha
    · exact hb
  have hmax : ∀ a b, scalar m a → scalar m b → scalar m (max a b) := fun a b ha hb => by
    rcases max_choice a b with hm | hm <;> rw [hm]
    · exact ha
    · exact hb
  refine hmax _ _ (hmax _ _ (h1 0) (hmax _ _ (h1 1) (h1 2))) (hmax _ _ (hmax _ _ ?_ ?_) ?_)
  · simpa [show (0 : Fin 3) ≠ 1 by decide] using hpair 0 1 (by decide)
  · simpa [show (0 : Fin 3) ≠ 2 by decide] using hpair 0 2 (by decide)
  · simpa [show (1 : Fin 3) ≠ 2 by decide] using hpair 1 2 (by decide)

private def scalarCapTable:Array ℕ:=Array.ofFn scalarCap
private def costCapTable:Array ℕ:=Array.ofFn (fun m:K=>max (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareLedger.debit m) (scalarCap m))
private def locTable:Array ℕ:=Array.ofFn DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.loc
private def starCardTable:Array (Array ℕ):=Array.ofFn (fun m:K=>Array.ofFn (fun z:Z=>starCardMask m z))

private def singleCapArr := DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.rows.toArray
private def deepPatchArr := DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.rows.toArray
private def cutPatchArr := DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.rows.toArray
private def truePatchArr := DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatchData.rows.toArray

private def wordDigitsTable:Array (Array ℕ):=
  Array.ofFn (fun q:Q=>Array.ofFn (fun i:I=>word q i))

private def wordOrdCodeTable:Array (Array ℕ):=
  Array.ofFn (fun q:Q=>Array.ofFn (fun idx:Fin 22=>
    Nat.ofDigits 4 (ordered (word q) ⟨idx.val / 2, by omega⟩ (decide (idx.val % 2 = 1))).reverse))

private def chordEdgesTable:Array (Array ℕ):=
  Array.ofFn (fun l:DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.L=>
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.edges l).toArray)

private theorem ofFn_getD {n : ℕ} {α : Type*} [Inhabited α] (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f).getD i.val default = f i := by
  simp [Array.getD, i.isLt]

private theorem scalar_of_le (m:K) (d:ℕ) (h:d≤scalarCapTable.getD m.val 0):scalar m d:=by
  rw [scalarCapTable, ofFn_getD_val] at h
  rcases scalarCap_sound m with ⟨i,hi⟩|⟨i,j,hne,hcase⟩
  · exact Or.inl ⟨i,h.trans hi⟩
  · rcases hcase with ⟨h5i,h5j,h540⟩|⟨hdisj,hsum⟩
    · exact Or.inr ⟨i,j,hne,Or.inl ⟨h5i,h5j,h.trans h540⟩⟩
    · exact Or.inr ⟨i,j,hne,Or.inr ⟨hdisj,h.trans hsum⟩⟩

private theorem cost_of_le (m:K) (d:ℕ) (h:d≤costCapTable.getD m.val 0):cost m d:=by
  rw [costCapTable, ofFn_getD_val] at h
  rcases le_max_iff.mp h with h1|h2
  · exact Or.inl h1
  · right
    rcases scalarCap_sound m with ⟨i,hi⟩|⟨i,j,hne,hcase⟩
    · exact Or.inl ⟨i,h2.trans hi⟩
    · rcases hcase with ⟨h5i,h5j,h540⟩|⟨hdisj,hsum⟩
      · exact Or.inr ⟨i,j,hne,Or.inl ⟨h5i,h5j,h2.trans h540⟩⟩
      · exact Or.inr ⟨i,j,hne,Or.inr ⟨hdisj,h2.trans hsum⟩⟩

private theorem locTable_get (m:K) :
    locTable.getD m.val 0 = DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.loc m :=
  ofFn_getD DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.loc m

private theorem wordDigits_get (q:Q) (i:I) :
    (wordDigitsTable.getD q.val #[]).getD i.val 0 = word q i := by
  rw [wordDigitsTable, ofFn_getD_val, ofFn_getD_val]

private theorem ofDigits_div_mod (r : List ℕ) (hlt : ∀ d ∈ r, d < 4) :
    ∀ m (hm : m < r.length), Nat.ofDigits 4 r / 4 ^ m % 4 = r[m] := by
  induction r with
  | nil => intro m hm; simp at hm
  | cons d rs ih =>
    have hd : d < 4 := hlt d List.mem_cons_self
    have hrs : ∀ x ∈ rs, x < 4 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    intro m hm
    cases m with
    | zero =>
      simp only [Nat.ofDigits_cons, pow_zero, Nat.div_one, List.getElem_cons_zero]
      omega
    | succ m =>
      simp only [Nat.ofDigits_cons, List.getElem_cons_succ]
      have hdiv : (d + 4 * Nat.ofDigits 4 rs) / 4 ^ (m + 1) = Nat.ofDigits 4 rs / 4 ^ m := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        congr 1
        omega
      rw [hdiv]
      exact ih hrs m (by simpa using hm)

private theorem digits_ofDigits_reverse (k : ℕ) (l : List ℕ) (hlen : l.length = k)
    (hlt : ∀ d ∈ l, d < 4) : digits k (Nat.ofDigits 4 l.reverse) = l := by
  apply List.ext_getElem (by simp [digits, hlen])
  intro j hj _
  have hjk : j < k := by simpa [digits] using hj
  simp only [digits, List.getElem_map, List.getElem_range]
  have hlt' : ∀ d ∈ l.reverse, d < 4 := fun d hd => hlt d (List.mem_reverse.mp hd)
  have hm : k - 1 - j < l.reverse.length := by rw [List.length_reverse, hlen]; omega
  rw [ofDigits_div_mod l.reverse hlt' (k - 1 - j) hm, List.getElem_reverse]
  congr 1
  omega

private theorem digit_digits_lt (k code : ℕ) (j : ℕ) : (digits k code).getD j 0 < 4 := by
  by_cases h : j < (digits k code).length
  · rw [List.getD_eq_getElem _ _ h]
    simp only [digits, List.getElem_map, List.getElem_range]
    exact Nat.mod_lt _ (by decide)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    decide

private theorem wordOrdCode_sound (q:Q) (g:I) (b:Bool) (code:ℕ)
    (h : code = (wordOrdCodeTable.getD q.val #[]).getD (2 * g.val + if b then 1 else 0) 0) :
    digits 11 code = ordered (word q) g b := by
  have hg_lt : g.val < 11 := g.isLt
  have hidx : 2 * g.val + (if b then 1 else 0) < 22 := by
    cases b
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true]; omega
  rw [wordOrdCodeTable, ofFn_getD_val] at h
  have hget := ofFn_getD_val 0 (fun idx : Fin 22 =>
    Nat.ofDigits 4 (ordered (word q) ⟨idx.val / 2, by omega⟩ (decide (idx.val % 2 = 1))).reverse)
    ⟨2 * g.val + if b then 1 else 0, hidx⟩
  rw [hget] at h
  have hg : (⟨(2 * g.val + if b then 1 else 0) / 2, by omega⟩ : I) = g := by
    apply Fin.ext
    cases b
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true]; omega
  have hb : decide ((2 * g.val + if b then 1 else 0) % 2 = 1) = b := by cases b <;> simp
  rw [hg, hb] at h
  rw [h]
  apply digits_ofDigits_reverse 11 (ordered (word q) g b) (by simp [ordered])
  intro d hd
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
  exact digit_digits_lt 11 _ _

private theorem testBit_triMask (a b c : Z) (i : ℕ) :
    (triMask a b c).testBit i = (decide (a.val = i) || decide (b.val = i) || decide (c.val = i)) := by
  simp [triMask, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem mem_decode_of_hasFaceMask (m:K) (a b c:Z)
    (h : hasFaceMask m (triMask a b c) = true) :
    ({a, b, c} : Finset Z) ∈ decode m := by
  unfold hasFaceMask at h
  rw [faceMasksTable, ofFn_getD_val] at h
  obtain ⟨idx, hidx, heq⟩ := Array.any_eq_true.mp h
  have hlt : idx < 15 := by simpa using hidx
  simp only [Array.getElem_ofFn, beq_iff_eq] at heq
  have hfeq : ({a, b, c} : Finset Z) = face m ⟨idx, hlt⟩ := by
    ext z
    rw [mem_face_iff, heq, testBit_triMask]
    simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
    omega
  rw [hfeq]
  exact in_disk m ⟨idx, hlt⟩

private theorem triMask_eq_of_sites_eq {a b c a' b' c' : Z}
    (h : ({a, b, c} : Finset Z) = {a', b', c'}) :
    triMask a b c = triMask a' b' c' := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_triMask, testBit_triMask]
  by_cases hi : i < 14
  · have hmem : (⟨i, hi⟩ : Z) ∈ ({a, b, c} : Finset Z) ↔ (⟨i, hi⟩ : Z) ∈ ({a', b', c'} : Finset Z) := by rw [h]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  · have ha : a.val ≠ i := by omega
    have hb : b.val ≠ i := by omega
    have hc : c.val ≠ i := by omega
    have ha' : a'.val ≠ i := by omega
    have hb' : b'.val ≠ i := by omega
    have hc' : c'.val ≠ i := by omega
    simp [ha, hb, hc, ha', hb', hc']

private theorem matches_of_hasFaceMask (m:K) (p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price)
    (label : ℕ → Z)
    (h : p.faces.all (fun f => hasFaceMask m (triMask (label f.a) (label f.b) (label f.c))) = true) :
    p.matches label (decode m) = true := by
  rw [DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price.matches, List.all_eq_true]
  intro f hf
  exact decide_eq_true (mem_decode_of_hasFaceMask m _ _ _ (List.all_eq_true.mp h f hf))

private theorem nodup_sites_of_nodup_triMask (fs : List DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Triangle)
    (label : ℕ → Z)
    (h : (fs.map (fun f => triMask (label f.a) (label f.b) (label f.c))).Nodup) :
    (fs.map (fun f => f.sites label)).Nodup := by
  have hnd : fs.Nodup := List.Nodup.of_map _ h
  rw [List.nodup_map_iff_inj_on hnd] at h ⊢
  exact fun x hx y hy hxy => h x hx y hy (triMask_eq_of_sites_eq hxy)

private def valenceFast (m:K) (q:Q) (z:Z):ℕ:=
  (starCardTable.getD m.val default).getD z.val 0 +
    (if z.val<11 then (wordDigitsTable.getD q.val #[]).getD z.val 0 + 2 else 0)

private theorem valenceFast_eq (m:K) (q:Q) (z:Z) : valenceFast m q z = valence m (word q) z := by
  unfold valenceFast valence
  rw [starCardTable, ofFn_getD_val, ofFn_getD_val, starCardMask_eq]
  split
  · rename_i h
    have hw := wordDigits_get q ⟨z.val, h⟩
    dsimp only at hw
    rw [hw]
  · rfl

private def arcSumFast (q:Q) (i:I) (b:Bool):ℕ:=
  let w := wordDigitsTable.getD q.val #[]
  let d (k:ℕ) := w.getD ((i.val + k) % 11) 0
  if b then d 0 + d 1 + d 2 + d 3 else d 0 + d 1 + d 2

private theorem arcSumFast_eq (q:Q) (i:I) (b:Bool) :
    arcSumFast q i b = ((shellArc i b).map (word q)).sum := by
  have hd (k:ℕ) : (wordDigitsTable.getD q.val #[]).getD ((i.val + k) % 11) 0 =
      word q (i + (k : I)) := by
    have hval : (i + (k : I) : I).val = (i.val + k) % 11 := by
      simp [Fin.val_add, Fin.val_natCast]
    rw [← hval, wordDigits_get]
  have hd0 : (wordDigitsTable.getD q.val #[]).getD (i.val % 11) 0 =
      word q (i + (0 : ℕ)) := by simpa using hd 0
  have h2 : (widthOf false).val = 2 := rfl
  have h3 : (widthOf true).val = 3 := rfl
  cases b
  · simp only [arcSumFast, Bool.false_eq_true, ite_false, shellArc, h2,
      List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [hd0, hd 1, hd 2]
  · simp only [arcSumFast, ite_true, shellArc, h3,
      List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [hd0, hd 1, hd 2, hd 3]

private def LowFast (m:K) (q:Q) (v:ℕ):Prop:=valenceFast m q (Fin.ofNat 14 (raw v))<4
private def TouchFast (m:K) (q:Q) (v:ℕ):Prop:=
  let fm:=faceMask m (Fin.ofNat 15 (raw v/14/14));let i:Z:=Fin.ofNat 14 (raw v/14%14);let j:Z:=Fin.ofNat 14 (raw v%14)
  i≠j ∧ fm.testBit i.val=true ∧ fm.testBit j.val=true ∧ valenceFast m q i=4 ∧ valenceFast m q j=4
private def ChordFast (m:K) (q:Q) (v:ℕ):Prop:=
  let i:=turn v;let b:=back v;let fm:=faceMask m (Fin.ofNat 15 (raw v))
  fm.testBit (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell i).val=true ∧
  fm.testBit (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (i+widthOf b)).val=true ∧
  5<arcSumFast q i b
private def CapFast (m:K) (q:Q) (v:ℕ):Prop:=Has (singleCapArr[raw v]?) fun p=>
  p.ring.k=11 ∧ p.ring.debit≤scalarCapTable.getD m.val 0 ∧
    p.ring.code=(wordOrdCodeTable.getD q.val #[]).getD (2*(turn v).val+if back v then 1 else 0) 0 ∧
    let label:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.name (turn v) (back v) (fun _=>11)
    hasFaceMask m (triMask (label p.a) (label p.b) (label p.c))=true
private def PatchFast (m:K) (q:Q) (v:ℕ) (bank:Array DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price):Prop:=Has (bank[raw v]?) fun p=>
  p.ring.k=11 ∧
    p.ring.code=(wordOrdCodeTable.getD q.val #[]).getD (2*(turn v).val+if back v then 1 else 0) 0 ∧
    (let label:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.name (turn v) (back v) (ren v)
     p.faces.all (fun f => hasFaceMask m (triMask (label f.a) (label f.b) (label f.c))) = true) ∧
    p.ring.debit≤costCapTable.getD m.val 0
private def CutFast (m:K) (q:Q) (v:ℕ):Prop:=Has (cutPatchArr[raw v]?) fun p=>
  p.ring.k=11 ∧ p.ring.debit≤scalarCapTable.getD m.val 0 ∧
    p.ring.code=(wordOrdCodeTable.getD q.val #[]).getD (2*(turn v).val+if back v then 1 else 0) 0 ∧
    let label:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.name (turn v) (back v) (fun _=>11)
    (p.faces.map (fun f=>triMask (label f.a) (label f.b) (label f.c))).Nodup ∧
    ∀f∈p.faces,hasFaceMask m (triMask (label f.a) (label f.b) (label f.c))=true ∧
      ((Fin.ofNat 11 f.a)+1=Fin.ofNat 11 f.b ∨ (Fin.ofNat 11 f.b)+1=Fin.ofNat 11 f.c ∨ (Fin.ofNat 11 f.c)+1=Fin.ofNat 11 f.a)
private def ForbiddenChordFast (m:K) (q:Q) (v:ℕ):Prop:=
  let u:=target q;let e:=chordCode v;let fm:=faceMask m (chordFace v)
  let y:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage.turn (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.shift u) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.flip u)
  (chordEdgesTable.getD (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.leader u).val #[]).any (· == e)=true ∧
    fm.testBit (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (y (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.first e))).val=true ∧
    fm.testBit (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (y (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.last e))).val=true
private def JointPatchFast (m:K) (q:Q) (v:ℕ):Prop:=
  let t:=splitRow v
  let z:=group v
  Has (truePatchArr[raw t]?) fun p=>
    p.ring.k=11 ∧
    p.ring.code=(wordOrdCodeTable.getD q.val #[]).getD (2*(turn t).val+if back t then 1 else 0) 0 ∧
    (let label:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.name (turn t) (back t) (ren t)
     p.faces.all (fun f => hasFaceMask m (triMask (label f.a) (label f.b) (label f.c))) = true) ∧
    (∀i∈z,∀j∈z,i≠j → disjointMask m i j=true) ∧
    p.ring.debit*p.ring.corePrice≤(∑i∈z,Individual.MinimumPlacement.siteCredit (valenceFast m q i))*p.ring.ownerPrice+allowance m*p.ring.corePrice

private def MarkedFast (m:K) (q:Q) (v:ℕ):Prop:=
  match v%8 with
  | 0=>LowFast m q v
  | 1=>TouchFast m q v
  | 2=>ChordFast m q v
  | 3=>CapFast m q v
  | 4=>PatchFast m q v deepPatchArr
  | 5=>CutFast m q v
  | 6=>PatchFast m q v truePatchArr
  | _=>if v/8=0 then Open m q else if v/8%2=0 then ForbiddenChordFast m q v else JointPatchFast m q v

private instance (m:K) (q:Q) (v:ℕ):Decidable (MarkedFast m q v):=by
  unfold MarkedFast
  split
  · unfold LowFast;infer_instance
  · unfold TouchFast;infer_instance
  · unfold ChordFast;infer_instance
  · unfold CapFast;infer_instance
  · unfold PatchFast;infer_instance
  · unfold CutFast;infer_instance
  · unfold PatchFast;infer_instance
  · split
    · infer_instance
    · split
      · unfold ForbiddenChordFast; infer_instance
      · unfold JointPatchFast; infer_instance

private def ReportFast (m:K) (q:Q):Prop:=locTable.getD m.val 0≠0 ∨ rate q≤allowance m ∨ MarkedFast m q (lookup m q-1)
private instance (m:K) (q:Q):Decidable (ReportFast m q):=by unfold ReportFast;infer_instance

set_option maxRecDepth 100000 in
private theorem atlasFast : ∀m:K,∀q:Q,ReportFast m q:=by native_decide

private theorem Has.mono {α : Type*} {r : Option α} {P Q : α → Prop}
    (h : Has r P) (imp : ∀ p, P p → Q p) : Has r Q := by
  cases r with
  | none => exact h
  | some p => exact imp p h

private theorem marked_of_fast (m:K) (q:Q) (v:ℕ) (h:MarkedFast m q v):Marked m q v:=by
  unfold MarkedFast at h
  unfold Marked
  cases hv : v % 8 with
  | zero =>
    simp only [hv] at h ⊢
    unfold LowFast at h; rw [valenceFast_eq] at h; exact h
  | succ r =>
    cases r with
    | zero =>
      simp only [hv] at h ⊢
      unfold TouchFast at h; unfold Touch; dsimp only at h ⊢
      rw [← mem_face_iff, ← mem_face_iff, valenceFast_eq, valenceFast_eq] at h; exact h
    | succ r =>
      cases r with
      | zero =>
        simp only [hv] at h ⊢
        unfold ChordFast at h; unfold Chord; dsimp only at h ⊢
        rw [← mem_face_iff, ← mem_face_iff, arcSumFast_eq] at h; exact h
      | succ r =>
        cases r with
        | zero =>
          simp only [hv] at h ⊢
          unfold CapFast at h; unfold Cap
          rw [singleCapArr, List.getElem?_toArray] at h
          exact Has.mono h fun p ⟨hk, hsc, hcode, hmem⟩ =>
            ⟨hk, scalar_of_le m p.ring.debit hsc, wordOrdCode_sound q (turn v) (back v) p.ring.code hcode,
             mem_decode_of_hasFaceMask m _ _ _ hmem⟩
        | succ r =>
          cases r with
          | zero =>
            simp only [hv] at h ⊢
            unfold PatchFast at h; unfold Patch
            rw [deepPatchArr, List.getElem?_toArray] at h
            exact Has.mono h fun p ⟨hk, hcode, hmat, hdeb⟩ =>
              ⟨hk, wordOrdCode_sound q (turn v) (back v) p.ring.code hcode,
               matches_of_hasFaceMask m p _ hmat, cost_of_le m p.ring.debit hdeb⟩
          | succ r =>
            cases r with
            | zero =>
              simp only [hv] at h ⊢
              unfold CutFast at h; unfold Cut DiskCovering.N30.Lower.B17.Base16.B16.ElevenOrientedCaps.Prepared
              rw [cutPatchArr, List.getElem?_toArray] at h
              exact Has.mono h fun p ⟨hk, hsc, hcode, hnd, hmem⟩ =>
                ⟨hk, scalar_of_le m p.ring.debit hsc, wordOrdCode_sound q (turn v) (back v) p.ring.code hcode,
                 nodup_sites_of_nodup_triMask p.faces _ hnd,
                 fun f hf =>
                   let ⟨hin, hadj⟩ := hmem f hf
                   ⟨mem_decode_of_hasFaceMask m _ _ _ hin, by simpa [Fin.ofNat_eq_cast] using hadj⟩⟩
            | succ r =>
              cases r with
              | zero =>
                simp only [hv] at h ⊢
                unfold PatchFast at h; unfold Patch
                rw [truePatchArr, List.getElem?_toArray] at h
                exact Has.mono h fun p ⟨hk, hcode, hmat, hdeb⟩ =>
                  ⟨hk, wordOrdCode_sound q (turn v) (back v) p.ring.code hcode,
                   matches_of_hasFaceMask m p _ hmat, cost_of_le m p.ring.debit hdeb⟩
              | succ r =>
                simp only [hv] at h ⊢
                by_cases h0 : v / 8 = 0
                · simp only [h0, ite_true] at h ⊢; exact h
                · simp only [h0, ite_false] at h ⊢
                  by_cases h2 : v / 8 % 2 = 0
                  · simp only [h2, ite_true] at h ⊢
                    unfold ForbiddenChordFast at h; unfold ForbiddenChord
                    obtain ⟨he, h1, h2'⟩ := h
                    rw [chordEdgesTable, ofFn_getD_val] at he
                    obtain ⟨idx, hidx, heq⟩ := Array.any_eq_true.mp he
                    simp only [List.getElem_toArray, beq_iff_eq] at heq
                    have hmem : chordCode v ∈ DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.edges
                        (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.leader (target q)) := by
                      rw [← heq]; exact List.getElem_mem (by simpa using hidx)
                    exact ⟨hmem, (mem_face_iff _ _ _).mpr h1, (mem_face_iff _ _ _).mpr h2'⟩
                  · simp only [h2, ite_false] at h ⊢
                    unfold JointPatchFast at h; unfold JointPatch; dsimp only at h ⊢
                    rw [truePatchArr, List.getElem?_toArray] at h
                    exact Has.mono h fun p ⟨hk, hcode, hmat, hind, hprice⟩ =>
                      ⟨hk, wordOrdCode_sound q (turn (splitRow v)) (back (splitRow v)) p.ring.code hcode,
                       matches_of_hasFaceMask m p _ hmat,
                       fun i hi j hj hne => disjoint_of_disjointMask m i j (hind i hi j hj hne),
                       by simpa only [valenceFast_eq] using hprice⟩

theorem atlas : ∀q:Q,∀m:K,Report m q:=fun q m => by
  rcases atlasFast m q with hloc|hpaid|hmark
  · exact Or.inl (by rw [locTable_get] at hloc; exact hloc)
  · exact Or.inr (Or.inl hpaid)
  · exact Or.inr (Or.inr (marked_of_fast m q (lookup m q - 1) hmark))

theorem remaining (m:K) (q:Q) (ad:DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.Admitted m (word q)) (fixed:DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.loc m=0)
    (joint:DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.Joint m (word q)) (caps:DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.Caps m (word q))
    (ear:DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.Clear m (word q)) (cuts:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOrientedCaps.Clear m (word q))
    (extra:DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatches.Clear m (word q)) (extraJoint:DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatches.Split m (word q))
    (away:DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.Clear m (target q)): Open m q := by
  rcases atlas q m with gone|paid|mark
  · exact (gone fixed).elim
  · obtain ⟨p,look,sz,price,eq⟩:=holds (aligned q)
    exact (joint p (listed look) sz _ (Or.elim (supported m) Or.inr Or.inl) (price.trans (Nat.mul_le_mul_right _ paid)) _ _ eq).elim
  · let v:=lookup m q-1
    change Marked m q v at mark
    unfold Marked at mark
    split at mark
    · exact (Nat.not_lt_of_ge (ad.floor _) mark).elim
    · obtain ⟨diff,a,b,lo,hi⟩:=mark
      exact (ad.separated _ (in_disk m _) _ _ diff a b lo hi).elim
    · obtain ⟨a,b,c⟩:=mark
      exact (Nat.not_lt_of_ge (ad.chord _ (in_disk m _) _ _ a b) c).elim
    · obtain ⟨p,look,sz,pay,eq,hit⟩:=holds mark
      exact (caps p (List.mem_of_getElem? look) sz pay _ _ eq hit).elim
    · obtain ⟨p,look,sz,eq,hit,_⟩:=holds mark
      exact Bool.noConfusion (hit.symm.trans (ear p (List.mem_of_getElem? look) sz _ _ _ eq))
    · obtain ⟨p,look,sz,pay,eq,hit⟩:=holds mark
      exact (cuts p (List.mem_of_getElem? look) sz pay _ _ eq hit).elim
    · obtain ⟨p,look,sz,eq,hit,pay⟩:=holds mark
      exact Bool.noConfusion (hit.symm.trans (extra p (List.mem_of_getElem? look) sz (Or.elim pay Or.inr Or.inl) _ _ _ eq))
    · split at mark
      · exact mark
      · split at mark
        · obtain ⟨he,a,b⟩:=mark
          exact (away _ he _ (in_disk m _) a b).elim
        · obtain ⟨p,look,sz,eq,hit,independent,price⟩:=holds mark
          exact Bool.noConfusion (hit.symm.trans (extraJoint p (List.mem_of_getElem? look) sz _ _
            (Or.elim (supported m) Or.inr Or.inl) independent price _ _ _ eq))

theorem residue_empty : residue.size = 0 := by native_decide

theorem excluded (m:K) (q:Q) : ¬Open m q := by
  unfold Open
  rw [residue_empty]
  simp [contains]

theorem beyond_eight : ∀(m:K)(i:Fin 3),8<DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.degree m i → ∀q:Q,¬Open m q :=
  fun m _ _ q => excluded m q

theorem below_five : ∀(m:K)(i:Fin 3),DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.degree m i<5 → ∀q:Q,¬Open m q :=
  fun m _ _ q => excluded m q

def closedWords:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatchData.closed.decode.getD #[]
def Closed (u:U):Prop:=contains closedWords u.val 16 0 closedWords.size=true
instance (u:U):Decidable (Closed u):=by unfold Closed;infer_instance

def select (u:U):Q:=Fin.ofNat 3542 u.val

theorem select_target : ∀u:U,u=target (select u):=by native_decide

theorem complete_words : ∀u:U,Closed u → ∀m:K,¬Open m (select u) :=
  fun u _ m => excluded m (select u)

theorem unclosed (m:K) (u:U) (physical:∀q:Q,u=target q → Open m q) : ¬Closed u := by
  intro forbidden
  exact complete_words u forbidden m (physical (select u) (select_target u))

end DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder (I)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue (shellMove)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches (ordered)
open DiskCovering.N30.Lower.Classification (StrictModel)
open DiskCovering.N30.Lower.B16.Individual DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Fin.NatCast

abbrev W := Fin 290754
abbrev U := Fin DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularData.liveCount

def keys := DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularData.keys.decode.getD #[]
def active := DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularData.positive.decode.getD #[]
def bills := DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularData.billing.decode.getD #[]
def lands := DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularData.land.decode.getD #[]

def index : ℕ→ℕ→ℕ→ℕ→ℕ
  | _,0,_,_=>0
  | target,n+1,lo,hi=>
    let m:=(lo+hi)/2
    let key:=(keys[m]?.getD (-1)).toNat
    if target=key then m else if target<key then index target n lo m else index target n (m+1) hi

def key (a:W):=(keys[a.val]?.getD 0).toNat
def liveKey (a:U):=(active[a.val]?.getD 0).toNat
def seek (l:List ℕ):W:=Fin.ofNat 290754 (index (Nat.ofDigits 4 l.reverse) 21 0 290754)
def digit (xs:List ℕ) (i:I):=xs.getD i.val 0
def word (a:W):=digit (digits 12 (key a))
def live (a:U):=digit (digits 12 (liveKey a))
def adj (l:List ℕ):Prop:=∀i:I,digit l i+digit l (i+1)≤5
instance (l:List ℕ):Decidable (adj l):=by unfold adj;infer_instance

def known (l:List ℕ):=digits 12 (key (seek l))=l
instance (l:List ℕ):Decidable (known l):=by unfold known;infer_instance

private theorem keys_size : keys.size = 290754 := by native_decide

private theorem keys_lt : ∀ a : W, key a < 4 ^ 12 := by native_decide

private theorem keys_mono : ∀ i : Fin 290753,
    (keys[i.val]?.getD (-1)).toNat < (keys[i.val + 1]?.getD (-1)).toNat := by native_decide

private theorem keys_get_eq (idx : ℕ) (hidx : idx < 290754) :
    (keys[idx]?.getD (-1)).toNat = (keys[idx]?.getD 0).toNat := by
  have hlt : idx < keys.size := by rw [keys_size]; exact hidx
  simp [Array.getElem?_eq_getElem hlt]

private theorem keys_lt_of_lt {i j : ℕ} (hij : i < j) (hj : j < 290754) :
    (keys[i]?.getD (-1)).toNat < (keys[j]?.getD (-1)).toNat := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep := keys_mono ⟨k, by omega⟩
    by_cases h : i = k
    · subst h; exact hstep
    · exact (ih (by omega) (by omega)).trans hstep

private theorem index_eq_of_eq (t idx : ℕ) (hidx : idx < 290754)
    (heq : (keys[idx]?.getD (-1)).toNat = t) :
    ∀ n lo hi, lo ≤ idx → idx < hi → hi ≤ 290754 → hi - lo < 2 ^ n →
      index t n lo hi = idx := by
  intro n
  induction n with
  | zero =>
    intro lo hi hlo hhi _ hlen
    simp at hlen
    omega
  | succ n ih =>
    intro lo hi hlo hhi hhi2 hlen
    unfold index
    dsimp only
    set m := (lo + hi) / 2
    have hm_lt : m < 290754 := by omega
    by_cases h1 : t = (keys[m]?.getD (-1)).toNat
    · simp only [h1, ite_true]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := keys_lt_of_lt hlt hidx; omega
      · have := keys_lt_of_lt hgt hm_lt; omega
    · simp only [h1, ite_false]
      by_cases h2 : t < (keys[m]?.getD (-1)).toNat
      · simp only [h2, ite_true]
        have hidx_lt : idx < m := by
          by_contra hge
          have hle : m ≤ idx := Nat.le_of_not_lt hge
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact h1 heq.symm
          · have := keys_lt_of_lt hlt hidx; omega
        exact ih lo m hlo hidx_lt (by omega) (by rw [pow_succ'] at hlen; omega)
      · simp only [h2, ite_false]
        have hm_lt_idx : m < idx := by
          by_contra hge
          have hle : idx ≤ m := Nat.le_of_not_lt hge
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact h1 heq.symm
          · have := keys_lt_of_lt hlt hm_lt; omega
        exact ih (m + 1) hi hm_lt_idx hhi hhi2 (by rw [pow_succ'] at hlen; omega)

private theorem ofDigits_div_mod (r : List ℕ) (hlt : ∀ d ∈ r, d < 4) :
    ∀ m (hm : m < r.length), Nat.ofDigits 4 r / 4 ^ m % 4 = r[m] := by
  induction r with
  | nil => intro m hm; simp at hm
  | cons d rs ih =>
    have hd : d < 4 := hlt d List.mem_cons_self
    have hrs : ∀ x ∈ rs, x < 4 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    intro m hm
    cases m with
    | zero =>
      simp only [Nat.ofDigits_cons, pow_zero, Nat.div_one, List.getElem_cons_zero]
      omega
    | succ m =>
      simp only [Nat.ofDigits_cons, List.getElem_cons_succ]
      have hdiv : (d + 4 * Nat.ofDigits 4 rs) / 4 ^ (m + 1) = Nat.ofDigits 4 rs / 4 ^ m := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        congr 1
        omega
      rw [hdiv]
      exact ih hrs m (by simpa using hm)

private theorem digits_ofDigits_reverse (k : ℕ) (l : List ℕ) (hlen : l.length = k)
    (hlt : ∀ d ∈ l, d < 4) : digits k (Nat.ofDigits 4 l.reverse) = l := by
  apply List.ext_getElem (by simp [digits, hlen])
  intro j hj _
  have hjk : j < k := by simpa [digits] using hj
  simp only [digits, List.getElem_map, List.getElem_range]
  have hlt' : ∀ d ∈ l.reverse, d < 4 := fun d hd => hlt d (List.mem_reverse.mp hd)
  have hm : k - 1 - j < l.reverse.length := by rw [List.length_reverse, hlen]; omega
  rw [ofDigits_div_mod l.reverse hlt' (k - 1 - j) hm, List.getElem_reverse]
  congr 1
  omega

private theorem digits_succ_eq (k code : ℕ) :
    digits (k + 1) code = digits k (code / 4) ++ [code % 4] := by
  apply List.ext_getElem (by simp [digits])
  intro j hj _
  have hjk : j < k + 1 := by simpa [digits] using hj
  simp only [digits, List.getElem_map, List.getElem_range]
  by_cases h : j < k
  · rw [List.getElem_append_left (by simp [h])]
    simp only [List.getElem_map, List.getElem_range]
    rw [Nat.div_div_eq_div_mul]
    have heq : 4 * 4 ^ (k - 1 - j) = 4 ^ (k + 1 - 1 - j) := by
      rw [← pow_succ']; congr 1; omega
    rw [heq]
  · have hjeq : j = k := by omega
    subst hjeq
    rw [List.getElem_append_right (by simp)]
    simp

private theorem ofDigits_reverse_digits (k code : ℕ) (hlt : code < 4 ^ k) :
    Nat.ofDigits 4 (digits k code).reverse = code := by
  induction k generalizing code with
  | zero =>
    simp only [pow_zero] at hlt
    simp [digits]; omega
  | succ k ih =>
    rw [digits_succ_eq, List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
    have hdiv : code / 4 < 4 ^ k := by rw [pow_succ] at hlt; omega
    rw [ih (code / 4) hdiv]
    omega

private theorem known_of_hit (l : List ℕ) (hlen : l.length = 12) (hlt : ∀ d ∈ l, d < 4)
    (idx : ℕ) (hidx : idx < 290754) (heq : (keys[idx]?.getD (-1)).toNat = Nat.ofDigits 4 l.reverse) :
    known l := by
  unfold known seek
  have hindex : index (Nat.ofDigits 4 l.reverse) 21 0 290754 = idx :=
    index_eq_of_eq _ idx hidx heq 21 0 290754 (Nat.zero_le _) hidx le_rfl (by decide)
  rw [hindex]
  have hmod : (Fin.ofNat 290754 idx).val = idx := Nat.mod_eq_of_lt hidx
  have hkey : key (Fin.ofNat 290754 idx) = Nat.ofDigits 4 l.reverse := by
    unfold key
    rw [hmod, ← keys_get_eq idx hidx, heq]
  rw [hkey]
  exact digits_ofDigits_reverse 12 l hlen hlt

private def keyIndexMap : Std.HashMap ℕ ℕ := Id.run do
  let mut m : Std.HashMap ℕ ℕ := Std.HashMap.emptyWithCapacity 290754
  let mut idx : ℕ := 0
  for x in keys do
    m := m.insert x.toNat idx
    idx := idx + 1
  return m

private def hasKey (code : ℕ) : Bool :=
  match keyIndexMap[code]? with
  | none => false
  | some idx => idx < 290754 && (keys[idx]?.getD (-1)).toNat == code

private theorem hasKey_sound (code : ℕ) (h : hasKey code = true) :
    ∃ idx < 290754, (keys[idx]?.getD (-1)).toNat = code := by
  unfold hasKey at h
  cases hm : keyIndexMap[code]? with
  | none => simp [hm] at h
  | some idx =>
    simp only [hm, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨idx, h.1, h.2⟩

private theorem known_of_hasKey (l : List ℕ) (hlen : l.length = 12) (hlt : ∀ d ∈ l, d < 4)
    (h : hasKey (Nat.ofDigits 4 l.reverse) = true) : known l := by
  obtain ⟨idx, hidx, heq⟩ := hasKey_sound _ h
  exact known_of_hit l hlen hlt idx hidx heq

private def rot1Code (k : ℕ) : ℕ := ((k % 4 ^ 11) * 4) + (k / 4 ^ 11)

private def revDigits : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, k, acc => revDigits n (k / 4) (acc * 4 + k % 4)

private def ref0Code (k : ℕ) : ℕ := (k / 4 ^ 11) * 4 ^ 11 + revDigits 11 (k % 4 ^ 11) 0

private def ordCode12 (k : ℕ) (g : I) (b : Bool) : ℕ :=
  let r := rot1Code^[g.val] k
  if b then ref0Code r else r

private theorem rot1Code_lt {k : ℕ} (hk : k < 4 ^ 12) : rot1Code k < 4 ^ 12 := by
  unfold rot1Code
  have h1 : k % 4 ^ 11 < 4 ^ 11 := Nat.mod_lt _ (by decide)
  have h2 : k / 4 ^ 11 < 4 := by omega
  omega

private theorem ofDigits_append_singleton (l : List ℕ) (d : ℕ) :
    Nat.ofDigits 4 (l ++ [d]) = Nat.ofDigits 4 l + d * 4 ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, List.length_cons, ih, pow_succ']
    ring

private theorem revDigits_eq (n k acc : ℕ) :
    revDigits n k acc = acc * 4 ^ n + Nat.ofDigits 4 (digits n k) := by
  induction n generalizing k acc with
  | zero => simp [revDigits, digits]
  | succ n ih =>
    rw [revDigits, ih, digits_succ_eq, ofDigits_append_singleton]
    have hlen : (digits n (k / 4)).length = n := by simp [digits]
    rw [hlen, pow_succ']
    ring

private theorem digits_12_split (k : ℕ) (hk : k < 4 ^ 12) :
    digits 12 k = (k / 4 ^ 11) :: digits 11 (k % 4 ^ 11) := by
  apply List.ext_getElem (by simp [digits])
  intro j hj _
  have hj12 : j < 12 := by simpa [digits] using hj
  cases j with
  | zero =>
    simp only [digits, List.getElem_map, List.getElem_range, List.getElem_cons_zero]
    have hlt : k / 4 ^ 11 < 4 := by omega
    exact Nat.mod_eq_of_lt hlt
  | succ j =>
    simp only [digits, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
    have hpow : 4 ^ (11 - (j + 1)) = 4 ^ (10 - j) := by congr 1; omega
    rw [hpow]
    have h11 : 4 ^ 11 = 4 ^ (10 - j) * (4 * 4 ^ j) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hq : k = k % 4 ^ 11 + 4 ^ (10 - j) * (4 * (4 ^ j * (k / 4 ^ 11))) := by
      calc k = k % 4 ^ 11 + 4 ^ 11 * (k / 4 ^ 11) := (Nat.mod_add_div k (4 ^ 11)).symm
        _ = k % 4 ^ 11 + (4 ^ (10 - j) * (4 * 4 ^ j)) * (k / 4 ^ 11) := by rw [h11]
        _ = k % 4 ^ 11 + 4 ^ (10 - j) * (4 * (4 ^ j * (k / 4 ^ 11))) := by ring
    have hdiv : k / 4 ^ (10 - j) = (k % 4 ^ 11) / 4 ^ (10 - j) + 4 * (4 ^ j * (k / 4 ^ 11)) := by
      conv_lhs => rw [hq]
      exact Nat.add_mul_div_left _ _ (by positivity)
    rw [hdiv, Nat.add_mul_mod_self_left]

private theorem ordered_rot1_eq (k : ℕ) (hk : k < 4 ^ 12) :
    ordered (digit (digits 12 k)) 1 false = digits 11 (k % 4 ^ 11) ++ [k / 4 ^ 11] := by
  apply List.ext_getElem (by simp [ordered, digits])
  intro j hj _
  have hj12 : j < 12 := by simpa [ordered] using hj
  simp only [ordered, List.getElem_ofFn]
  rw [digit, List.getD_eq_getElem _ _ (by simp [digits])]
  have hsh : (shellMove 1 false ⟨j, hj12⟩).val = (1 + j) % 12 := by
    simp [shellMove, Fin.val_add]
  simp only [hsh, digits_12_split k hk]
  by_cases h : j < 11
  · have hmod : (1 + j) % 12 = j + 1 := by omega
    have hlen11 : j < (digits 11 (k % 4 ^ 11)).length := by simp [digits, h]
    simp only [hmod, List.getElem_cons_succ, List.getElem_append_left hlen11]
  · have hjeq : j = 11 := by omega
    subst hjeq
    have hmod : (1 + 11) % 12 = 0 := rfl
    have hlen11 : (digits 11 (k % 4 ^ 11)).length = 11 := by simp [digits]
    simp only [hmod, List.getElem_cons_zero, List.getElem_append_right (le_of_eq hlen11), hlen11,
      Nat.sub_self, List.getElem_cons_zero]

private theorem digits_rot1Code (k : ℕ) (hk : k < 4 ^ 12) :
    digits 12 (rot1Code k) = ordered (digit (digits 12 k)) 1 false := by
  rw [ordered_rot1_eq k hk]
  have hcode : Nat.ofDigits 4 (digits 11 (k % 4 ^ 11) ++ [k / 4 ^ 11]).reverse = rot1Code k := by
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons,
      ofDigits_reverse_digits 11 (k % 4 ^ 11) (Nat.mod_lt _ (by decide))]
    unfold rot1Code; ring
  rw [← hcode]
  apply digits_ofDigits_reverse 12 _ (by simp [digits])
  intro d hd
  rcases List.mem_append.mp hd with h1 | h2
  · simp only [digits, List.mem_map, List.mem_range] at h1
    obtain ⟨_, _, rfl⟩ := h1
    exact Nat.mod_lt _ (by decide)
  · simp only [List.mem_singleton] at h2; subst h2; omega

private theorem ordered_ref0_eq (k : ℕ) (hk : k < 4 ^ 12) :
    ordered (digit (digits 12 k)) 0 true = (k / 4 ^ 11) :: (digits 11 (k % 4 ^ 11)).reverse := by
  apply List.ext_getElem (by simp [ordered, digits])
  intro j hj _
  have hj12 : j < 12 := by simpa [ordered] using hj
  simp only [ordered, List.getElem_ofFn]
  rw [digit, List.getD_eq_getElem _ _ (by simp [digits])]
  cases j with
  | zero =>
    have hsh : (shellMove 0 true ⟨0, hj12⟩).val = 0 := by simp [shellMove]
    simp only [hsh, digits_12_split k hk, List.getElem_cons_zero]
  | succ j =>
    have hsh : (shellMove 0 true ⟨j + 1, hj12⟩).val = 11 - j := by
      simp only [shellMove, ite_true, zero_add, Fin.val_neg']
      omega
    have hpos : 11 - j = (10 - j) + 1 := by omega
    simp only [hsh, digits_12_split k hk, hpos, List.getElem_cons_succ, List.getElem_reverse]
    congr 1

private theorem digits_ref0Code (k : ℕ) (hk : k < 4 ^ 12) :
    digits 12 (ref0Code k) = ordered (digit (digits 12 k)) 0 true := by
  rw [ordered_ref0_eq k hk]
  have hcode : Nat.ofDigits 4 ((k / 4 ^ 11) :: (digits 11 (k % 4 ^ 11)).reverse).reverse = ref0Code k := by
    rw [List.reverse_cons, List.reverse_reverse, ofDigits_append_singleton]
    have hlen : (digits 11 (k % 4 ^ 11)).length = 11 := by simp [digits]
    rw [hlen]
    have hrev := revDigits_eq 11 (k % 4 ^ 11) 0
    simp only [zero_mul, zero_add] at hrev
    unfold ref0Code
    rw [hrev]; ring
  rw [← hcode]
  apply digits_ofDigits_reverse 12 _ (by simp [digits])
  intro d hd
  rcases List.mem_cons.mp hd with rfl | h2
  · omega
  · have h2' := List.mem_reverse.mp h2
    simp only [digits, List.mem_map, List.mem_range] at h2'
    obtain ⟨_, _, rfl⟩ := h2'
    exact Nat.mod_lt _ (by decide)

private theorem digits_ordCode12 (k : ℕ) (hk : k < 4 ^ 12) (g : I) (b : Bool) :
    digits 12 (ordCode12 k g b) = ordered (digit (digits 12 k)) g b := by
  have hrot : ∀ n : ℕ, rot1Code^[n] k < 4 ^ 12 ∧
      digits 12 (rot1Code^[n] k) = ordered (digit (digits 12 k)) (Fin.ofNat 12 n) false := by
    intro n
    induction n with
    | zero =>
      refine ⟨hk, ?_⟩
      apply List.ext_getElem (by simp [digits, ordered])
      intro j hj _
      have hj12 : j < 12 := by simpa [digits] using hj
      simp only [ordered, List.getElem_ofFn]
      rw [digit, List.getD_eq_getElem _ _ (by simp [digits])]
      have hsh : (shellMove (Fin.ofNat 12 0) false ⟨j, hj12⟩).val = j := by
        simp [shellMove, Fin.ofNat_eq_cast]
      simp only [hsh]
      rfl
    | succ n ih =>
      obtain ⟨hlt, hdig⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨rot1Code_lt hlt, ?_⟩
      rw [digits_rot1Code _ hlt, hdig]
      apply List.ext_getElem (by simp [ordered])
      intro j hj _
      have hj12 : j < 12 := by simpa [ordered] using hj
      simp only [ordered, List.getElem_ofFn, digit]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      congr 1
      simp only [shellMove, Bool.false_eq_true, ite_false, Fin.val_add, Fin.ofNat_eq_cast, Fin.val_natCast]
      omega
  obtain ⟨hrlt, hrdig⟩ := hrot g.val
  have hg : Fin.ofNat 12 g.val = g := Fin.ext (Nat.mod_eq_of_lt g.isLt)
  rw [hg] at hrdig
  cases b
  · simpa [ordCode12] using hrdig
  · simp only [ordCode12, ite_true]
    rw [digits_ref0Code _ hrlt, hrdig]
    apply List.ext_getElem (by simp [ordered])
    intro j hj _
    have hj12 : j < 12 := by simpa [ordered] using hj
    simp only [ordered, List.getElem_ofFn, digit]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    congr 1
    simp [shellMove]

private theorem invariant_gen : ∀ a : W,
    hasKey (rot1Code (key a)) = true ∧ hasKey (ref0Code (key a)) = true := by native_decide

private theorem known_digits_key (a : W) : known (digits 12 (key a)) := by
  have hcode : Nat.ofDigits 4 (digits 12 (key a)).reverse = key a :=
    ofDigits_reverse_digits 12 (key a) (keys_lt a)
  exact known_of_hit (digits 12 (key a)) (by simp [digits])
    (by
      intro d hd
      simp only [digits, List.mem_map, List.mem_range] at hd
      obtain ⟨_, _, rfl⟩ := hd
      exact Nat.mod_lt _ (by decide))
    a.val a.isLt (by rw [hcode, keys_get_eq a.val a.isLt]; rfl)

private theorem known_rot1 (a : W) : known (ordered (word a) 1 false) := by
  have h := (invariant_gen a).1
  unfold word
  rw [← digits_rot1Code (key a) (keys_lt a)]
  have hlt := rot1Code_lt (keys_lt a)
  rw [← ofDigits_reverse_digits 12 (rot1Code (key a)) hlt] at h
  apply known_of_hasKey _ (by simp [digits]) _ h
  intro d hd
  simp only [digits, List.mem_map, List.mem_range] at hd
  obtain ⟨_, _, rfl⟩ := hd
  exact Nat.mod_lt _ (by decide)

private theorem known_ref0 (a : W) : known (ordered (word a) 0 true) := by
  have h := (invariant_gen a).2
  unfold word
  rw [← digits_ref0Code (key a) (keys_lt a)]
  have hlt : ref0Code (key a) < 4 ^ 12 := by
    have hk := keys_lt a
    unfold ref0Code
    have hrev := revDigits_eq 11 (key a % 4 ^ 11) 0
    simp only [zero_mul, zero_add] at hrev
    rw [hrev]
    have hof : Nat.ofDigits 4 (digits 11 (key a % 4 ^ 11)) < 4 ^ 11 := by
      have hb : ∀ (l : List ℕ), (∀ d ∈ l, d < 4) → Nat.ofDigits 4 l < 4 ^ l.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          have hx := hl x List.mem_cons_self
          have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
          simp only [Nat.ofDigits_cons, List.length_cons, pow_succ']
          omega
      have h1 := hb (digits 11 (key a % 4 ^ 11)) (by
        intro d hd; simp only [digits, List.mem_map, List.mem_range] at hd
        obtain ⟨_, _, rfl⟩ := hd; exact Nat.mod_lt _ (by decide))
      simpa [digits] using h1
    omega
  rw [← ofDigits_reverse_digits 12 (ref0Code (key a)) hlt] at h
  apply known_of_hasKey _ (by simp [digits]) _ h
  intro d hd
  simp only [digits, List.mem_map, List.mem_range] at hd
  obtain ⟨_, _, rfl⟩ := hd
  exact Nat.mod_lt _ (by decide)

theorem invariant : ∀(a:W)(g:I)(b:Bool),known (ordered (word a) g b) := by
  have hrot : ∀ (n : ℕ) (a : W), known (ordered (word a) (Fin.ofNat 12 n) false) := by
    intro n
    induction n with
    | zero =>
      intro a
      have heq : ordered (word a) (Fin.ofNat 12 0) false = digits 12 (key a) := by
        apply List.ext_getElem (by simp [ordered, digits])
        intro j hj _
        have hj12 : j < 12 := by simpa [ordered] using hj
        simp only [ordered, List.getElem_ofFn]
        rw [word, digit, List.getD_eq_getElem _ _ (by simp [digits])]
        have hsh : (shellMove (Fin.ofNat 12 0) false ⟨j, hj12⟩).val = j := by
          simp [shellMove, Fin.ofNat_eq_cast]
        simp only [hsh]
      rw [heq]
      exact known_digits_key a
    | succ n ih =>
      intro a
      let a' := seek (ordered (word a) (Fin.ofNat 12 n) false)
      have ha' : digits 12 (key a') = ordered (word a) (Fin.ofNat 12 n) false := ih a
      have hstep : ordered (word a') 1 false = ordered (word a) (Fin.ofNat 12 (n + 1)) false := by
        apply List.ext_getElem (by simp [ordered])
        intro j hj _
        have hj12 : j < 12 := by simpa [ordered] using hj
        simp only [ordered, List.getElem_ofFn, word, ha', digit]
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
        congr 1
        simp only [shellMove, Bool.false_eq_true, ite_false, Fin.val_add, Fin.ofNat_eq_cast, Fin.val_natCast]
        omega
      rw [← hstep]
      exact known_rot1 a'
  intro a g b
  have hg : Fin.ofNat 12 g.val = g := Fin.ext (Nat.mod_eq_of_lt g.isLt)
  have hfg : known (ordered (word a) g false) := by
    rw [← hg]; exact hrot g.val a
  cases b
  · exact hfg
  · let a' := seek (ordered (word a) g false)
    have ha' : digits 12 (key a') = ordered (word a) g false := hfg
    have href : ordered (word a') 0 true = ordered (word a) g true := by
      apply List.ext_getElem (by simp [ordered])
      intro j hj _
      have hj12 : j < 12 := by simpa [ordered] using hj
      simp only [ordered, List.getElem_ofFn, word, ha', digit]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      congr 1
      simp [shellMove]
    rw [← href]
    exact known_ref0 a'

theorem digit_ofFn (v:I→ℕ):digit (List.ofFn v)=v := by
  funext i
  rw [digit,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

def tail (a:W):U:=Fin.ofNat DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularData.liveCount (lands[a.val]?.getD DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularData.liveCount).toNat
def bill (a:W):=(bills[a.val]?.getD 0).toNat
def row (index:ℕ):Option Row:=
  if h:index<6513 then some (entry ⟨index,h⟩) else if (index-6513)%2=0 then
    DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings.rows[(index-6513)/2]? else DiskCovering.N30.Lower.B17.Base16.B16.TwelveJointRings.rows[(index-6513)/2]?

theorem listed {n:ℕ} {p:Row} (h:row n=some p) :
    (∃i:Fin 6513,p=entry i) ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings.rows ∨ p∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveJointRings.rows := by
  unfold row at h
  split at h
  · exact Or.inl ⟨_,(Option.some.inj h).symm⟩
  · split at h
    · exact Or.inr (Or.inl (List.mem_of_getElem? h))
    · exact Or.inr (Or.inr (List.mem_of_getElem? h))

private def newRingsArr := DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings.rows.toArray
private def jointRingsArr := DiskCovering.N30.Lower.B17.Base16.B16.TwelveJointRings.rows.toArray

private def rowFast (index:ℕ):Option Row:=
  if h:index<6513 then some (entry ⟨index,h⟩) else if (index-6513)%2=0 then
    newRingsArr[(index-6513)/2]? else jointRingsArr[(index-6513)/2]?

private theorem rowFast_eq (index:ℕ) : rowFast index = row index := by
  unfold rowFast row newRingsArr jointRingsArr
  split
  · rfl
  · split <;> exact List.getElem?_toArray

def Cert (a:W):Prop:=
  word a=live (tail a) ∨
  match row (bill a/24) with
  | none=>False
  | some p=>p.k=12 ∧ p.debit=0 ∧ digits 12 p.code=ordered (word a) (Fin.ofNat 12 (bill a/2%12)) (decide (bill a%2=1))

instance (a:W):Decidable (Cert a):=by
  unfold Cert
  cases row (bill a/24) <;> infer_instance

private def CertFast (a:W):Prop:=
  key a = liveKey (tail a) ∨
  match rowFast (bill a/24) with
  | none=>False
  | some p=>p.k=12 ∧ p.debit=0 ∧ p.code = ordCode12 (key a) (Fin.ofNat 12 (bill a/2%12)) (decide (bill a%2=1))

private instance (a:W):Decidable (CertFast a):=by
  unfold CertFast
  cases rowFast (bill a/24) <;> infer_instance

set_option maxRecDepth 100000 in
private theorem remaindersFast : ∀a:W,CertFast a := by native_decide

theorem remainders : ∀a:W,Cert a := fun a => by
  rcases remaindersFast a with hlive | hrow
  · exact Or.inl (by unfold word live; rw [hlive])
  · right
    rw [rowFast_eq] at hrow
    cases hr : row (bill a / 24) with
    | none => rw [hr] at hrow; exact hrow
    | some p =>
      rw [hr] at hrow
      obtain ⟨hk, hd, hcode⟩ := hrow
      exact ⟨hk, hd, by rw [hcode]; exact digits_ordCode12 (key a) (keys_lt a) _ _⟩

theorem positive {m:Fin 814} {v:I→ℕ} (h:DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.Joint m v) (got:∃a:W,v=word a) :
    ∃a:U,v=live a := by
  obtain ⟨a,rfl⟩:=got
  rcases remainders a with yes|bad
  · exact ⟨tail a,yes⟩
  · cases get:row (bill a/24) with
    | none=>simp only [get] at bad
    | some p=>
      rw [get] at bad
      obtain ⟨size,free,align⟩:=bad
      exact (h p (listed get) size 0 (Or.inr (Nat.zero_le _)) (by simp [free]) _ _ align).elim

private def isMinRotCode12 (k : ℕ) : Bool :=
  let rec go : ℕ → ℕ → Bool
    | 0, _ => true
    | n + 1, cur =>
      let nxt := rot1Code cur
      if nxt < k then false else go n nxt
  go 11 k

private def setMin (ub : Array ℕ) (s t val : ℕ) : Array ℕ :=
  let idx := s * 17 + t
  if val < ub.getD idx 2000000000 then ub.setIfInBounds idx val else ub

private def relaxMono (ub : Array ℕ) (s : ℕ) : ℕ → ℕ → Array ℕ
  | 0, _ => ub
  | k + 1, val =>
    let idx := s * 17 + (k + 1)
    if val < ub.getD idx 2000000000 then
      relaxMono (ub.setIfInBounds idx val) s k val
    else ub

private def relaxSpan (ub : Array ℕ) (s t sp cost : ℕ) : Array ℕ :=
  if sp == 0 then ub else
    let cur := ub.getD (s * 17 + t) 2000000000
    if cur < 1000000000 then
      relaxMono ub s (min 16 (t + sp)) (cur + cost)
    else ub

private def relaxStartAux (singleSpan doubleSpan : Array ℕ) (s : ℕ) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, ub => ub
  | n + 1, t, ub =>
    let cur := ub.getD (s * 17 + t) 2000000000
    let ub1 :=
      if cur < 1000000000 then
        let u := (s + t) % 16
        let ub' := setMin ub s (t + 1) (cur + 69966142)
        let ub'' := relaxSpan ub' s t (singleSpan.getD u 0) 226961000
        relaxSpan ub'' s t (doubleSpan.getD u 0) 337280000
      else ub
    relaxStartAux singleSpan doubleSpan s n (t + 1) ub1

private def initRefute (singleSpan doubleSpan : Array ℕ) : ℕ → ℕ → Array ℕ → Option (Array ℕ)
  | 0, _, ub => some ub
  | n + 1, s, ub =>
    let ub1 := setMin ub s 0 0
    let ub2 := relaxStartAux singleSpan doubleSpan s 16 0 ub1
    if ub2.getD (s * 17 + 16) 2000000000 < 1000000000 then none
    else initRefute singleSpan doubleSpan n (s + 1) ub2

private def buildPref (d : Array ℕ) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, pref => pref
  | n + 1, i, pref =>
    let p := pref.getD i 0 + d.getD i 0
    buildPref d n (i + 1) (pref.setIfInBounds (i + 1) p)

private def buildSpans (d pref : Array ℕ) : ℕ → ℕ → Array ℕ × Array ℕ → Array ℕ × Array ℕ
  | 0, _, st => st
  | n + 1, i, (s1, s2) =>
    let u := pref.getD i 0 % 16
    let di := d.getD i 0
    let dj := d.getD ((i + 1) % 12) 0
    let s1' := if 1 + di > s1.getD u 0 then s1.setIfInBounds u (1 + di) else s1
    let s2' := if 1 + di + dj > s2.getD u 0 then s2.setIfInBounds u (1 + di + dj) else s2
    buildSpans d pref n (i + 1) (s1', s2')

private def matchWordAux (d rw : Array ℕ) (i : ℕ) (back : Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, j =>
    let idx := if back then (i + 12 - j) % 12 else (i + j) % 12
    if d.getD idx 0 == rw.getD j 0 then matchWordAux d rw i back n (j + 1) else false

private def bookPrepared : List (DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row × Array ℕ × ℕ × ℕ) :=
  DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.book.map fun r =>
    (r, r.word.toArray, (⌈r.lo * 1000000000⌉).toNat, (⌊r.hi * 1000000000⌋).toNat)

private theorem book_bounds_ok :
    ∀ r ∈ DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.book,
      (0 : ℚ) ≤ r.lo ∧ (0 : ℚ) ≤ r.hi ∧ 1 ≤ r.span ∧ r.span ≤ 15 := by native_decide

private def tryMount (d : Array ℕ) (dList : List ℕ) (pref : Array ℕ)
    (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) (rw : Array ℕ) (loT hiT : ℕ)
    (i : Fin 12) (back : Bool) (st : Array ℕ × Bool) : Option (Array ℕ × Bool) :=
  if !matchWordAux d rw i.val back rw.size 0 then some st
  else
    let u := (if back then pref.getD i.val 0 + d.getD i.val 0 + 1 + 16 - r.span else pref.getD i.val 0) % 16
    let cur := st.1.getD (u * 17 + r.span) 2000000000
    if cur ≤ hiT && loT < cur then
      if (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 dList r i back).matches 0 dList r then
        if loT + st.1.getD (((u + r.span) % 16) * 17 + (16 - r.span)) 2000000000 < 1000000000 then none
        else some (relaxMono st.1 u r.span loT, true)
      else some st
    else some st

private def applyMounts (d : Array ℕ) (dList : List ℕ) (pref : Array ℕ)
    (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) (rw : Array ℕ) (loT hiT : ℕ) :
    ℕ → ℕ → Array ℕ × Bool → Option (Array ℕ × Bool)
  | 0, _, st => some st
  | n + 1, i, st =>
    let fi : Fin 12 := Fin.ofNat 12 i
    match tryMount d dList pref r rw loT hiT fi false st with
    | none => none
    | some st1 =>
      match tryMount d dList pref r rw loT hiT fi true st1 with
      | none => none
      | some st2 => applyMounts d dList pref r rw loT hiT n (i + 1) st2

private def composeD2 (a d1 c1 mid : ℕ) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, ub => ub
  | n + 1, d2, ub =>
    let tot := c1 + ub.getD (mid * 17 + d2) 2000000000
    composeD2 a d1 c1 mid n (d2 + 1) (setMin ub a (d1 + d2) tot)

private def composeA (mid : ℕ) : ℕ → ℕ → Array ℕ → Option (Array ℕ)
  | 0, _, ub => some ub
  | n + 1, a, ub =>
    let d1 := (mid + 16 - a) % 16
    let ub' :=
      if d1 > 0 then
        let c1 := ub.getD (a * 17 + d1) 2000000000
        if c1 < 1000000000 then composeD2 a d1 c1 mid (16 - d1) 1 ub else ub
      else ub
    if ub'.getD (a * 17 + 16) 2000000000 < 1000000000 then none
    else composeA mid n (a + 1) ub'

private def recloseAll : ℕ → ℕ → Array ℕ → Option (Array ℕ)
  | 0, _, ub => some ub
  | n + 1, mid, ub =>
    match composeA mid 16 0 ub with
    | none => none
    | some ub' => recloseAll n (mid + 1) ub'

private def applyBook (d : Array ℕ) (dList : List ℕ) (pref : Array ℕ) :
    List (DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row × Array ℕ × ℕ × ℕ) → Array ℕ → Option (Array ℕ)
  | [], ub => some ub
  | (r, rw, loT, hiT) :: rs, ub =>
    match applyMounts d dList pref r rw loT hiT 12 0 (ub, false) with
    | none => none
    | some (ub1, changed) =>
      if changed then
        match recloseAll 16 0 ub1 with
        | none => none
        | some ub2 => applyBook d dList pref rs ub2
      else applyBook d dList pref rs ub1

private def refuteFrom (d : Array ℕ) (dList : List ℕ) (pref s1 s2 initArr : Array ℕ) : Bool :=
  match initRefute s1 s2 16 0 initArr with
  | none => true
  | some ub =>
    match applyBook d dList pref bookPrepared ub with
    | none => true
    | some _ => false

private def refuteFull (d : Array ℕ) : Bool :=
  let pref := buildPref d 12 0 (Array.replicate 13 0)
  let (s1, s2) := buildSpans d pref 12 0 (Array.replicate 16 0, Array.replicate 16 0)
  refuteFrom d d.toList pref s1 s2 (Array.replicate (16 * 17) 2000000000)

private def dfsComplete (firstD : ℕ) : ℕ → ℕ → ℕ → ℕ → Array ℕ → Bool
  | 0, rem, prev, code, acc =>
    if rem != 0 || prev + firstD > 5 then true
    else if !isMinRotCode12 code then true
    else if hasKey code then true
    else refuteFull acc
  | left + 1, rem, prev, code, acc =>
    if rem > 3 * (left + 1) || firstD * (left + 1) > rem then true
    else
      let tryD (d : ℕ) : Bool :=
        if d < firstD || d > rem || prev + d > 5 then true
        else dfsComplete firstD left (rem - d) d (code * 4 + d) (acc.push d)
      tryD 0 && tryD 1 && tryD 2 && tryD 3

private def completeFast : Bool :=
  dfsComplete 0 11 16 0 0 #[0] && dfsComplete 1 11 15 1 1 #[1]

set_option maxRecDepth 1000000 in
private theorem complete_fast : completeFast = true := by native_decide

private def ValidUB (y : ℕ → ℝ) (ub : Array ℕ) : Prop :=
  ∀ s < 16, ∀ t ≤ 16, 1000000000 * (y (s + t) - y s) ≤ (ub.getD (s * 17 + t) 2000000000 : ℝ)

private def ValidOpt (y : ℕ → ℝ) (o : Option (Array ℕ)) : Prop :=
  ∃ ub, o = some ub ∧ ValidUB y ub

private theorem setIfInBounds_getD {α : Type*} (a : Array α) (i j : ℕ) (v d : α) :
    (a.setIfInBounds i v).getD j d = if i < a.size ∧ j = i then v else a.getD j d := by
  by_cases hi : i < a.size
  · simp only [Array.setIfInBounds, hi, dite_true, true_and]
    by_cases hji : j = i
    · subst hji
      simp [Array.getD, hi]
    · simp only [hji, ite_false]
      by_cases hj : j < a.size
      · simp [Array.getD, hj, Array.getElem_set_ne hi hj (Ne.symm hji)]
      · simp [Array.getD, hj]
  · simp [Array.setIfInBounds, hi]

private theorem setMin_valid {y : ℕ → ℝ} {ub : Array ℕ} (hy : ValidUB y ub)
    {s t val : ℕ} (_hs : s < 16) (ht : t ≤ 16) (h : 1000000000 * (y (s + t) - y s) ≤ (val : ℝ)) :
    ValidUB y (setMin ub s t val) := by
  intro s' hs' t' ht'
  unfold setMin
  dsimp only
  split
  · rw [setIfInBounds_getD]
    split
    · rename_i heq
      have hst : s' = s ∧ t' = t := by omega
      rw [hst.1, hst.2]
      exact h
    · exact hy s' hs' t' ht'
  · exact hy s' hs' t' ht'

private theorem relaxMono_valid {y : ℕ → ℝ} (hmono : ∀ a b, a ≤ b → y a ≤ y b)
    {ub : Array ℕ} (hy : ValidUB y ub) {s k val : ℕ} (_hs : s < 16) (hk : k ≤ 16)
    (h : 1000000000 * (y (s + k) - y s) ≤ (val : ℝ)) :
    ValidUB y (relaxMono ub s k val) := by
  induction k generalizing ub with
  | zero => exact hy
  | succ k ih =>
    unfold relaxMono
    dsimp only
    split
    · apply ih
      · intro s' hs' t' ht'
        rw [setIfInBounds_getD]
        split
        · rename_i heq
          have hst : s' = s ∧ t' = k + 1 := by omega
          rw [hst.1, hst.2]
          exact h
        · exact hy s' hs' t' ht'
      · omega
      · have hle : y (s + k) ≤ y (s + (k + 1)) := hmono _ _ (by omega)
        linarith only [h, hle]
    · exact hy

private theorem relaxSpan_valid {y : ℕ → ℝ}
    (hmono : ∀ a b, a ≤ b → y a ≤ y b)
    (hmod : ∀ a d, y (a + d) - y a = y (a % 16 + d) - y (a % 16))
    {ub : Array ℕ} (hy : ValidUB y ub) {s t sp cost : ℕ} (hs : s < 16) (ht : t < 16)
    (hsp : sp > 0 → 1000000000 * (y ((s + t) % 16 + sp) - y ((s + t) % 16)) ≤ (cost : ℝ)) :
    ValidUB y (relaxSpan ub s t sp cost) := by
  unfold relaxSpan
  dsimp only
  split
  · exact hy
  · rename_i hne
    have hpos : sp > 0 := by simp at hne; omega
    split
    · apply relaxMono_valid hmono hy hs (Nat.min_le_left _ _)
      have h1 := hy s hs t (by omega)
      have h2 := hsp hpos
      rw [← hmod (s + t) sp] at h2
      have h3 : y (s + min 16 (t + sp)) ≤ y (s + t + sp) := hmono _ _ (by omega)
      push_cast
      linarith only [h1, h2, h3]
    · exact hy

private theorem buildPref_eq (l : List ℕ) (hl : l.length = 12) :
    ∀ n i (pref : Array ℕ), n + i = 12 → pref.size = 13 →
      (∀ j ≤ i, pref.getD j 0 = prefixSum l j) →
      (buildPref l.toArray n i pref).size = 13 ∧
      ∀ j ≤ 12, (buildPref l.toArray n i pref).getD j 0 = prefixSum l j := by
  intro n
  induction n with
  | zero =>
    intro i pref hi hsz hprev
    have hi12 : i = 12 := by omega
    subst hi12
    exact ⟨hsz, hprev⟩
  | succ n ih =>
    intro i pref hi hsz hprev
    unfold buildPref
    dsimp only
    apply ih (i + 1) _ (by omega) (by simp [Array.size_setIfInBounds, hsz])
    intro j hj
    rw [setIfInBounds_getD]
    have hlt : i + 1 < pref.size := by omega
    by_cases hji : j = i + 1
    · subst hji
      simp only [hlt, true_and, ite_true]
      rw [hprev i (le_rfl)]
      have hilt : i < l.length := by omega
      have hget : l.toArray.getD i 0 = l[i] := by simp [Array.getD, hilt]
      rw [hget, prefixSum, prefixSum, List.take_succ_eq_append_getElem hilt, List.sum_append, List.sum_singleton]
    · simp only [hji, and_false, ite_false]
      exact hprev j (by omega)

private theorem buildSpans_valid {y : ℕ → ℝ} (l : List ℕ) (hl : l.length = 12) (pref : Array ℕ)
    (hpref : ∀ j ≤ 12, pref.getD j 0 = prefixSum l j)
    (h1 : ∀ i : I, 1000000000 * (y (prefixSum l i.val % 16 + (1 + l.getD i.val 0)) - y (prefixSum l i.val % 16)) ≤ 226961000)
    (h2 : ∀ i : I, 1000000000 * (y (prefixSum l i.val % 16 + (1 + l.getD i.val 0 + l.getD ((i.val + 1) % 12) 0)) - y (prefixSum l i.val % 16)) ≤ 337280000) :
    ∀ n i (st : Array ℕ × Array ℕ), n + i = 12 →
      (∀ u < 16, st.1.getD u 0 > 0 → 1000000000 * (y (u + st.1.getD u 0) - y u) ≤ 226961000) →
      (∀ u < 16, st.2.getD u 0 > 0 → 1000000000 * (y (u + st.2.getD u 0) - y u) ≤ 337280000) →
      let res := buildSpans l.toArray pref n i st
      (∀ u < 16, res.1.getD u 0 > 0 → 1000000000 * (y (u + res.1.getD u 0) - y u) ≤ 226961000) ∧
      (∀ u < 16, res.2.getD u 0 > 0 → 1000000000 * (y (u + res.2.getD u 0) - y u) ≤ 337280000) := by
  intro n
  induction n with
  | zero =>
    intro i st _ hs1 hs2
    exact ⟨hs1, hs2⟩
  | succ n ih =>
    intro i ⟨s1, s2⟩ hi hs1 hs2
    unfold buildSpans
    dsimp only
    have hi12 : i < 12 := by omega
    have hdi : l.toArray.getD i 0 = l.getD i 0 := by simp [Array.getD, hl, hi12]
    have hdj : l.toArray.getD ((i + 1) % 12) 0 = l.getD ((i + 1) % 12) 0 := by
      have hm : (i + 1) % 12 < 12 := Nat.mod_lt _ (by decide)
      simp [Array.getD, hl, hm]
    have hpi : pref.getD i 0 = prefixSum l i := hpref i (by omega)
    apply ih (i + 1) _ (by omega)
    · intro u hu hpos
      by_cases hgt : 1 + l.toArray.getD i 0 > s1.getD (pref.getD i 0 % 16) 0
      · simp only [hgt, ite_true] at hpos ⊢
        rw [setIfInBounds_getD] at hpos ⊢
        by_cases heq : pref.getD i 0 % 16 < s1.size ∧ u = pref.getD i 0 % 16
        · simp only [heq.1, heq.2, and_self, ite_true] at hpos ⊢
          rw [hpi, hdi]
          exact h1 ⟨i, hi12⟩
        · simp only [heq, ite_false] at hpos ⊢
          exact hs1 u hu hpos
      · simp only [hgt, ite_false] at hpos ⊢
        exact hs1 u hu hpos
    · intro u hu hpos
      by_cases hgt : 1 + l.toArray.getD i 0 + l.toArray.getD ((i + 1) % 12) 0 > s2.getD (pref.getD i 0 % 16) 0
      · simp only [hgt, ite_true] at hpos ⊢
        rw [setIfInBounds_getD] at hpos ⊢
        by_cases heq : pref.getD i 0 % 16 < s2.size ∧ u = pref.getD i 0 % 16
        · simp only [heq.1, heq.2, and_self, ite_true] at hpos ⊢
          rw [hpi, hdi, hdj]
          exact h2 ⟨i, hi12⟩
        · simp only [heq, ite_false] at hpos ⊢
          exact hs2 u hu hpos
      · simp only [hgt, ite_false] at hpos ⊢
        exact hs2 u hu hpos

private theorem relaxStartAux_valid {y : ℕ → ℝ}
    (hmono : ∀ a b, a ≤ b → y a ≤ y b)
    (hmod : ∀ a d, y (a + d) - y a = y (a % 16 + d) - y (a % 16))
    (hunit : ∀ k, 1000000000 * (y (k + 1) - y k) ≤ 69966142)
    {s1 s2 : Array ℕ}
    (hs1 : ∀ u < 16, s1.getD u 0 > 0 → 1000000000 * (y (u + s1.getD u 0) - y u) ≤ 226961000)
    (hs2 : ∀ u < 16, s2.getD u 0 > 0 → 1000000000 * (y (u + s2.getD u 0) - y u) ≤ 337280000)
    {s : ℕ} (hs : s < 16) :
    ∀ n t ub, n + t = 16 → ValidUB y ub → ValidUB y (relaxStartAux s1 s2 s n t ub) := by
  intro n
  induction n with
  | zero => intro t ub _ hy; exact hy
  | succ n ih =>
    intro t ub ht hy
    unfold relaxStartAux
    dsimp only
    apply ih (t + 1) _ (by omega)
    split
    · have ht16 : t < 16 := by omega
      have hu16 : (s + t) % 16 < 16 := Nat.mod_lt _ (by decide)
      have hy1 : ValidUB y (setMin ub s (t + 1) (ub.getD (s * 17 + t) 2000000000 + 69966142)) := by
        apply setMin_valid hy hs (by omega)
        have hcur := hy s hs t (by omega)
        have hu := hunit (s + t)
        rw [show s + (t + 1) = (s + t) + 1 by omega]
        push_cast
        linarith only [hcur, hu]
      have hy2 := relaxSpan_valid hmono hmod hy1 hs ht16 (hs1 _ hu16)
      exact relaxSpan_valid hmono hmod hy2 hs ht16 (hs2 _ hu16)
    · exact hy

private theorem initRefute_valid {y : ℕ → ℝ}
    (hper : ∀ k, y (k + 16) - y k = 1)
    (hmono : ∀ a b, a ≤ b → y a ≤ y b)
    (hmod : ∀ a d, y (a + d) - y a = y (a % 16 + d) - y (a % 16))
    (hunit : ∀ k, 1000000000 * (y (k + 1) - y k) ≤ 69966142)
    {s1 s2 : Array ℕ}
    (hs1 : ∀ u < 16, s1.getD u 0 > 0 → 1000000000 * (y (u + s1.getD u 0) - y u) ≤ 226961000)
    (hs2 : ∀ u < 16, s2.getD u 0 > 0 → 1000000000 * (y (u + s2.getD u 0) - y u) ≤ 337280000) :
    ∀ n s ub, n + s = 16 → ValidUB y ub → ValidOpt y (initRefute s1 s2 n s ub) := by
  intro n
  induction n with
  | zero => intro s ub _ hy; exact ⟨ub, rfl, hy⟩
  | succ n ih =>
    intro s ub hs hy
    unfold initRefute
    dsimp only
    have hs16 : s < 16 := by omega
    have hy1 : ValidUB y (setMin ub s 0 0) :=
      setMin_valid hy hs16 (Nat.zero_le _) (by simp)
    have hy2 : ValidUB y (relaxStartAux s1 s2 s 16 0 (setMin ub s 0 0)) :=
      relaxStartAux_valid hmono hmod hunit hs1 hs2 hs16 16 0 _ rfl hy1
    split
    · rename_i hlt
      have hb := hy2 s hs16 16 le_rfl
      rw [hper s] at hb
      have hlt' : ((relaxStartAux s1 s2 s 16 0 (setMin ub s 0 0)).getD (s * 17 + 16) 2000000000 : ℝ) < 1000000000 := by
        exact_mod_cast hlt
      exact (show False by linarith only [hb, hlt']).elim
    · exact ih (s + 1) _ (by omega) hy2

private theorem composeD2_valid {y : ℕ → ℝ}
    (hmod : ∀ a d, y (a + d) - y a = y (a % 16 + d) - y (a % 16))
    {a d1 c1 mid : ℕ} (ha : a < 16) (hd1 : d1 ≤ 16) (hmid : mid = (a + d1) % 16)
    (hc1 : 1000000000 * (y (a + d1) - y a) ≤ (c1 : ℝ)) :
    ∀ n d2 ub, n + d2 = 17 - d1 → ValidUB y ub → ValidUB y (composeD2 a d1 c1 mid n d2 ub) := by
  intro n
  induction n with
  | zero => intro d2 ub _ hy; exact hy
  | succ n ih =>
    intro d2 ub hn hy
    unfold composeD2
    dsimp only
    apply ih (d2 + 1) _ (by omega)
    apply setMin_valid hy ha (by omega)
    have hmid16 : mid < 16 := by rw [hmid]; exact Nat.mod_lt _ (by decide)
    have h2 : 1000000000 * (y (a + d1 + d2) - y (a + d1)) ≤ (ub.getD (mid * 17 + d2) 2000000000 : ℝ) := by
      rw [hmod (a + d1) d2, ← hmid]
      exact hy mid hmid16 d2 (by omega)
    rw [show a + (d1 + d2) = (a + d1) + d2 by omega]
    push_cast
    linarith only [hc1, h2]

private theorem composeA_valid {y : ℕ → ℝ}
    (hper : ∀ k, y (k + 16) - y k = 1)
    (hmod : ∀ a d, y (a + d) - y a = y (a % 16 + d) - y (a % 16))
    {mid : ℕ} (hmid : mid < 16) :
    ∀ n a ub, n + a = 16 → ValidUB y ub → ValidOpt y (composeA mid n a ub) := by
  intro n
  induction n with
  | zero => intro a ub _ hy; exact ⟨ub, rfl, hy⟩
  | succ n ih =>
    intro a ub ha hy
    unfold composeA
    dsimp only
    have ha16 : a < 16 := by omega
    set d1 := (mid + 16 - a) % 16
    set ub' := if d1 > 0 then
        let c1 := ub.getD (a * 17 + d1) 2000000000
        if c1 < 1000000000 then composeD2 a d1 c1 mid (16 - d1) 1 ub else ub
        else ub
    have hy' : ValidUB y ub' := by
      dsimp only [ub']
      split
      · split
        · have hd1 : d1 < 16 := Nat.mod_lt _ (by decide)
          have hmeq : mid = (a + d1) % 16 := by omega
          exact composeD2_valid hmod ha16 (by omega) hmeq (hy a ha16 d1 (by omega))
            (16 - d1) 1 ub (by omega) hy
        · exact hy
      · exact hy
    by_cases hlt : ub'.getD (a * 17 + 16) 2000000000 < 1000000000
    · simp only [hlt, ite_true]
      have hb := hy' a ha16 16 le_rfl
      rw [hper a] at hb
      have hlt' : (ub'.getD (a * 17 + 16) 2000000000 : ℝ) < 1000000000 := by exact_mod_cast hlt
      exact (show False by linarith only [hb, hlt']).elim
    · simp only [hlt, ite_false]
      exact ih (a + 1) ub' (by omega) hy'

private theorem recloseAll_valid {y : ℕ → ℝ}
    (hper : ∀ k, y (k + 16) - y k = 1)
    (hmod : ∀ a d, y (a + d) - y a = y (a % 16 + d) - y (a % 16)) :
    ∀ n mid ub, n + mid = 16 → ValidUB y ub → ValidOpt y (recloseAll n mid ub) := by
  intro n
  induction n with
  | zero => intro mid ub _ hy; exact ⟨ub, rfl, hy⟩
  | succ n ih =>
    intro mid ub hm hy
    unfold recloseAll
    obtain ⟨ub', hc, hy'⟩ := composeA_valid hper hmod (by omega : mid < 16) 16 0 ub rfl hy
    rw [hc]
    exact ih (mid + 1) ub' (by omega) hy'

private theorem tryMount_valid {y : ℕ → ℝ}
    (hper : ∀ k, y (k + 16) - y k = 1)
    (hmono : ∀ a b, a ≤ b → y a ≤ y b)
    (hmod : ∀ a d, y (a + d) - y a = y (a % 16 + d) - y (a % 16))
    (l : List ℕ) (hl : l.length = 12) (pref : Array ℕ)
    (hpref : ∀ j ≤ 12, pref.getD j 0 = prefixSum l j)
    (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) (rw : Array ℕ) (loT hiT : ℕ)
    (hrspan : r.span ≤ 15)
    (hbook : ∀ (i : Fin 12) (back : Bool),
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l r i back).matches 0 l r = true →
      let u := (if back then prefixSum l i.val + l.getD i.val 0 + 1 + 16 - r.span else prefixSum l i.val) % 16
      1000000000 * (y (u + r.span) - y u) ≤ (hiT : ℝ) →
      1000000000 * (y (u + r.span) - y u) ≤ (loT : ℝ))
    (i : Fin 12) (back : Bool) (st : Array ℕ × Bool) (hy : ValidUB y st.1) :
    match tryMount l.toArray l pref r rw loT hiT i back st with
    | none => False
    | some st' => ValidUB y st'.1 := by
  unfold tryMount
  by_cases hmw : (!matchWordAux l.toArray rw i.val back rw.size 0) = true
  · simp only [hmw, ite_true]; exact hy
  · simp only [hmw]
    set u := (if back then pref.getD i.val 0 + l.toArray.getD i.val 0 + 1 + 16 - r.span else pref.getD i.val 0) % 16
    set cur := st.1.getD (u * 17 + r.span) 2000000000
    by_cases hcur : (decide (cur ≤ hiT) && decide (loT < cur)) = true
    · simp only [hcur, ite_true]
      have hcur_le : cur ≤ hiT := of_decide_eq_true (Bool.and_eq_true_iff.mp hcur).1
      by_cases hmat : (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l r i back).matches 0 l r = true
      · simp only [hmat, ite_true]
        have hu16 : u < 16 := Nat.mod_lt _ (by decide)
        have hu_eq : u = (if back then prefixSum l i.val + l.getD i.val 0 + 1 + 16 - r.span else prefixSum l i.val) % 16 := by
          have hp := hpref i.val (by omega)
          have hd : l.toArray.getD i.val 0 = l.getD i.val 0 := by simp [Array.getD, hl, i.isLt]
          simp [u, hp, hd]
        have hhi : 1000000000 * (y (u + r.span) - y u) ≤ (hiT : ℝ) := by
          have hb := hy u hu16 r.span (by omega)
          have hle : (cur : ℝ) ≤ (hiT : ℝ) := by exact_mod_cast hcur_le
          linarith only [hb, hle]
        have hlo : 1000000000 * (y (u + r.span) - y u) ≤ (loT : ℝ) := by
          rw [hu_eq] at hhi ⊢
          exact hbook i back hmat hhi
        by_cases hlt : loT + st.1.getD (((u + r.span) % 16) * 17 + (16 - r.span)) 2000000000 < 1000000000
        · simp only [hlt, ite_true]
          have hb2 : 1000000000 * (y (u + 16) - y (u + r.span)) ≤
              (st.1.getD (((u + r.span) % 16) * 17 + (16 - r.span)) 2000000000 : ℝ) := by
            rw [show u + 16 = (u + r.span) + (16 - r.span) by omega, hmod (u + r.span) (16 - r.span)]
            exact hy ((u + r.span) % 16) (Nat.mod_lt _ (by decide)) (16 - r.span) (by omega)
          have hlt' : (loT : ℝ) + (st.1.getD (((u + r.span) % 16) * 17 + (16 - r.span)) 2000000000 : ℝ) < 1000000000 := by
            exact_mod_cast hlt
          have hp := hper u
          linarith only [hlo, hb2, hlt', hp]
        · simp only [hlt, ite_false]
          exact relaxMono_valid hmono hy hu16 (by omega) hlo
      · simp only [hmat]; exact hy
    · simp only [hcur]; exact hy

private theorem applyMounts_valid {y : ℕ → ℝ}
    (hper : ∀ k, y (k + 16) - y k = 1)
    (hmono : ∀ a b, a ≤ b → y a ≤ y b)
    (hmod : ∀ a d, y (a + d) - y a = y (a % 16 + d) - y (a % 16))
    (l : List ℕ) (hl : l.length = 12) (pref : Array ℕ)
    (hpref : ∀ j ≤ 12, pref.getD j 0 = prefixSum l j)
    (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) (rw : Array ℕ) (loT hiT : ℕ)
    (hrspan : r.span ≤ 15)
    (hbook : ∀ (i : Fin 12) (back : Bool),
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l r i back).matches 0 l r = true →
      let u := (if back then prefixSum l i.val + l.getD i.val 0 + 1 + 16 - r.span else prefixSum l i.val) % 16
      1000000000 * (y (u + r.span) - y u) ≤ (hiT : ℝ) →
      1000000000 * (y (u + r.span) - y u) ≤ (loT : ℝ)) :
    ∀ n i st, ValidUB y st.1 →
      match applyMounts l.toArray l pref r rw loT hiT n i st with
      | none => False
      | some st' => ValidUB y st'.1 := by
  intro n
  induction n with
  | zero => intro i st hy; exact hy
  | succ n ih =>
    intro i st hy
    unfold applyMounts
    dsimp only
    have h1 := tryMount_valid hper hmono hmod l hl pref hpref r rw loT hiT hrspan hbook (Fin.ofNat 12 i) false st hy
    cases hm1 : tryMount l.toArray l pref r rw loT hiT (Fin.ofNat 12 i) false st with
    | none => simp only [hm1] at h1
    | some st1 =>
      simp only [hm1] at h1 ⊢
      have h2 := tryMount_valid hper hmono hmod l hl pref hpref r rw loT hiT hrspan hbook (Fin.ofNat 12 i) true st1 h1
      cases hm2 : tryMount l.toArray l pref r rw loT hiT (Fin.ofNat 12 i) true st1 with
      | none => simp only [hm2] at h2
      | some st2 =>
        simp only [hm2] at h2 ⊢
        exact ih (i + 1) st2 h2

private theorem applyBook_valid {y : ℕ → ℝ}
    (hper : ∀ k, y (k + 16) - y k = 1)
    (hmono : ∀ a b, a ≤ b → y a ≤ y b)
    (hmod : ∀ a d, y (a + d) - y a = y (a % 16 + d) - y (a % 16))
    (l : List ℕ) (hl : l.length = 12) (pref : Array ℕ)
    (hpref : ∀ j ≤ 12, pref.getD j 0 = prefixSum l j)
    (hbookAll : ∀ r ∈ DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.book,
      ∀ (i : Fin 12) (back : Bool),
        (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l r i back).matches 0 l r = true →
        let u := (if back then prefixSum l i.val + l.getD i.val 0 + 1 + 16 - r.span else prefixSum l i.val) % 16
        1000000000 * (y (u + r.span) - y u) ≤ (((⌊r.hi * 1000000000⌋).toNat : ℕ) : ℝ) →
        1000000000 * (y (u + r.span) - y u) ≤ (((⌈r.lo * 1000000000⌉).toNat : ℕ) : ℝ)) :
    ∀ rs ub,
      (∀ e ∈ rs, e.1 ∈ DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.book ∧
        e.2.2.1 = (⌈e.1.lo * 1000000000⌉).toNat ∧ e.2.2.2 = (⌊e.1.hi * 1000000000⌋).toNat) →
      ValidUB y ub → ValidOpt y (applyBook l.toArray l pref rs ub) := by
  intro rs
  induction rs with
  | nil => intro ub _ hy; exact ⟨ub, rfl, hy⟩
  | cons e rs ih =>
    rcases e with ⟨r, rw, loT, hiT⟩
    intro ub hmem hy
    obtain ⟨hr, hloEq, hhiEq⟩ := hmem (r, rw, loT, hiT) List.mem_cons_self
    dsimp only at hloEq hhiEq
    subst hloEq hhiEq
    have hrspan := (book_bounds_ok r hr).2.2.2
    unfold applyBook
    have hm := applyMounts_valid hper hmono hmod l hl pref hpref r rw _ _ hrspan (hbookAll r hr) 12 0 (ub, false) hy
    cases ha : applyMounts l.toArray l pref r rw _ _ 12 0 (ub, false) with
    | none => simp only [ha] at hm
    | some st1 =>
      simp only [ha] at hm ⊢
      rcases st1 with ⟨ub1, changed⟩
      dsimp only at hm ⊢
      have htail : ∀ e ∈ rs, e.1 ∈ DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.book ∧
          e.2.2.1 = (⌈e.1.lo * 1000000000⌉).toNat ∧ e.2.2.2 = (⌊e.1.hi * 1000000000⌋).toNat :=
        fun e he => hmem e (List.mem_cons_of_mem _ he)
      cases changed
      · exact ih ub1 htail hm
      · obtain ⟨ub2, hr2, hy2⟩ := recloseAll_valid hper hmod 16 0 ub1 rfl hm
        rw [hr2]
        exact ih ub2 htail hy2

private theorem refuteFrom_sound {y : ℕ → ℝ}
    (hper : ∀ k, y (k + 16) - y k = 1)
    (hmono : ∀ a b, a ≤ b → y a ≤ y b)
    (hmod : ∀ a d, y (a + d) - y a = y (a % 16 + d) - y (a % 16))
    (hunit : ∀ k, 1000000000 * (y (k + 1) - y k) ≤ 69966142)
    (l : List ℕ) (hl : l.length = 12)
    (pref s1 s2 initArr : Array ℕ)
    (hpref : ∀ j ≤ 12, pref.getD j 0 = prefixSum l j)
    (hs1 : ∀ u < 16, s1.getD u 0 > 0 → 1000000000 * (y (u + s1.getD u 0) - y u) ≤ 226961000)
    (hs2 : ∀ u < 16, s2.getD u 0 > 0 → 1000000000 * (y (u + s2.getD u 0) - y u) ≤ 337280000)
    (hinit0 : ValidUB y initArr)
    (hbookAll : ∀ r ∈ DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.book,
      ∀ (i : Fin 12) (back : Bool),
        (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l r i back).matches 0 l r = true →
        let u := (if back then prefixSum l i.val + l.getD i.val 0 + 1 + 16 - r.span else prefixSum l i.val) % 16
        1000000000 * (y (u + r.span) - y u) ≤ (((⌊r.hi * 1000000000⌋).toNat : ℕ) : ℝ) →
        1000000000 * (y (u + r.span) - y u) ≤ (((⌈r.lo * 1000000000⌉).toNat : ℕ) : ℝ))
    (href : refuteFrom l.toArray l pref s1 s2 initArr = true) : False := by
  obtain ⟨ub, hres, hub⟩ := initRefute_valid hper hmono hmod hunit hs1 hs2 16 0 initArr rfl hinit0
  unfold refuteFrom at href
  rw [hres] at href
  dsimp only at href
  obtain ⟨ub2, hres2, _⟩ := applyBook_valid hper hmono hmod l hl pref hpref hbookAll bookPrepared ub (by
    intro e he
    simp only [bookPrepared, List.mem_map] at he
    obtain ⟨row, hrow, rfl⟩ := he
    exact ⟨hrow, rfl, rfl⟩) hub
  rw [hres2] at href
  dsimp only at href
  exact Bool.noConfusion href

private theorem refuteFull_sound {y : ℕ → ℝ}
    (hper : ∀ k, y (k + 16) - y k = 1)
    (hmono : ∀ a b, a ≤ b → y a ≤ y b)
    (hmod : ∀ a d, y (a + d) - y a = y (a % 16 + d) - y (a % 16))
    (hunit : ∀ k, 1000000000 * (y (k + 1) - y k) ≤ 69966142)
    (l : List ℕ) (hl : l.length = 12)
    (h1 : ∀ i : I, 1000000000 * (y (prefixSum l i.val % 16 + (1 + l.getD i.val 0)) - y (prefixSum l i.val % 16)) ≤ 226961000)
    (h2 : ∀ i : I, 1000000000 * (y (prefixSum l i.val % 16 + (1 + l.getD i.val 0 + l.getD ((i.val + 1) % 12) 0)) - y (prefixSum l i.val % 16)) ≤ 337280000)
    (hbookAll : ∀ r ∈ DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.book,
      ∀ (i : Fin 12) (back : Bool),
        (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l r i back).matches 0 l r = true →
        let u := (if back then prefixSum l i.val + l.getD i.val 0 + 1 + 16 - r.span else prefixSum l i.val) % 16
        1000000000 * (y (u + r.span) - y u) ≤ (((⌊r.hi * 1000000000⌋).toNat : ℕ) : ℝ) →
        1000000000 * (y (u + r.span) - y u) ≤ (((⌈r.lo * 1000000000⌉).toNat : ℕ) : ℝ))
    (href : refuteFull l.toArray = true) : False := by
  unfold refuteFull at href
  dsimp only at href
  let pref := buildPref l.toArray 12 0 (Array.replicate 13 0)
  let sp := buildSpans l.toArray pref 12 0 (Array.replicate 16 0, Array.replicate 16 0)
  let initArr := Array.replicate (16 * 17) 2000000000
  have hpref : ∀ j ≤ 12, pref.getD j 0 = prefixSum l j :=
    (buildPref_eq l hl 12 0 (Array.replicate 13 0) rfl (by simp) (by
      intro j hj
      rcases Nat.le_zero.mp hj with rfl
      simp [prefixSum, Array.getD])).2
  have hspans :
      (∀ u < 16, sp.1.getD u 0 > 0 → 1000000000 * (y (u + sp.1.getD u 0) - y u) ≤ 226961000) ∧
      (∀ u < 16, sp.2.getD u 0 > 0 → 1000000000 * (y (u + sp.2.getD u 0) - y u) ≤ 337280000) :=
    buildSpans_valid l hl pref hpref h1 h2 12 0 (Array.replicate 16 0, Array.replicate 16 0) rfl
      (by intro u _ h; rw [Array.getD] at h; split at h <;> simp at h)
      (by intro u _ h; rw [Array.getD] at h; split at h <;> simp at h)
  have hinit0 : ValidUB y initArr := by
    intro s hs t ht
    have hsz : initArr.size = 16 * 17 := Array.size_replicate
    have hlt : s * 17 + t < initArr.size := by omega
    have hval : initArr.getD (s * 17 + t) 2000000000 = 2000000000 := by
      rw [Array.getD, dite_eq_left hlt]
      exact Array.getElem_replicate (h := hlt)
    rw [hval]
    have hle : y (s + t) ≤ y (s + 16) := hmono _ _ (by omega)
    have hp := hper s
    norm_num
    linarith only [hle, hp]
  exact refuteFrom_sound hper hmono hmod hunit l hl pref sp.1 sp.2 initArr hpref hspans.1 hspans.2 hinit0 hbookAll href

private theorem foldl_ofDigits_reverse (acc : ℕ) (xs : List ℕ) :
    xs.foldl (fun a d => a * 4 + d) acc = acc * 4 ^ xs.length + Nat.ofDigits 4 xs.reverse := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, List.reverse_cons, ofDigits_append_singleton,
      List.length_reverse, ih, pow_succ']
    ring

private def adjChain (prev : ℕ) : List ℕ → ℕ → Prop
  | [], firstD => prev + firstD ≤ 5
  | d :: xs, firstD => prev + d ≤ 5 ∧ adjChain d xs firstD

private theorem dfsComplete_sound (firstD : ℕ) :
    ∀ left xs rem prev code (acc : Array ℕ),
      dfsComplete firstD left rem prev code acc = true →
      xs.length = left →
      xs.sum = rem →
      (∀ d ∈ xs, firstD ≤ d) →
      (∀ d ∈ xs, d ≤ 3) →
      adjChain prev xs firstD →
      isMinRotCode12 (xs.foldl (fun a d => a * 4 + d) code) = true →
      hasKey (xs.foldl (fun a d => a * 4 + d) code) = false →
      refuteFull (xs.foldl Array.push acc) = true := by
  intro left
  induction left with
  | zero =>
    intro xs rem prev code acc hdfs hlen hsum _ _ hadj hmin hnk
    cases xs with
    | nil =>
      simp only [List.sum_nil] at hsum
      subst hsum
      simp only [adjChain] at hadj
      simp only [List.foldl_nil] at hmin hnk ⊢
      simp only [dfsComplete, bne_self_eq_false, Bool.false_or, decide_eq_false (Nat.not_lt.mpr hadj),
        Bool.false_eq_true, ite_false, hmin, Bool.not_true, hnk] at hdfs
      exact hdfs
    | cons _ _ => simp at hlen
  | succ left ih =>
    intro xs rem prev code acc hdfs hlen hsum hlo hhi hadj hmin hnk
    cases xs with
    | nil => simp at hlen
    | cons d rest =>
      have hlen' : rest.length = left := by simpa using hlen
      have hd_lo : firstD ≤ d := hlo d List.mem_cons_self
      have hd_hi : d ≤ 3 := hhi d List.mem_cons_self
      have hrest_lo : ∀ x ∈ rest, firstD ≤ x := fun x hx => hlo x (List.mem_cons_of_mem _ hx)
      have hrest_hi : ∀ x ∈ rest, x ≤ 3 := fun x hx => hhi x (List.mem_cons_of_mem _ hx)
      have hsum_hi : rem ≤ 3 * (left + 1) := by
        have hle : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 3) → l.sum ≤ 3 * l.length := by
          intro l hl
          induction l with
          | nil => simp
          | cons a t iht =>
            have ha := hl a List.mem_cons_self
            have ht := iht (fun y hy => hl y (List.mem_cons_of_mem _ hy))
            simp only [List.sum_cons, List.length_cons]; omega
        rw [← hsum, ← hlen]; exact hle (d :: rest) hhi
      have hsum_lo : firstD * (left + 1) ≤ rem := by
        have hge : ∀ l : List ℕ, (∀ x ∈ l, firstD ≤ x) → firstD * l.length ≤ l.sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons a t iht =>
            have ha := hl a List.mem_cons_self
            have ht := iht (fun y hy => hl y (List.mem_cons_of_mem _ hy))
            simp only [List.sum_cons, List.length_cons]; nlinarith
        rw [← hsum, ← hlen]; exact hge (d :: rest) hlo
      unfold dfsComplete at hdfs
      have hnotpruned : (decide (rem > 3 * (left + 1)) || decide (firstD * (left + 1) > rem)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hnotpruned, Bool.false_eq_true, ite_false] at hdfs
      simp only [Bool.and_eq_true] at hdfs
      have hd_le_rem : d ≤ rem := by simp only [List.sum_cons] at hsum; omega
      have hnotbad : (decide (d < firstD) || decide (d > rem) || decide (prev + d > 5)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨⟨by omega, by omega⟩, by have := hadj.1; omega⟩
      have hsub : dfsComplete firstD left (rem - d) d (code * 4 + d) (acc.push d) = true := by
        rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
        · have hb := hdfs.1.1.1; simp only [hnotbad, Bool.false_eq_true, ite_false] at hb; exact hb
        · have hb := hdfs.1.1.2; simp only [hnotbad, Bool.false_eq_true, ite_false] at hb; exact hb
        · have hb := hdfs.1.2; simp only [hnotbad, Bool.false_eq_true, ite_false] at hb; exact hb
        · have hb := hdfs.2; simp only [hnotbad, Bool.false_eq_true, ite_false] at hb; exact hb
      exact ih rest (rem - d) d (code * 4 + d) (acc.push d) hsub hlen'
        (by simp only [List.sum_cons] at hsum; omega) hrest_lo hrest_hi hadj.2 hmin hnk

private theorem rot1Code_iterate_ofDigits (l : List ℕ) (hl : l.length = 12) (hlt : ∀ d ∈ l, d < 4) :
    ∀ r : ℕ, rot1Code^[r] (Nat.ofDigits 4 l.reverse) = Nat.ofDigits 4 (l.rotate r).reverse := by
  have hlt12 (w : List ℕ) (hw : w.length = 12) (hd : ∀ d ∈ w, d < 4) : Nat.ofDigits 4 w.reverse < 4 ^ 12 := by
    have hb : ∀ (xs : List ℕ), (∀ d ∈ xs, d < 4) → Nat.ofDigits 4 xs < 4 ^ xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a t ih =>
        have ha := hxs a List.mem_cons_self
        have ht := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        simp only [Nat.ofDigits_cons, List.length_cons, pow_succ']; omega
    have h1 := hb w.reverse (fun d hm => hd d (List.mem_reverse.mp hm))
    simpa [hw] using h1
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    set w := l.rotate r
    have hw_len : w.length = 12 := by simp [w, hl]
    have hw_lt : ∀ d ∈ w, d < 4 := fun d hd => hlt d ((List.mem_rotate).mp hd)
    have hcode_lt : Nat.ofDigits 4 w.reverse < 4 ^ 12 := hlt12 w hw_len hw_lt
    have hdig : digits 12 (Nat.ofDigits 4 w.reverse) = w := digits_ofDigits_reverse 12 w hw_len hw_lt
    have h1 : digits 12 (rot1Code (Nat.ofDigits 4 w.reverse)) = w.rotate 1 := by
      rw [digits_rot1Code _ hcode_lt, hdig]
      apply List.ext_getElem (by simp [ordered, hw_len])
      intro j hj _
      have hj12 : j < 12 := by simpa [ordered] using hj
      simp only [ordered, List.getElem_ofFn]
      rw [digit, List.getD_eq_getElem _ _ (by omega)]
      conv_rhs => rw [List.getElem_rotate]
      congr 1
      change ((1 : I) + ⟨j, hj12⟩).val = (j + 1) % w.length
      simp only [Fin.val_add, hw_len]
      change (1 + j) % 12 = (j + 1) % 12
      omega
    have hrot_succ : l.rotate (r + 1) = w.rotate 1 := (List.rotate_rotate l r 1).symm
    rw [hrot_succ, ← h1, ofDigits_reverse_digits 12 _ (rot1Code_lt hcode_lt)]

private theorem isMinRotCode12_of_min (l : List ℕ) (hl : l.length = 12) (hlt : ∀ d ∈ l, d < 4)
    (hmin : ∀ j : I, Nat.ofDigits 4 l.reverse ≤ Nat.ofDigits 4 (l.rotate j.val).reverse) :
    isMinRotCode12 (Nat.ofDigits 4 l.reverse) = true := by
  unfold isMinRotCode12
  suffices hgo : ∀ n r, 1 ≤ r → n + r = 12 → isMinRotCode12.go (Nat.ofDigits 4 l.reverse) n (rot1Code^[r - 1] (Nat.ofDigits 4 l.reverse)) = true from
    hgo 11 1 le_rfl rfl
  intro n
  induction n with
  | zero => intro r _ _; rfl
  | succ n ih =>
    intro r hr1 hr
    unfold isMinRotCode12.go
    dsimp only
    have hstep : rot1Code (rot1Code^[r - 1] (Nat.ofDigits 4 l.reverse)) = rot1Code^[r] (Nat.ofDigits 4 l.reverse) := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this, Function.iterate_succ_apply']
    rw [hstep, rot1Code_iterate_ofDigits l hl hlt r]
    have hle := hmin ⟨r % 12, Nat.mod_lt _ (by decide)⟩
    have hrot : l.rotate r = l.rotate (r % 12) := by rw [← List.rotate_mod, hl]
    rw [hrot, ite_eq_right (Nat.not_lt.mpr hle)]
    have hback : rot1Code^[r] (Nat.ofDigits 4 l.reverse) = Nat.ofDigits 4 (l.rotate (r % 12)).reverse := by
      rw [rot1Code_iterate_ofDigits l hl hlt r, hrot]
    rw [← hback]
    exact ih (r + 1) (by omega) (by omega)

private noncomputable def castCollar {k1 k2 : ℕ} [NeZero k1] [NeZero k2] (h : k1 = k2)
    {b : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin} {w : List ℕ}
    (F : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Collar (k:=k1) b w) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Collar (k:=k2) b w := by
  subst h; exact F

private theorem castCollar_x {k1 k2 : ℕ} [NeZero k1] [NeZero k2] (h : k1 = k2)
    {b : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin} {w : List ℕ}
    (F : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Collar (k:=k1) b w) :
    (castCollar h F).x = F.x := by
  subst h; rfl

private theorem angle_eq_y_diff {b : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin}
    {l' : List ℕ} (lenR : l'.length = 12)
    (F : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Collar (k:=12) b l')
    (y : ℕ → ℝ) (hy_def : ∀ k, y k = DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt F.x ((k : ℤ) - 1))
    (hturn16 : ∀ z : ℤ, DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt F.x (z + 16) =
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt F.x z + 1)
    (hy_mod : ∀ a d, y (a + d) - y a = y (a % 16 + d) - y (a % 16))
    (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) (hrspan : r.span ≤ 15)
    (i : Fin 12) (back : Bool) :
    (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l' r i back).angle F r.span -
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l' r i back).angle F 0 =
      y (((if back then prefixSum l' i.val + l'.getD i.val 0 + 1 + 16 - r.span else prefixSum l' i.val) % 16) + r.span) -
      y ((if back then prefixSum l' i.val + l'.getD i.val 0 + 1 + 16 - r.span else prefixSum l' i.val) % 16) := by
  cases back
  · simp only [Bool.false_eq_true, ite_false]
    rw [← hy_mod (prefixSum l' i.val) r.span, hy_def, hy_def]
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.angle,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.index,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate,
      Bool.false_eq_true, ite_false, Fin.val_zero, zero_add, Nat.cast_zero, add_zero, prefixSum]
    congr 2
    omega
  · simp only [ite_true]
    have htake : (l'.take (i.val + 1)).sum = prefixSum l' i.val + l'.getD i.val 0 := by
      have hi12 : i.val < l'.length := by omega
      rw [List.take_succ_eq_append_getElem hi12, List.sum_append, List.sum_singleton,
        prefixSum, List.getD_eq_getElem _ _ hi12]
    rw [← hy_mod (prefixSum l' i.val + l'.getD i.val 0 + 1 + 16 - r.span) r.span, hy_def, hy_def]
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.angle,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.index,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate,
      ite_true, Fin.val_zero, zero_add, Nat.cast_zero, sub_zero, htake]
    rw [show ((prefixSum l' i.val + l'.getD i.val 0 + 1 + 16 - r.span + r.span : ℕ) : ℤ) - 1 =
          ((prefixSum l' i.val + l'.getD i.val 0 : ℕ) : ℤ) + 16 by omega,
        show ((prefixSum l' i.val + l'.getD i.val 0 + 1 + 16 - r.span : ℕ) : ℤ) - 1 =
          (((prefixSum l' i.val + l'.getD i.val 0 : ℕ) : ℤ) - (r.span : ℤ)) + 16 by omega,
        hturn16, hturn16]
    ring

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=12)

theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=16) (s:I) (n:ℕ) :
    ∃a:W,DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n=word a := by
  let : NeZero P.size:=⟨by omega⟩
  let l:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full
  let v:=fun i:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (i.cast hk.symm)
  have eq:l=List.ofFn v:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.original_digits M P T hk
  have digitsEq:digit l=v:=eq ▸ digit_ofFn v
  have len:l.length=12:=by simp only [eq,List.length_ofFn]
  have seen:known l:=by
    obtain ⟨r₀, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset I) (fun j : I => Nat.ofDigits 4 (l.rotate j.val).reverse) Finset.univ_nonempty
    let R := Individual.CyclicPlacement.patch P (r₀.cast hk.symm)
    have hRsize : R.size = 12 := hk
    have hShapeR : DiskCovering.N30.Lower.Classification.OriginalShape.Shape M R := {
      lower := T.marked.shape.lower
      small_owners := T.marked.shape.small_owners
      deep_pos := T.marked.shape.deep_pos
      partition := T.marked.shape.partition
      total := T.marked.shape.total
      faces := T.marked.shape.faces
      edges := T.marked.shape.edges
      turn := by
        have hsum : (∑ i : Fin P.size, DiskCovering.Geometry.Basic.SignedAngle.turn
            (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier R i)
            (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier R (finRotate P.size i))) =
            ∑ j : Fin P.size, DiskCovering.Geometry.Basic.SignedAngle.turn
            (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P j)
            (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P (finRotate P.size j)) := by
          refine Fintype.sum_bijective (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.rotateAt (r₀.cast hk.symm))
            (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.rotateAt_bijective (r₀.cast hk.symm)) _ _ fun i => ?_
          change DiskCovering.Geometry.Basic.SignedAngle.turn
              (P.outsideFace (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.rotateAt (r₀.cast hk.symm) i)).witness
              (P.outsideFace (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.rotateAt (r₀.cast hk.symm) (finRotate P.size i))).witness = _
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.rotateAt_next]
          rfl
        exact hsum.trans T.marked.shape.turn
    }
    have hMarkedR : DiskCovering.N30.Lower.Classification.OriginalMarks.Marked M R :=
      ⟨hShapeR, T.marked.annex, T.marked.owner16, T.marked.owner17, T.marked.ear16, T.marked.ear17,
       T.marked.independent18, T.marked.ear18,
       DiskCovering.N30.Lower.Classification.OriginalMarks.bijective M R hShapeR,
       DiskCovering.N30.Lower.Classification.OriginalMarks.all_faces M R hShapeR,
       DiskCovering.N30.Lower.Classification.OriginalMarks.outside_mark M R hShapeR⟩
    have TR : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M R :=
      ⟨hMarkedR, T.full, DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs.runs M R T.full T.ears_le_one,
       T.ears_le_one, T.partition, T.sizes, T.mothers, T.face_count⟩
    let l' := DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M R TR.full
    have hl' : l' = l.rotate r₀.val :=
      Individual.CyclicPlacement.source_rotates M P T.full hm.le hb (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) (r₀.cast hk.symm)
    have hmin' : ∀ j : I, Nat.ofDigits 4 l'.reverse ≤ Nat.ofDigits 4 (l'.rotate j.val).reverse := by
      intro j
      rw [hl', List.rotate_rotate]
      have hrot : l.rotate (r₀.val + j.val) = l.rotate ((r₀.val + j.val) % 12) := by
        rw [← List.rotate_mod, len]
      rw [hrot]
      exact hmin ⟨(r₀.val + j.val) % 12, Nat.mod_lt _ (by decide)⟩ (Finset.mem_univ _)
    have HR := DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M R TR.full hb hm.le TR.ears_le_one
    have eqR : l' = List.ofFn (fun i:I => DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M R TR.full (i.cast hRsize.symm)) :=
      DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.original_digits M R TR hRsize
    have lenR : l'.length = 12 := by simp only [eqR, List.length_ofFn]
    have totalR : l'.sum = 16 := by
      rw [eqR, List.sum_ofFn]
      exact ((finCongr hRsize.symm).sum_comp (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M R TR.full)).trans HR.word
    have lowR : ∀ d ∈ l', d ≤ 3 := by
      rw [eqR]; intro d mem; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem; exact HR.cap _
    have lowR4 : ∀ d ∈ l', d < 4 := fun d hd => Nat.lt_succ_of_le (lowR d hd)
    have adjR : adj l' := by
      intro i
      have digitsEqR : digit l' = fun i:I => DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M R TR.full (i.cast hRsize.symm) :=
        eqR ▸ digit_ofFn _
      simp only [digitsEqR]
      have next : (i+1).cast hRsize.symm = finRotate R.size (i.cast hRsize.symm) := by
        apply Fin.ext; simp [Fin.val_add, hRsize]
      simpa only [next] using (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.physical M R TR hb hm.le (i.cast hRsize.symm)).neighbors
    have seen' : known l' := by
      by_contra miss
      have hnk : hasKey (Nat.ofDigits 4 l'.reverse) = false := by
        cases hh : hasKey (Nat.ofDigits 4 l'.reverse)
        · rfl
        · exact (miss (known_of_hasKey l' lenR lowR4 hh)).elim
      have hminCode : isMinRotCode12 (Nat.ofDigits 4 l'.reverse) = true :=
        isMinRotCode12_of_min l' lenR lowR4 hmin'
      cases hl'cons : l' with
      | nil => simp [hl'cons] at lenR
      | cons d0 rest =>
        have hd0_le : ∀ d ∈ l', d0 ≤ d := by
          intro d hd
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
          have hj12 : j < 12 := by omega
          have hle := hmin' ⟨j, hj12⟩
          have hhd_rot : (l'.rotate j)[0]'(by simp [lenR]) = l'[j] := by
            simp [List.getElem_rotate, lenR, Nat.mod_eq_of_lt hj12]
          have hbound (w : List ℕ) (hw : w.length = 12) (hlt : ∀ x ∈ w, x < 4) :
              w[0]'(by omega) * 4 ^ 11 ≤ Nat.ofDigits 4 w.reverse ∧
              Nat.ofDigits 4 w.reverse < (w[0]'(by omega) + 1) * 4 ^ 11 := by
            cases w with
            | nil => simp at hw
            | cons a t =>
              have ht_len : t.length = 11 := by simpa using hw
              rw [List.reverse_cons, ofDigits_append_singleton, List.length_reverse, ht_len]
              have hlt_t : Nat.ofDigits 4 t.reverse < 4 ^ 11 := by
                have hb : ∀ xs : List ℕ, (∀ x ∈ xs, x < 4) → Nat.ofDigits 4 xs < 4 ^ xs.length := by
                  intro xs hxs
                  induction xs with
                  | nil => simp
                  | cons x ys ih =>
                    have hx := hxs x List.mem_cons_self
                    have hys := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
                    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ']; omega
                have := hb t.reverse (fun x hx => hlt x (List.mem_cons_of_mem _ (List.mem_reverse.mp hx)))
                simpa [ht_len] using this
              simp only [List.getElem_cons_zero]
              omega
          have hb1 := hbound l' lenR lowR4
          have hb2 := hbound (l'.rotate j) (by simp [lenR]) (fun x hx => lowR4 x (List.mem_rotate.mp hx))
          rw [hhd_rot] at hb2
          have hhd0 : l'[0]'(by omega) = d0 := by simp [hl'cons]
          rw [hhd0] at hb1
          by_contra hgt
          have h1 : (l'[j] + 1) * 4 ^ 11 ≤ d0 * 4 ^ 11 := Nat.mul_le_mul_right _ (by omega)
          have h2 : d0 * 4 ^ 11 ≤ Nat.ofDigits 4 (l'.rotate j).reverse := hb1.1.trans hle
          omega
        have hd0_le_rest : ∀ d ∈ rest, d0 ≤ d := fun d hd => hd0_le d (by rw [hl'cons]; exact List.mem_cons_of_mem _ hd)
        have hd0_sum : 12 * d0 ≤ 16 := by
          have hge : ∀ xs : List ℕ, (∀ d ∈ xs, d0 ≤ d) → d0 * xs.length ≤ xs.sum := by
            intro xs hxs
            induction xs with
            | nil => simp
            | cons x ys ih =>
              have hx := hxs x List.mem_cons_self
              have hys := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
              simp only [List.sum_cons, List.length_cons]; nlinarith
          have := hge l' hd0_le
          rw [lenR, totalR] at this
          omega
        have hadjChain : adjChain d0 rest d0 := by
          have hchain : ∀ k (hk : k ≤ 11) (prev : ℕ) (xs : List ℕ),
              l'.drop (11 - k) = prev :: xs → adjChain prev xs d0 := by
            intro k
            induction k with
            | zero =>
              intro _ prev xs hdrop
              have hlen_drop : (l'.drop 11).length = 1 := by simp [lenR]
              rw [hdrop] at hlen_drop
              cases xs with
              | nil =>
                have h11 : prev = digit l' ⟨11, by decide⟩ := by
                  have := congrArg (fun u => u[0]?) hdrop
                  rw [List.getElem?_drop, add_zero, List.getElem?_eq_getElem (by omega)] at this
                  have heq := Option.some.inj this
                  rw [digit, List.getD_eq_getElem _ _ (by omega)]
                  exact heq.symm
                have h0 : d0 = digit l' ⟨0, by decide⟩ := by rw [digit, hl'cons]; rfl
                have ha11 := adjR ⟨11, by decide⟩
                have hsucc : (⟨11, by decide⟩ + 1 : I) = ⟨0, by decide⟩ := by decide
                rw [hsucc] at ha11
                rw [h11, h0]; exact ha11
              | cons _ _ => simp at hlen_drop
            | succ k ih =>
              intro hk prev xs hdrop
              have hpos : 11 - (k + 1) + 1 = 11 - k := by omega
              have hlen_drop : (l'.drop (11 - (k + 1))).length = k + 2 := by simp [lenR]; omega
              rw [hdrop] at hlen_drop
              cases xs with
              | nil => simp at hlen_drop
              | cons next ys =>
                have hdrop_next : l'.drop (11 - k) = next :: ys := by
                  rw [← hpos, ← List.drop_drop, hdrop]; rfl
                refine ⟨?_, ih (by omega) next ys hdrop_next⟩
                have hp : prev = digit l' ⟨11 - (k + 1), by omega⟩ := by
                  have := congrArg (fun u => u[0]?) hdrop
                  rw [List.getElem?_drop, add_zero, List.getElem?_eq_getElem (by omega)] at this
                  have heq := Option.some.inj this
                  rw [digit, List.getD_eq_getElem _ _ (by omega)]; exact heq.symm
                have hn : next = digit l' (⟨11 - (k + 1), by omega⟩ + 1) := by
                  have := congrArg (fun u => u[0]?) hdrop_next
                  rw [List.getElem?_drop, add_zero, List.getElem?_eq_getElem (by omega)] at this
                  have heq := Option.some.inj this
                  have hsucc : (⟨11 - (k + 1), by omega⟩ + 1 : I).val = 11 - k := by
                    simp [Fin.val_add]; omega
                  rw [digit, List.getD_eq_getElem _ _ (by omega)]
                  simp only [hsucc]
                  exact heq.symm
                rw [hp, hn]; exact adjR ⟨11 - (k + 1), by omega⟩
          exact hchain 11 le_rfl d0 rest (by simpa using hl'cons)
        have hcode_eq : rest.foldl (fun a d => a * 4 + d) d0 = Nat.ofDigits 4 l'.reverse := by
          rw [hl'cons, List.reverse_cons, ofDigits_append_singleton, List.length_reverse, foldl_ofDigits_reverse, Nat.add_comm]
        have hacc_eq : rest.foldl Array.push #[d0] = l'.toArray := by
          have hfold : ∀ (xs : List ℕ) (a : Array ℕ), (xs.foldl Array.push a).toList = a.toList ++ xs := by
            intro xs
            induction xs with
            | nil => intro a; simp
            | cons x ys ih => intro a; rw [List.foldl_cons, ih, Array.toList_push, List.append_assoc]; rfl
          apply Array.ext'
          rw [hfold, hl'cons]; simp
        have href : refuteFull l'.toArray = true := by
          have hc := complete_fast
          unfold completeFast at hc
          simp only [Bool.and_eq_true] at hc
          have hlen_rest : rest.length = 11 := by rw [hl'cons] at lenR; simpa using lenR
          have hsum_rest : rest.sum = 16 - d0 := by rw [hl'cons] at totalR; simp only [List.sum_cons] at totalR; omega
          have hhi_rest : ∀ d ∈ rest, d ≤ 3 := fun d hd => lowR d (by rw [hl'cons]; exact List.mem_cons_of_mem _ hd)
          rcases (by omega : d0 = 0 ∨ d0 = 1) with rfl | rfl
          · have h := dfsComplete_sound 0 11 rest 16 0 0 #[0] hc.1 hlen_rest hsum_rest hd0_le_rest hhi_rest hadjChain
              (hcode_eq.symm ▸ hminCode) (hcode_eq.symm ▸ hnk)
            rwa [hacc_eq] at h
          · have h := dfsComplete_sound 1 11 rest 15 1 1 #[1] hc.2 hlen_rest hsum_rest hd0_le_rest hhi_rest hadjChain
              (hcode_eq.symm ▸ hminCode) (hcode_eq.symm ▸ hnk)
            rwa [hacc_eq] at h
        let : NeZero R.size := ⟨by omega⟩
        obtain ⟨F, profile⟩ := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.physical M R TR hb hm.le
          (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb)
        let F0 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.rotateCollar F
        let b : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin :=
          (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M R).cast hb
        let y : ℕ → ℝ := fun k => DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt F0.x ((k : ℤ) - 1)
        have hturn16 (z : ℤ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt F0.x (z + 16) =
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt F0.x z + 1 := by
          unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt
          have hres : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (z + 16) =
              DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue z := by
            apply Fin.ext; change ((z + 16) % 16).toNat = (z % 16).toNat; omega
          have hdiv : (z + 16) / 16 = z / 16 + 1 := by omega
          rw [hres, hdiv, Int.cast_add, Int.cast_one]; ring
        have hy_per (k : ℕ) : y (k + 16) - y k = 1 := by
          dsimp only [y]
          rw [show ((k + 16 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 16 by omega, hturn16]
          ring
        have hy_mod (a d : ℕ) : y (a + d) - y a = y (a % 16 + d) - y (a % 16) := by
          have hmul : ∀ q r, y (r + 16 * q) = y r + q := by
            intro q
            induction q with
            | zero => intro r; simp
            | succ q ih =>
              intro r
              rw [show r + 16 * (q + 1) = (r + 16 * q) + 16 by omega]
              have hp := hy_per (r + 16 * q)
              have hr := ih r
              push_cast; linarith only [hp, hr]
          have ha : a = a % 16 + 16 * (a / 16) := (Nat.mod_add_div a 16).symm
          conv_lhs => rw [ha, show a % 16 + 16 * (a / 16) + d = (a % 16 + d) + 16 * (a / 16) by omega]
          rw [hmul (a / 16) (a % 16 + d), hmul (a / 16) (a % 16)]; ring
        have hy_step (k : ℕ) : 0 ≤ y (k + 1) - y k ∧ 1000000000 * (y (k + 1) - y k) ≤ 69966142 := by
          have hg := F0.gaps ((k : ℤ) - 1)
          rw [show ((k : ℤ) - 1) + 1 = ((k + 1 : ℕ) : ℤ) - 1 by omega] at hg
          refine ⟨hg.1, ?_⟩
          have hg2 := hg.2
          norm_num [DiskCovering.N30.Lower.Classification.OwnerWindows.maxTurn, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at hg2
          dsimp only [y]
          rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
          linarith only [hg2]
        have hy_mono : ∀ a b, a ≤ b → y a ≤ y b := by
          intro a b hab
          induction b, hab using Nat.le_induction with
          | base => exact le_rfl
          | succ b _ ih => linarith only [ih, (hy_step b).1]
        have hdelta (a c : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin) :
            F0.x c - F0.x a + (if c < a then (1 : ℝ) else 0) =
              DiskCovering.N30.Lower.Classification.PinRodWindow.delta D (b + a) (b + c) := by
          have h := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.rotateCollar_delta F a c
          rw [profile (b + c), profile (b + a)] at h
          simpa only [F0, DiskCovering.N30.Lower.Classification.PinRodWindow.delta, add_sub_assoc] using h
        have hy_delta (u span : ℕ) (hspan1 : 1 ≤ span) (hspan15 : span ≤ 15) :
            y (u + span) - y u =
              DiskCovering.N30.Lower.Classification.PinRodWindow.delta D
                (b + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue ((u : ℤ) - 1))
                (b + (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue ((u : ℤ) - 1) + (span : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin))) := by
          let a := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue ((u : ℤ) - 1)
          let c := a + (span : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin)
          rw [← hdelta a c]
          dsimp only [y, DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.turnAt]
          have hc : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (((u + span : ℕ) : ℤ) - 1) = c := by
            apply Fin.ext
            change ((((u + span : ℕ) : ℤ) - 1) % 16).toNat = ((((u : ℤ) - 1) % 16).toNat + span % 16) % 16
            omega
          rw [hc]
          by_cases hlt : c < a
          · have hq : (((u + span : ℕ) : ℤ) - 1) / 16 = ((u : ℤ) - 1) / 16 + 1 := by
              change ((((u : ℤ) - 1) % 16).toNat + span % 16) % 16 < (((u : ℤ) - 1) % 16).toNat at hlt
              omega
            simp only [hlt, ite_true, hq, Int.cast_add, Int.cast_one]; ring
          · have hq : (((u + span : ℕ) : ℤ) - 1) / 16 = ((u : ℤ) - 1) / 16 := by
              change ¬((((u : ℤ) - 1) % 16).toNat + span % 16) % 16 < (((u : ℤ) - 1) % 16).toNat at hlt
              omega
            simp only [hlt, ite_false, hq]; ring
        have hstep_eq (i : I) : l'.getD i.val 0 = DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M R TR.full (i.cast hRsize.symm) := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          simp only [eqR, List.getElem_ofFn]
        have hres_a0 (i : I) :
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue ((prefixSum l' i.val : ℤ) - 1) =
            (0 - 1 : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin) + (prefixSum l' i.val : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin) := by
          apply Fin.ext
          change (((prefixSum l' i.val : ℤ) - 1) % 16).toNat = (15 + prefixSum l' i.val % 16) % 16
          omega
        have hba0 (i : I) :
            b + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue ((prefixSum l' i.val : ℤ) - 1) =
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.start M R hb (i.cast hRsize.symm) := by
          rw [hres_a0 i]
          have hfirst := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.first M R TR hb (i.cast hRsize.symm)
          rw [hfirst]
          dsimp only [b, DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.origin, Fin.val_cast]
          abel
        have hsingle (i : I) :
            1000000000 * (y (prefixSum l' i.val % 16 + (1 + l'.getD i.val 0)) - y (prefixSum l' i.val % 16)) ≤ 226961000 := by
          rw [← hy_mod (prefixSum l' i.val) (1 + l'.getD i.val 0)]
          have hdi_le : l'.getD i.val 0 ≤ 3 := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact lowR _ (List.getElem_mem _)
          rw [hy_delta (prefixSum l' i.val) (1 + l'.getD i.val 0) (by omega) (by omega)]
          have hvw := (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.physical M R TR hb hm.le (i.cast hRsize.symm)).single
          have hone : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.support M R hb (i.cast hRsize.symm) =
              b + (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue ((prefixSum l' i.val : ℤ) - 1) + ((1 + l'.getD i.val 0 : ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin)) := by
            rw [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.endpoint M R TR hb (i.cast hRsize.symm)]
            have hst : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.support M R hb
                (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous R (i.cast hRsize.symm)) =
                b + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue ((prefixSum l' i.val : ℤ) - 1) + 1 := by
              rw [hba0 i]; dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.start]; abel
            rw [hst, ← hstep_eq i]; push_cast; abel
          rw [hba0 i, ← hone]
          norm_num [DiskCovering.N30.Lower.Classification.OwnerWindows.LengthBand.cap] at hvw ⊢
          linarith only [hvw]
        have hdouble (i : I) :
            1000000000 * (y (prefixSum l' i.val % 16 + (1 + l'.getD i.val 0 + l'.getD ((i.val + 1) % 12) 0)) - y (prefixSum l' i.val % 16)) ≤ 337280000 := by
          rw [← hy_mod (prefixSum l' i.val) (1 + l'.getD i.val 0 + l'.getD ((i.val + 1) % 12) 0)]
          have hdi_le : l'.getD i.val 0 ≤ 3 := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact lowR _ (List.getElem_mem _)
          have hdj_le : l'.getD ((i.val + 1) % 12) 0 ≤ 3 := by
            have hm12 : (i.val + 1) % 12 < 12 := Nat.mod_lt _ (by decide)
            rw [List.getD_eq_getElem _ _ (by omega)]; exact lowR _ (List.getElem_mem _)
          rw [hy_delta (prefixSum l' i.val) (1 + l'.getD i.val 0 + l'.getD ((i.val + 1) % 12) 0) (by omega) (by omega)]
          have hvw := (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.physical M R TR hb hm.le (i.cast hRsize.symm)).double
          let k := finRotate R.size (i.cast hRsize.symm)
          have hk_eq : k = (⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩ : I).cast hRsize.symm := by
            apply Fin.ext; simp [k, hRsize, Fin.val_add]
          have hone : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.support M R hb (i.cast hRsize.symm) =
              b + (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue ((prefixSum l' i.val : ℤ) - 1) + ((1 + l'.getD i.val 0 : ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin)) := by
            rw [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.endpoint M R TR hb (i.cast hRsize.symm)]
            have hst : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.support M R hb
                (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous R (i.cast hRsize.symm)) =
                b + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue ((prefixSum l' i.val : ℤ) - 1) + 1 := by
              rw [hba0 i]; dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.start]; abel
            rw [hst, ← hstep_eq i]; push_cast; abel
          have htwo : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.support M R hb k =
              b + (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue ((prefixSum l' i.val : ℤ) - 1) + ((1 + l'.getD i.val 0 + l'.getD ((i.val + 1) % 12) 0 : ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.Pin)) := by
            have prev : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous R k = i.cast hRsize.symm :=
              (finRotate R.size).symm_apply_apply _
            rw [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.endpoint M R TR hb k, prev, hone, hk_eq,
              ← hstep_eq ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩]
            push_cast; abel
          rw [hba0 i, ← htwo]
          norm_num only [DiskCovering.N30.Lower.Classification.OwnerWindows.LengthBand.cap,
            Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] at hvw
          linarith only [hvw]
        have hbookAll : ∀ r ∈ DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.book,
            ∀ (i : Fin 12) (back : Bool),
              (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l' r i back).matches 0 l' r = true →
              let u := (if back then prefixSum l' i.val + l'.getD i.val 0 + 1 + 16 - r.span else prefixSum l' i.val) % 16
              1000000000 * (y (u + r.span) - y u) ≤ (((⌊r.hi * 1000000000⌋).toNat : ℕ) : ℝ) →
              1000000000 * (y (u + r.span) - y u) ≤ (((⌈r.lo * 1000000000⌉).toNat : ℕ) : ℝ) := by
          intro r hr i back hmat u hhi
          obtain ⟨hrlo0, hrhi0, _, hrspan15⟩ := book_bounds_ok r hr
          let hF0_12 : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Collar (k:=12) 0 l' :=
            castCollar hRsize F0
          have hx_eq : hF0_12.x = F0.x := castCollar_x hRsize F0
          have hangle_eq : (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l' r i back).angle hF0_12 r.span -
              (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l' r i back).angle hF0_12 0 =
              y (u + r.span) - y u :=
            angle_eq_y_diff lenR hF0_12 y (fun k => by simp only [y, hx_eq])
              (fun z => by simpa only [hx_eq] using hturn16 z) hy_mod r hrspan15 i back
          have hfl : ((⌊r.hi * 1000000000⌋.toNat : ℕ) : ℝ) ≤ (r.hi : ℝ) * 1000000000 := by
            have h0 : (0 : ℤ) ≤ ⌊r.hi * 1000000000⌋ := Int.floor_nonneg.mpr (by linarith)
            have h1 : ((⌊r.hi * 1000000000⌋.toNat : ℕ) : ℤ) = ⌊r.hi * 1000000000⌋ := Int.toNat_of_nonneg h0
            have h2 : (⌊r.hi * 1000000000⌋ : ℚ) ≤ r.hi * 1000000000 := Int.floor_le _
            have h3 : ((⌊r.hi * 1000000000⌋ : ℤ) : ℝ) ≤ (r.hi : ℝ) * 1000000000 := by exact_mod_cast h2
            rw [← Int.cast_natCast, h1]
            exact h3
          have hhi_real : (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l' r i back).angle hF0_12 r.span -
              (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l' r i back).angle hF0_12 0 ≤ (r.hi : ℝ) := by
            rw [hangle_eq]; linarith only [hhi, hfl]
          have hex := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.excludes hF0_12 r hr
            (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k:=12) 0 l' r i back) hmat
          have hlt_lo : y (u + r.span) - y u < (r.lo : ℝ) := by
            rw [← hangle_eq]
            exact lt_of_not_ge fun hge => hex ⟨hge, hhi_real⟩
          have hcl : (r.lo : ℝ) * 1000000000 ≤ ((⌈r.lo * 1000000000⌉.toNat : ℕ) : ℝ) := by
            have h0 : (0 : ℤ) ≤ ⌈r.lo * 1000000000⌉ := Int.ceil_nonneg (by linarith)
            have h1 : ((⌈r.lo * 1000000000⌉.toNat : ℕ) : ℤ) = ⌈r.lo * 1000000000⌉ := Int.toNat_of_nonneg h0
            have h2 : r.lo * 1000000000 ≤ (⌈r.lo * 1000000000⌉ : ℚ) := Int.le_ceil _
            have h3 : (r.lo : ℝ) * 1000000000 ≤ ((⌈r.lo * 1000000000⌉ : ℤ) : ℝ) := by exact_mod_cast h2
            rw [← Int.cast_natCast, h1]
            exact h3
          linarith only [hlt_lo, hcl]
        exact refuteFull_sound hy_per hy_mono hy_mod (fun k => (hy_step k).2) l' lenR hsingle hdouble hbookAll href
    have hord : ordered (word (seek l')) (-r₀) false = l := by
      have hw : word (seek l') = digit l' := congrArg digit seen'
      rw [ordered, hw]
      apply List.ext_getElem (by simp [len])
      intro j hj _
      rw [List.getElem_ofFn]
      have hlen' : l'.length = 12 := lenR
      have hidx : (shellMove (-r₀) false ⟨j, by omega⟩).val < l'.length := by omega
      rw [digit, List.getD_eq_getElem _ _ hidx]
      simp only [hl', List.getElem_rotate, len]
      congr 1
      change ((-r₀ + ⟨j, by omega⟩ : I).val + r₀.val) % 12 = j
      have hfin : ((-r₀ + ⟨j, by omega⟩ : I) + r₀ : I) = ⟨j, by omega⟩ := by abel
      have hv := congrArg Fin.val hfin
      simpa only [Fin.val_add] using hv
    simpa only [hord] using invariant (seek l') (-r₀) false
  let a:=seek l
  have orig:word a=v:=(congrArg digit seen).trans digitsEq
  let b:=decide ((n/2)%2=1)
  let g : I:=s+⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩
  have moved:ordered (word a) g b=List.ofFn (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n):=by
    unfold ordered
    apply congrArg List.ofFn
    funext j
    rw [orig]
    by_cases rev:(n/2)%2=1 <;> simp [v,b,g,DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word,DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot,shellMove,rev]
  let r:=seek (ordered (word a) g b)
  have back:word r=DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n:=
    (congrArg digit ((invariant a g b).trans moved)).trans (digit_ofFn _)
  exact ⟨r,back.symm⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatches
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder (I)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches (ordered)
open scoped BigOperators Fin.NatCast
noncomputable section

def Clear (k:Fin 814) (v:I→ℕ):Prop:=∀p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price,p∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatchData.rows → p.ring.k=12 →
    DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.funded k p.ring.debit → ∀(g:I)(b swap:Bool),digits 12 p.ring.code=ordered v g b →
    p.matches (DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.name g b swap) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original k)=false

def Split (k:Fin 814) (v:I→ℕ):Prop:=∀p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price,p∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatchData.rows → p.ring.k=12 →
    ∀(vertices:Finset (Fin 14))(d:ℕ),DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.funded k d →
    (∀i∈vertices,∀j∈vertices,i≠j → ∀f∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original k,i∈f → j∉f) →
    p.ring.debit*p.ring.corePrice≤(∑i∈vertices,siteCredit (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.fullValence k v i))*p.ring.ownerPrice+d*p.ring.corePrice → ∀(g:I)(b swap:Bool),digits 12 p.ring.code=ordered v g b →
    p.matches (DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.name g b swap) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original k)=false

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=12)

theorem clear (hm:M.diagram.m=30) (hb:M.diagram.B=16) (spine:Classification.TwoFanJunctions.Spine D (originalBlock M.root)) (m:Fin 814) (s:I) (n:ℕ)
    (disk:(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk spine (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root))
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅) :
    Clear m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) := by
  have credit (d:ℕ) (h:DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.funded m d):PhysicalCredit M d:=by
    rcases h with old|area
    · obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.credit M P T hk spine m s n disk
      exact ⟨F,r,proof,old.trans le⟩
    · obtain ⟨V⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer.place M P hk spine m s n disk
      obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer.credit M P T m V
      exact ⟨F,r,proof,area.trans le⟩
  intro p mem size paid g b chosen word
  have ck:=List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatchData.accepted.2 p mem
  have bounds:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Bounds p:=DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.budgetBounds ck
  apply DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.placed M P T hk hm hb spine m s n disk p size g b chosen word
  intro a back R seen deep
  cases test:p.matches (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label D R p.ring.k back deep) (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)) with
  | false=>rfl
  | true=>exact (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.physical_of_budget M hm.le hb R T.full (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) S A empty p ck
      (size.trans hk.symm) back seen (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.mount_of_matches D R p bounds.faces back deep test) (credit p.ring.debit paid)).elim

theorem split (hm:M.diagram.m=30) (hb:M.diagram.B=16) (spine:Classification.TwoFanJunctions.Spine D (originalBlock M.root)) (m:Fin 814) (s:I) (n:ℕ)
    (disk:(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk spine (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root))
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅)
    (owners:DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.OwnerProfile M (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.fullValence m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n))) :
    Split m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) := by
  have credit (d:ℕ) (h:DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.funded m d):PhysicalCredit M d:=by
    rcases h with old|area
    · obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.credit M P T hk spine m s n disk
      exact ⟨F,r,proof,old.trans le⟩
    · obtain ⟨V⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer.place M P hk spine m s n disk
      obtain ⟨F,r,proof,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer.credit M P T m V
      exact ⟨F,r,proof,area.trans le⟩
  intro p mem size vertices d paid independent rate g b chosen word
  have ck:=List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatchData.accepted.2 p mem
  have bounds:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Bounds p:=DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.budgetBounds ck
  apply DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.placed M P T hk hm hb spine m s n disk p size g b chosen word
  intro a back R seen deep
  cases test:p.matches (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.label D R p.ring.k back deep) (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)) with
  | false=>rfl
  | true=>exact (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.physical_split_of_budget M hm.le hb R T.full (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) S A empty p ck
      (size.trans hk.symm) back seen (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.mount_of_matches D R p bounds.faces back deep test) _ d rate (owners vertices independent).2 (credit d paid)).elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatches
end
