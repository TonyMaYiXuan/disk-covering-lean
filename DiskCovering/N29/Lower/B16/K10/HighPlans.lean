module

public import DiskCovering.N29.Lower.B16.K10.HighData
public import DiskCovering.N29.Lower.B16.K10.HighPatches
public import DiskCovering.N29.Lower.B16.RingHighAfter97
public import DiskCovering.N29.Lower.B16.RingChordWindow
meta import DiskCovering.N29.Lower.B16.K10.HighData
meta import DiskCovering.N29.Lower.B16.K10.HighPatches
meta import DiskCovering.N29.Lower.B16.RingHighAfter97
meta import DiskCovering.N29.Lower.B16.RingChordWindow

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (two)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim arcTurnCap positiveOwners)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Bridge.Receiver.BridgeLeaf (steps turnLimit)
open Fin.NatCast
open scoped BigOperators

def applyShell (s : Shell) (b : Bool) (j : Shell) : Site13 := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.coreShell (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j)
def applyLabel (s : Shell) (b : Bool) (p : Fin 6) (j : Site13) : Site13 :=
  if h : j.val<10 then applyShell s b ⟨j.val,h⟩ else ⟨(DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.move p.val j.val)%13,by omega⟩
def degree (h : Option (Fin 4)) (s : Shell) (b : Bool) (j : Shell) :=
  ((DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.sourceSet h).filter (fun F=>applyShell s b j∈F)).card
def adjacent (h : Option (Fin 4)) (s : Shell) (b : Bool) (j k : Shell) : Prop :=
  j≠k ∧ ∃ t∈DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.sourceSet h, applyShell s b j∈t ∧ applyShell s b k∈t
instance (h s b j k) : Decidable (adjacent h s b j k) := by unfold adjacent;infer_instance

def rimHand (g : Shell → Nat) (j : Shell) (u : Fin 6) : Hand := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j + (u.val:Hand)-1
def forbidden (g : Shell → Nat) (j k : Shell) : Prop :=
  ∃ u v : Fin 6,u.val ≤ g j+1 ∧ v.val ≤ g k+1 ∧
    let a := rimHand g j u
    let b := rimHand g k v
    a ≠ b ∧ (turnLimit true < (steps a b:ℚ)*arcTurnCap ∧ (steps a b:ℚ)*arcTurnCap < 1-turnLimit true) ∧
    (turnLimit true < (steps b a:ℚ)*arcTurnCap ∧ (steps b a:ℚ)*arcTurnCap < 1-turnLimit true)
instance (g j k) : Decidable (forbidden g j k) := by unfold forbidden;infer_instance

inductive Plan where
  | star (j : Shell)
  | chord (j k : Shell)
  | price (c : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice) (p : Fin 6)
def plan (e : Family) (h : Option (Fin 4)) (s : Shell) (b : Bool) : Plan :=
  let base := 4*(20*(h.map Fin.val).getD 4+2*s.val+b.toNat)
  let get := fun j => ((plans e).getD (base+j) (-1)).toNat
  match get 0 with
  | 0 => .star ⟨get 1%10,by omega⟩
  | 1 => .chord ⟨get 1%10,by omega⟩ ⟨get 2%10,by omega⟩
  | _ => .price ⟨0,[],0,⟨get 1%blockCount,Nat.mod_lt _ (by decide)⟩,get 2⟩ ⟨get 3%6,by omega⟩

def wordAt (e : Family) (j : Shell) : Nat := (word e).getD j.val 0
def owns (h : Option (Fin 4)) (s : Shell) (b : Bool) (p : Fin 6) (row : Row) : Prop :=
  ∀ t∈triples row.tag,t.image (applyLabel s b p)∈DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.sourceSet h
instance (h s b p row) : Decidable (owns h s b p row) := by unfold owns;infer_instance

def shapeMasks (h : Option (Fin 4)) (s : Shell) (b : Bool) (p : Fin 6) : List Nat :=
  ((DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.sourceSet h).val.map fun f=>∑ j : Site13,
    if applyLabel s b p j∈f then (2:Nat)^j.val else 0).sort (· ≤ ·)

def certifiedPrice (e : Family) (h : Option (Fin 4)) (s : Shell) (b : Bool) (c : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice) :=
  (List.finRange 6).any (fun p=>DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.identified (word e) (0,shapeMasks h s b p) c)

def testPlan (e : Family) (h : Option (Fin 4)) (s : Shell) (b : Bool) : Bool :=
  match plan e h s b with
  | .star j => decide (degree h s b j+2+wordAt e j<4)
  | .chord j k => decide (adjacent h s b j k ∧ forbidden (wordAt e) j k)
  | .price c p => certifiedPrice e h s b c && (match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup c with
    | none => false
    | some row => decide (row.kind=4 ∧ owns h s b p row))
private theorem sum_if_two_pow_lt (n : Nat) (P : Fin n → Prop) [DecidablePred P] :
    (∑ j : Fin n, if P j then (2 : Nat)^j.val else 0) < 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j => P j.castSucc)
    have h2 : (if P (Fin.last n) then (2 : Nat)^(Fin.last n).val else 0) ≤ 2^n := by
      split_ifs <;> simp [Fin.val_last]
    simp only [Fin.val_castSucc] at h1 ⊢
    rw [Nat.pow_succ, Nat.mul_two]
    omega

private theorem testBit_sum_two_pow (n : Nat) (P : Fin n → Prop) [DecidablePred P] (k : Nat) :
    (∑ j : Fin n, if P j then (2 : Nat)^j.val else 0).testBit k =
      if h : k < n then decide (P ⟨k, h⟩) else false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    set S := ∑ j : Fin n, if P j.castSucc then (2 : Nat)^j.val else 0
    have hS : S < 2^n := sum_if_two_pow_lt n (fun j => P j.castSucc)
    have hIH := ih (fun j => P j.castSucc)
    by_cases hp : P (Fin.last n)
    · simp only [hp, ↓reduceIte, Fin.val_castSucc, Fin.val_last]
      change (S + 2^n).testBit k = _
      by_cases hkn : k < n
      · have hk1 : k < n + 1 := by omega
        simp only [hk1, hkn, ↓reduceDIte] at hIH ⊢
        change S.testBit k = decide (P ⟨k, hk1⟩) at hIH
        rw [← hIH]
        simp only [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2^n = (2 * 2^(n - k - 1)) * 2^k := by
          have : n = (n - k - 1) + 1 + k := by omega
          conv_lhs => rw [this, Nat.pow_add, Nat.pow_add, Nat.pow_one]
          ring
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.add_mul_mod_self_left]
      · by_cases hkeq : k = n
        · subst hkeq
          simp only [Nat.lt_succ_self, ↓reduceDIte, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (S + 2^k) / 2^k = 1 := by
            rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hS, zero_add]
          rw [hdiv]
          have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
          simp [hlast, hp]
        · have hgt : ¬ k < n + 1 := by omega
          simp only [hgt, ↓reduceDIte]
          have hlt : S + 2^n < 2^k := by
            have hkge : n + 1 ≤ k := by omega
            have : 2^(n+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) hkge
            rw [Nat.pow_succ, Nat.mul_two] at this
            omega
          simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
          decide
    · simp only [hp, ↓reduceIte, add_zero, Fin.val_castSucc]
      change S.testBit k = _
      by_cases hkn : k < n
      · simp only [show k < n + 1 by omega, hkn, ↓reduceDIte] at hIH ⊢
        rw [hIH]; rfl
      · by_cases hkeq : k = n
        · subst hkeq
          simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceDIte] at hIH ⊢
          change S.testBit k = false at hIH
          have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
          simp [hIH, hlast, hp]
        · simp only [show ¬ k < n + 1 by omega, hkn, ↓reduceDIte] at hIH ⊢
          exact hIH

private def faceMask (f : Finset Site13) : Nat :=
  ∑ j : Site13, if j ∈ f then (2 : Nat)^j.val else 0

private theorem faceMask_testBit (f : Finset Site13) (j : Site13) :
    (faceMask f).testBit j.val = decide (j ∈ f) := by
  unfold faceMask
  rw [testBit_sum_two_pow 13 (fun x => x ∈ f) j.val]
  simp [j.isLt]

private theorem faceMask_injective : Function.Injective faceMask := by
  intro f g hfg
  ext j
  have h1 := congrArg (fun m => Nat.testBit m j.val) hfg
  simpa [faceMask_testBit] using h1

private theorem lor3_two_pow_eq_faceMask (u v w : Site13) :
    (2^u.val) ||| (2^v.val) ||| (2^w.val) = faceMask ({u, v, w} : Finset Site13) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_lor, Nat.testBit_lor, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow]
  unfold faceMask
  rw [testBit_sum_two_pow 13]
  by_cases hk : k < 13
  · simp [hk, Fin.ext_iff, eq_comm, Bool.or_assoc]
  · simp [hk]; omega

private def hIdx (h : Option (Fin 4)) : Fin 5 :=
  match h with
  | none => ⟨4, by decide⟩
  | some x => ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩

private theorem hIdx_opt (h : Option (Fin 4)) :
    (if hl : (hIdx h).val < 4 then some ⟨(hIdx h).val, hl⟩ else none) = h := by
  cases h with
  | none => rfl
  | some x => simp [hIdx, x.isLt]

private def sourceMasksVec : Vector (List Nat) 5 :=
  Vector.ofFn fun hi : Fin 5 =>
    let h : Option (Fin 4) := if hl : hi.val < 4 then some ⟨hi.val, hl⟩ else none
    ((DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.sourceSet h).val.map faceMask).sort (· ≤ ·)

private theorem sourceMasks_coe (h : Option (Fin 4)) :
    ((sourceMasksVec[(hIdx h).val] : List Nat) : Multiset Nat) = (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.sourceSet h).val.map faceMask := by
  have hget : sourceMasksVec[(hIdx h).val] = ((DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.sourceSet h).val.map faceMask).sort (· ≤ ·) := by
    dsimp only [sourceMasksVec]
    rw [Vector.getElem_ofFn]
    simp [hIdx_opt h]
  rw [hget, Multiset.sort_eq]

private theorem mem_sourceMasks_iff (h : Option (Fin 4)) (m : Nat) :
    m ∈ sourceMasksVec[(hIdx h).val] ↔ ∃ f ∈ DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.sourceSet h, faceMask f = m := by
  rw [← Multiset.mem_coe, sourceMasks_coe h, Multiset.mem_map]
  simp only [Finset.mem_def]

@[no_expose] private def smallBlocks : Vector (Array Row) 8 :=
  Vector.ofFn fun b : Fin 8 =>
    if h : b.val < blockCount then ((DiskCovering.Exact.Certificate.CompactStream.parse (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.payload ⟨b.val, h⟩) readRows).getD []).toArray else #[]

private theorem fastLookup_eq (blks : Vector (Array Row) 8) (hblks : blks = smallBlocks)
    (b : Block) (slot : Nat) :
    (if h : b.val < 8 then (blks[b.val])[slot]? else (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.directory.get b)[slot]?) =
      (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.directory.get b)[slot]? := by
  subst hblks
  split_ifs with hb
  · dsimp only [smallBlocks, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.directory]
    change ((Vector.ofFn fun b : Fin 8 =>
      if h : b.val < blockCount then ((DiskCovering.Exact.Certificate.CompactStream.parse (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.payload ⟨b.val, h⟩) readRows).getD []).toArray else #[])[b.val])[slot]? =
      ((Vector.ofFn fun b => (DiskCovering.Exact.Certificate.CompactStream.parse (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.payload b) readRows).getD [])[b.val])[slot]?
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    split_ifs with hbc
    · rw [List.getElem?_toArray]
    · exact absurd b.isLt hbc
  · rfl

private def badSpan (d ca cb : Nat) : Bool :=
  let w := ca + cb
  (7 + ca + 16 - d) % 16 ≤ w || (8 + ca + 16 - d) % 16 ≤ w || (9 + ca + 16 - d) % 16 ≤ w

private theorem pairBad_iff (a b : Hand) :
    (let s := steps a b; 7 ≤ s && s ≤ 9) = true ↔
      a ≠ b ∧ (turnLimit true < (steps a b:ℚ)*arcTurnCap ∧ (steps a b:ℚ)*arcTurnCap < 1-turnLimit true) ∧
      (turnLimit true < (steps b a:ℚ)*arcTurnCap ∧ (steps b a:ℚ)*arcTurnCap < 1-turnLimit true) := by
  revert a b; native_decide

private theorem badSpan_iff_aux (sa sb : Hand) (ca cb : Fin 6) :
    badSpan (steps sa sb) ca.val cb.val = true ↔
      ∃ u v : Fin 6, u.val ≤ ca.val ∧ v.val ≤ cb.val ∧
        let s := steps (sa + (u.val : Hand) - 1) (sb + (v.val : Hand) - 1)
        7 ≤ s && s ≤ 9 := by
  revert sa sb ca cb; native_decide

private theorem forbiddenFast_iff (g : Shell → Nat) (j k : Shell) :
    badSpan (steps (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j) (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g k)) (min 5 (g j + 1)) (min 5 (g k + 1)) = true ↔
      forbidden g j k := by
  let ca : Fin 6 := ⟨min 5 (g j + 1), by omega⟩
  let cb : Fin 6 := ⟨min 5 (g k + 1), by omega⟩
  change badSpan (steps (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j) (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g k)) ca.val cb.val = true ↔ _
  rw [badSpan_iff_aux (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j) (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g k) ca cb]
  unfold forbidden rimHand
  constructor <;> rintro ⟨u, v, hu, hv, hrest⟩
  · refine ⟨u, v, hu.trans (Nat.min_le_right _ _), hv.trans (Nat.min_le_right _ _), (pairBad_iff _ _).mp hrest⟩
  · refine ⟨u, v, Nat.le_min.mpr ⟨Nat.le_of_lt_succ u.isLt, hu⟩, Nat.le_min.mpr ⟨Nat.le_of_lt_succ v.isLt, hv⟩, (pairBad_iff _ _).mpr hrest⟩

private def extList : Vector DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Exterior 7 :=
  #v[⟨0, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨13, by decide⟩,
     ⟨20, by decide⟩, ⟨23, by decide⟩, ⟨26, by decide⟩]

private def smallExtPayload (e : Family) : DiskCovering.Exact.Certificate.CompactStream.Payload :=
  ![ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block000.payload, ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block007.payload, ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block009.payload,
    ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block013.payload, ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block020.payload, ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block023.payload,
    ChoiceBlocks.Classification.SixteenRingCore.TenJoint.Choices.Block026.payload] e

private theorem smallExtPayload_eq (e : Family) :
    smallExtPayload e = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.payload (extList.get e) := by
  fin_cases e <;> rfl

private theorem ext_find_eq :
    ∀ e : Family, (List.finRange 40).find? (fun x => DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.word x == word e) = some (extList.get e) := by
  decide

private theorem ext_word_eq :
    ∀ e : Family, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.word (extList.get e) = word e := by
  decide

private def extLetters (e : Family) : List DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice :=
  (DiskCovering.Exact.Certificate.CompactStream.parse (smallExtPayload e) (DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.readChoice)).getD []

private theorem extLetters_eq (e : Family) : extLetters e = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.letters (extList.get e) := by
  simp [extLetters, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.letters, smallExtPayload_eq]

private def extPos (e : Family) : Std.HashMap (Nat × List Nat) Nat :=
  (extLetters e).zipIdx.foldl (fun m t => m.insert (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.signature t.1) t.2) ∅

private theorem extPos_eq (e : Family) : extPos e = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.positions (extList.get e) := by
  simp [extPos, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.positions, extLetters_eq]

@[no_expose] private def extData : Vector (Std.HashMap (Nat × List Nat) Nat × Array DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice) 7 :=
  Vector.ofFn fun e : Family => (extPos e, (extLetters e).toArray)

private theorem identified_of_fast (e : Family) (k : Nat × List Nat) (c : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice)
    (h : (match (extData[e.val]).1[k]? with
      | none => false
      | some idx => match (extData[e.val]).2[idx]? with
        | none => false
        | some ch => decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.signature ch = k ∧ ch.block = c.block ∧ ch.slot = c.slot)) = true) :
    DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.identified (word e) k c = true := by
  have had : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.address (word e) k =
      match (extPos e)[k]? with
      | none => none
      | some i => some (extList.get e, i) := by
    unfold DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.address
    rw [ext_find_eq e]
    dsimp only [Bind.bind, Option.bind, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.positionsByWord]
    have hposEq : (Vector.ofFn DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.positions).get (extList.get e) = extPos e := by
      change (Vector.ofFn DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.positions)[(extList.get e).val] = extPos e
      rw [Vector.getElem_ofFn, extPos_eq e]
    rw [hposEq]
    cases (extPos e)[k]? <;> rfl
  have hdata : extData[e.val] = (extPos e, (extLetters e).toArray) := by
    dsimp only [extData]; rw [Vector.getElem_ofFn]
  rw [hdata] at h
  unfold DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.identified
  rw [had]
  cases hpos : (extPos e)[k]? with
  | none => simp [hpos] at h
  | some idx =>
    simp only [hpos] at h ⊢
    have hrowEq : (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.rowsByWord.get (extList.get e)) = (extLetters e).toArray := by
      dsimp only [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.rowsByWord]
      change (Vector.ofFn (fun x => (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.letters x).toArray))[(extList.get e).val] = (extLetters e).toArray
      rw [Vector.getElem_ofFn, extLetters_eq e]
    rw [hrowEq]
    cases hrow : (extLetters e).toArray[idx]? with
    | none => simp [hrow] at h
    | some ch =>
      simp only [hrow] at h ⊢
      obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
      exact decide_eq_true ⟨ext_word_eq e, h1, h2, h3⟩

private def lblTable : Vector (Vector Nat 13) 120 :=
  Vector.ofFn fun idx : Fin 120 =>
    let s : Shell := ⟨idx.val / 12, by omega⟩
    let b : Bool := (idx.val / 6) % 2 == 1
    let p : Fin 6 := ⟨idx.val % 6, by omega⟩
    Vector.ofFn fun j : Site13 => (applyLabel s b p j).val

private theorem lblTable_get (s : Shell) (b : Bool) (p : Fin 6) (j : Site13)
    (hl : 12 * s.val + 6 * b.toNat + p.val < 120 := by have := Bool.toNat_lt b; omega) :
    (lblTable[12 * s.val + 6 * b.toNat + p.val])[j.val] =
      (applyLabel s b p j).val := by
  dsimp only [lblTable]
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
  have hs : (12 * s.val + 6 * b.toNat + p.val) / 12 = s.val := by
    have := Bool.toNat_lt b; have := p.isLt; omega
  have hb : ((12 * s.val + 6 * b.toNat + p.val) / 6 % 2 == 1) = b := by
    have := p.isLt; cases b <;> simp <;> omega
  have hp : (12 * s.val + 6 * b.toNat + p.val) % 6 = p.val := by
    have := Bool.toNat_lt b; have := p.isLt; omega
  simp only [hs, hb, hp, Fin.eta]

private def shapeMasksFast (src : List Nat) (lbl : Vector Nat 13) : List Nat :=
  (src.map fun fm =>
    (List.finRange 13).foldl (fun acc j =>
      if fm.testBit (lbl[j.val]) then acc + 2 ^ j.val else acc) 0).mergeSort (fun x1 x2 => decide (x1 ≤ x2))

private theorem foldl_add_if_nat {α : Type*} (P : α → Bool) (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => if P x then acc + f x else acc) init =
      init + (l.map fun x => if P x then f x else 0).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    by_cases h : P a <;> simp [h, ih, add_assoc]

private theorem shapeMasksFast_eq (h : Option (Fin 4)) (s : Shell) (b : Bool) (p : Fin 6)
    (hl : 12 * s.val + 6 * b.toNat + p.val < 120 := by have := Bool.toNat_lt b; omega) :
    shapeMasksFast (sourceMasksVec[(hIdx h).val])
        (lblTable[12 * s.val + 6 * b.toNat + p.val]) =
      shapeMasks h s b p := by
  unfold shapeMasksFast shapeMasks
  rw [← Multiset.coe_sort, ← Multiset.map_coe, sourceMasks_coe h, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun f _ => ?_
  dsimp only [Function.comp_def]
  rw [foldl_add_if_nat, zero_add, ← List.sum_toFinset _ (List.nodup_finRange 13)]
  have hfin : (List.finRange 13).toFinset = (Finset.univ : Finset Site13) := by
    ext x; simp
  rw [hfin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lblTable_get s b p j hl, faceMask_testBit f (applyLabel s b p j)]
  by_cases hm : applyLabel s b p j ∈ f <;> simp [hm]

private theorem foldl_count_testBit (l : List Nat) (k init : Nat) :
    l.foldl (fun c fm => if fm.testBit k then c + 1 else c) init =
      init + (l.filter (·.testBit k)).length := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    by_cases h : a.testBit k
    · simp [h, ih]; omega
    · simp [h, ih]

private theorem filter_coe_multiset {α : Type*} (p : α → Bool) (l : List α) :
    ((l.filter p : List α) : Multiset α) = (l : Multiset α).filter (fun x => p x = true) := by
  rw [Multiset.filter_coe]
  simp only [Bool.decide_eq_true]

private theorem degree_eq_count (h : Option (Fin 4)) (s : Shell) (b : Bool) (j : Shell) :
    (sourceMasksVec[(hIdx h).val]).foldl (fun c fm => if fm.testBit (applyShell s b j).val then c + 1 else c) 0 =
      degree h s b j := by
  rw [foldl_count_testBit, zero_add]
  unfold degree
  rw [← Multiset.coe_card, filter_coe_multiset, sourceMasks_coe h, Multiset.filter_map,
    Multiset.card_map]
  change (Multiset.filter _ (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.sourceSet h).val).card =
    ((DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.sourceSet h).val.filter (fun F => decide (applyShell s b j ∈ F))).card
  congr 1
  refine Multiset.filter_congr fun f _ => ?_
  simp only [Function.comp_def, faceMask_testBit]

private def triplesMaskOk (lbl : Vector Nat 13) (src : List Nat) : List Nat → Bool
  | a :: b :: c :: rest =>
    let m := (2 ^ (lbl[a % 13])) ||| (2 ^ (lbl[b % 13])) ||| (2 ^ (lbl[c % 13]))
    src.any (· == m) && triplesMaskOk lbl src rest
  | _ => true

private theorem owns_of_triplesMaskOk (h : Option (Fin 4)) (s : Shell) (b : Bool) (p : Fin 6)
    (tag : List Nat)
    (hl : 12 * s.val + 6 * b.toNat + p.val < 120 := by have := Bool.toNat_lt b; omega)
    (ok : triplesMaskOk
      (lblTable[12 * s.val + 6 * b.toNat + p.val])
      (sourceMasksVec[(hIdx h).val]) tag = true) :
    ∀ t ∈ triples tag, t.image (applyLabel s b p) ∈ DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.sourceSet h := by
  match tag with
  | [] => intro t ht; simp [triples] at ht
  | [_] => intro t ht; simp [triples] at ht
  | [_, _] => intro t ht; simp [triples] at ht
  | a :: b0 :: c0 :: rest =>
    unfold triplesMaskOk at ok
    rw [Bool.and_eq_true] at ok
    rcases ok with ⟨hhead, hrest⟩
    obtain ⟨m, hmSrc, hmEq⟩ := List.any_eq_true.mp hhead
    have hmEq' : m = (2 ^ (lblTable[12 * s.val + 6 * b.toNat + p.val])[a % 13]) |||
        (2 ^ (lblTable[12 * s.val + 6 * b.toNat + p.val])[b0 % 13]) |||
        (2 ^ (lblTable[12 * s.val + 6 * b.toNat + p.val])[c0 % 13]) := by
      simpa using beq_iff_eq.mp hmEq
    obtain ⟨f, hf, hfm⟩ := (mem_sourceMasks_iff h m).mp hmSrc
    rw [lblTable_get s b p ⟨a % 13, by omega⟩ hl,
        lblTable_get s b p ⟨b0 % 13, by omega⟩ hl,
        lblTable_get s b p ⟨c0 % 13, by omega⟩ hl,
        lor3_two_pow_eq_faceMask] at hmEq'
    have himg : ({⟨a % 13, by omega⟩, ⟨b0 % 13, by omega⟩, ⟨c0 % 13, by omega⟩} : Finset Site13).image (applyLabel s b p) = f := by
      apply faceMask_injective
      rw [hfm, hmEq']
      simp [Finset.image_insert, Finset.image_singleton]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | htRest
    · rwa [himg]
    · exact owns_of_triplesMaskOk h s b p rest hl hrest t htRest

@[no_expose] private def testPlansFast : Bool :=
  let blks := smallBlocks
  let exts := extData
  let srcs := sourceMasksVec
  let lbls := lblTable
  (List.finRange 7).all fun e =>
    let (pos, rows) := exts[e.val]
    (List.finRange 5).all fun hi =>
      let h : Option (Fin 4) := if hl : hi.val < 4 then some ⟨hi.val, hl⟩ else none
      let src := srcs[hi.val]
      (List.finRange 10).all fun s =>
        [false, true].all fun b =>
          match plan e h s b with
          | .star j =>
            let sj := (applyShell s b j).val
            src.foldl (fun c fm => if fm.testBit sj then c + 1 else c) 0 + 2 + wordAt e j < 4
          | .chord j k =>
            let sj := (applyShell s b j).val
            let sk := (applyShell s b k).val
            j != k && src.any (fun fm => fm.testBit sj && fm.testBit sk) &&
              badSpan (steps (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (wordAt e) j) (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (wordAt e) k))
                (min 5 (wordAt e j + 1)) (min 5 (wordAt e k + 1))
          | .price c p =>
            let cert := (List.finRange 6).any fun q =>
              let lbl := lbls[12 * s.val + 6 * b.toNat + q.val]'(by have := Bool.toNat_lt b; omega)
              let k := (0, shapeMasksFast src lbl)
              match pos[k]? with
              | none => false
              | some idx => match rows[idx]? with
                | none => false
                | some ch => decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.signature ch = k ∧ ch.block = c.block ∧ ch.slot = c.slot)
            let lk := if h8 : c.block.val < 8 then (blks[c.block.val])[c.slot]? else DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup c
            cert && match lk with
              | none => false
              | some row => row.kind == 4 &&
                let lblp := lbls[12 * s.val + 6 * b.toNat + p.val]'(by have := Bool.toNat_lt b; omega)
                triplesMaskOk lblp src row.tag

private theorem plans_valid_of_fast (ok : testPlansFast = true) :
    ∀ (e : Family) (h : Option (Fin 4)) (s : Shell) (b : Bool), testPlan e h s b = true := by
  unfold testPlansFast at ok
  dsimp only at ok
  intro e h s b
  have he := List.all_eq_true.mp ok e (List.mem_finRange e)
  have hhi := List.all_eq_true.mp he (hIdx h) (List.mem_finRange _)
  simp only [hIdx_opt h] at hhi
  have hs := List.all_eq_true.mp hhi s (List.mem_finRange s)
  have hb := List.all_eq_true.mp hs b (by cases b <;> simp)
  unfold testPlan
  cases hpl : plan e h s b with
  | star j =>
    simp only [hpl] at hb ⊢
    rw [degree_eq_count h s b j] at hb
    exact hb
  | chord j k =>
    simp only [hpl, Bool.and_eq_true] at hb ⊢
    rcases hb with ⟨⟨hne, hadj⟩, hforb⟩
    obtain ⟨fm, hmSrc, hmBits⟩ := List.any_eq_true.mp hadj
    obtain ⟨f, hf, hfm⟩ := (mem_sourceMasks_iff h fm).mp hmSrc
    rw [Bool.and_eq_true] at hmBits
    have hsj : applyShell s b j ∈ f := by
      have := hmBits.1; rw [← hfm, faceMask_testBit] at this; exact of_decide_eq_true this
    have hsk : applyShell s b k ∈ f := by
      have := hmBits.2; rw [← hfm, faceMask_testBit] at this; exact of_decide_eq_true this
    exact decide_eq_true ⟨⟨bne_iff_ne.mp hne, f, hf, hsj, hsk⟩, (forbiddenFast_iff (wordAt e) j k).mp hforb⟩
  | price c p =>
    simp only [hpl, Bool.and_eq_true] at hb ⊢
    rcases hb with ⟨hcert, hlk⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hcert
      refine List.any_eq_true.mpr ⟨q, List.mem_finRange q, ?_⟩
      rw [← shapeMasksFast_eq h s b q]
      exact identified_of_fast e _ c hq
    · have hlkEq : (if h8 : c.block.val < 8 then (smallBlocks[c.block.val])[c.slot]? else DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup c) =
          DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup c := fastLookup_eq smallBlocks rfl c.block c.slot
      rw [hlkEq] at hlk
      cases hlkp : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup c with
      | none => simp [hlkp] at hlk
      | some row =>
        simp only [hlkp, Bool.and_eq_true, beq_iff_eq] at hlk
        exact decide_eq_true ⟨hlk.1, owns_of_triplesMaskOk h s b p row.tag _ hlk.2⟩

theorem plans_valid : ∀ (e : Family) (h : Option (Fin 4)) (s : Shell) (b : Bool),
    testPlan e h s b = true :=
  plans_valid_of_fast (by native_decide)

def chartFamily (row : Row) : Option Family := (List.finRange 7).find? (fun e=>decide (word e=row.word))
def testTransport (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) : Bool :=
  match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => true
  | some x => match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none => false
    | some row => if row.kind=3 ∧ 14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-27/100≤threshold row then
      match chartFamily row with
      | none => false
      | some e => decide (word e=row.word ∧ ∀ (f : Bool) (a j : Shell),
        let g := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a
        g (pose x f a j)=wordAt e j ∧ ∀ k : Shell,
          forbidden (wordAt e) j k → forbidden g (pose x f a j) (pose x f a k))
      else true

@[no_expose] private def testTransportFast : Bool :=
  let blks := smallBlocks
  let eStarts := Vector.ofFn fun e : Family => Vector.ofFn fun j : Shell => DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (wordAt e) j
  let eCaps := Vector.ofFn fun e : Family => Vector.ofFn fun j : Shell => min 5 (wordAt e j + 1)
  (List.finRange 1652).all fun i =>
    match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
    | none => true
    | some x =>
      let lk := if h8 : x.block.val < 8 then (blks[x.block.val])[x.slot]? else DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x
      match lk with
      | none => false
      | some row =>
        if row.kind = 3 ∧ 14 * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap - 27 / 100 ≤ threshold row then
          match chartFamily row with
          | none => false
          | some e =>
            let es := eStarts[e.val]
            let ec := eCaps[e.val]
            (word e == row.word) &&
            [false, true].all fun f => (List.finRange 10).all fun a =>
              let g := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a
              let gs := Vector.ofFn fun j : Shell => DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j
              let gc := Vector.ofFn fun j : Shell => min 5 (g j + 1)
              (List.finRange 10).all fun j =>
                let pj := pose x f a j
                g pj == wordAt e j &&
                (List.finRange 10).all fun k =>
                  if badSpan (steps (es[j.val]) (es[k.val])) (ec[j.val]) (ec[k.val]) then
                    let pk := pose x f a k
                    badSpan (steps (gs[pj.val]) (gs[pk.val])) (gc[pj.val]) (gc[pk.val])
                  else true
        else true

private theorem transport_of_fast (ok : testTransportFast = true) :
    ∀ i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id, testTransport i = true := by
  unfold testTransportFast at ok
  dsimp only at ok
  intro i
  have hi := List.all_eq_true.mp ok i (List.mem_finRange i)
  unfold testTransport
  cases hent : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => rfl
  | some x =>
    simp only [hent] at hi ⊢
    have hlkEq : (if h8 : x.block.val < 8 then (smallBlocks[x.block.val])[x.slot]? else DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x) =
        DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x := fastLookup_eq smallBlocks rfl x.block x.slot
    rw [hlkEq] at hi
    cases hsrc : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none => simp [hsrc] at hi
    | some row =>
      simp only [hsrc] at hi ⊢
      split_ifs with hcond
      · simp only [hcond] at hi
        cases hcf : chartFamily row with
        | none => simp [hcf] at hi
        | some e =>
          simp only [hcf] at hi
          cases hweq : (word e == row.word)
          · rw [hweq] at hi
            have hf : false = true := hi
            cases hf
          · rw [hweq] at hi
            refine decide_eq_true ⟨beq_iff_eq.mp hweq, fun f a j => ?_⟩
            have hf := List.all_eq_true.mp hi f (by cases f <;> simp)
            have ha := List.all_eq_true.mp hf a (List.mem_finRange a)
            have hj := List.all_eq_true.mp ha j (List.mem_finRange j)
            cases hgj : (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a (pose x f a j) == wordAt e j)
            · rw [hgj] at hj
              have hf2 : false = true := hj
              cases hf2
            · rw [hgj] at hj
              refine ⟨beq_iff_eq.mp hgj, fun k hk => ?_⟩
              have hkAll := List.all_eq_true.mp hj k (List.mem_finRange k)
              have hforbE : badSpan (steps (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (wordAt e) j) (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (wordAt e) k))
                  (min 5 (wordAt e j + 1)) (min 5 (wordAt e k + 1)) = true :=
                (forbiddenFast_iff (wordAt e) j k).mpr hk
              simp only [Vector.getElem_ofFn, Fin.eta] at hkAll
              rw [hforbE] at hkAll
              simp only [↓reduceIte] at hkAll
              exact (forbiddenFast_iff _ (pose x f a j) (pose x f a k)).mp hkAll
      · rfl

theorem transport : ∀ i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id, testTransport i = true :=
  transport_of_fast (by native_decide)

noncomputable section
open scoped Classical
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : Shell → Fin n} {hb : (positiveOwners d).card=16}
theorem forbidden_edge (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) {j k : Shell} (ed : v (W.perm k)∈neighbors D.labels.1 (v (W.perm j))) :
    ¬forbidden W.g j k := by
  rintro ⟨u,v,hu,hv,ne,forward,backward⟩
  let a := rimHand W.g j u
  let b := rimHand W.g k v
  have s : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.touches W.g j a := ⟨u,hu,by dsimp [a,rimHand];abel⟩
  have t : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.touches W.g k b := ⟨v,hv,by dsimp [b,rimHand];abel⟩
  have sq : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present W.g j k a b := ⟨forward.1,forward.2,Or.inl ⟨s,t⟩⟩
  have qs : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.present W.g j k b a := ⟨backward.1,backward.2,Or.inr ⟨t,s⟩⟩
  have ab := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.local_bound W M cap ed a b
  have ba := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.local_bound W M cap ed b a
  rw [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith,ite_eq_left sq,Rat.cast_min] at ab
  rw [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.initialWith,ite_eq_left qs,Rat.cast_min] at ba
  have x := ab.trans (min_le_right _ _)
  have y := ba.trans (min_le_right _ _)
  have wrap : (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap a b : ℝ) + (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap b a:ℝ) = 1 := by
    have h : ∀ a b : Hand,a≠b→DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap a b + DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap b a=1 := by native_decide
    exact_mod_cast h a b ne
  have two : (2:ℝ)*(turnLimit true:ℝ)<1 := by norm_num [turnLimit]
  push_cast at x y
  linarith only [x,y,wrap,two]
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch
