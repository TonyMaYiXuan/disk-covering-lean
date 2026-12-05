module

public import DiskCovering.N27.Lower.B16.Classification.B16OneDeepData.Clauses
meta import DiskCovering.N27.Lower.B16.Classification.B16OneDeepData.Clauses
public import DiskCovering.Exact.Certificate.TwoDeepGraph
meta import DiskCovering.Exact.Certificate.TwoDeepGraph
public import DiskCovering.Exact.Certificate.FiniteBitset
meta import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.N27.Lower.NativeKernel
meta import DiskCovering.N27.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N27.Classification.B16OneDeepMasks

open B16OneDeepFinite B16OneDeepData DiskCovering.Exact
abbrev Edge := Fin 10 × Fin 10

def slot (p : Edge) : Fin 100 := ⟨10*p.1.val+p.2.val,by have := p.1.isLt; have := p.2.isLt; omega⟩
def pair (i : Fin 100) : Edge := (⟨i.val/10,by have := i.isLt; omega⟩,⟨i.val%10,by omega⟩)
private theorem pair_slot : ∀ p : Edge, pair (slot p)=p := by decide +kernel

def code (G : Graph) : Nat := TwoDeepGraph.maskValue (fun i : Fin 100 => decide (pair i ∈ G))
@[irreducible] def fromCode (c : Nat) : Graph := Finset.univ.filter (fun p => c.testBit (slot p).val)

theorem from_code (G : Graph) : fromCode (code G)=G := by
  ext p
  simp only [fromCode,Finset.mem_filter,Finset.mem_univ,true_and,code,
    TwoDeepGraph.maskValue_testBit,pair_slot,decide_eq_true_eq]

@[irreducible] def graphs : Finset Graph := OneDeepGraph.family 9 (by decide)

def sortedCodes (family : Finset Graph) : List Nat := (family.image code).sort (· ≤ ·)
def keys : List Nat := sortedCodes graphs
@[irreducible] def keysArray : Array Nat := keys.toArray
theorem count : keys.length=2002 := by native_decide
@[noinline] def graphAt (i : Fin 2002) := fromCode (keysArray[i.val]?.getD 0)

private theorem sorted_codes_complete (family : Finset Graph) (G : Graph) (h : G ∈ family)
    (n : Nat) (hlen : (sortedCodes family).length = n) :
    ∃ i : Fin n, (sortedCodes family).toArray[i.val]? = some (code G) := by
  have image_mem : code G ∈ family.image code := Finset.mem_image_of_mem code h
  have member : code G ∈ sortedCodes family := (Finset.mem_sort (· ≤ ·)).mpr image_mem
  obtain ⟨k, hk, eqv⟩ := List.mem_iff_getElem.mp member
  have hit : (sortedCodes family).toArray[k]? = some (code G) :=
    (List.getElem?_toArray (xs := sortedCodes family) (i := k)).trans
      ((List.getElem?_eq_getElem hk).trans (congrArg some eqv))
  exact ⟨⟨k, hk.trans_eq hlen⟩, hit⟩

theorem original {G : Graph} (h : G ∈ graphs) : ∃ i,graphAt i=G := by
  obtain ⟨i, hi⟩ := sorted_codes_complete graphs G h 2002 count
  have hit : keysArray[i.val]? = some (code G) := by
    unfold keysArray keys
    exact hi
  have read : (keysArray[i.val]?.getD 0) = code G := by
    rw [hit, Option.getD_some]
  exact ⟨i, (congrArg fromCode read).trans (from_code G)⟩

structure Table where
  full : Nat
  low : Nat
  columns : Array Nat
  deriving DecidableEq, Repr

def Table.edge (t : Table) (p : Edge) := t.columns[(slot p).val]?.getD 0
def Table.Valid (t : Table) (i : Fin 2002) : Prop :=
  t.full.testBit i.val=true ∧
  t.low.testBit i.val=decide ((OneDeepGraph.neighbors (graphAt i)).card<7) ∧
  ∀ p : Edge,(t.edge p).testBit i.val=decide (p∈graphAt i)
opaque Table.validDecision (t : Table) (i : Fin 2002) : Decidable (t.Valid i) := by
  unfold Table.Valid
  infer_instance

instance (t : Table) (i : Fin 2002) : Decidable (t.Valid i) :=
  t.validDecision i

def Table.check (t : Table) (i : Fin 2002) : Bool :=
  @decide (t.Valid i) (t.validDecision i)

def blocked (w : Word) (p : Edge) : Bool :=
  if ha : p.1.val<9 then
    if hb : p.2.val<9 then decide (¬Allowed w ⟨p.1.val,ha⟩ ⟨p.2.val,hb⟩) else false
  else false
def Table.forbidden (t : Table) (w : Word) :=
  FiniteBitset.union (((List.finRange 100).filter fun j => blocked w (pair j)).map (fun j => t.edge (pair j)))
def Table.weakDegree (t : Table) (w : Word) :=
  if Function.Injective (support w) then t.low else 0
def Table.rule (t : Table) (s : Clause) :=
  (s.need.map t.edge).foldr (· &&& ·) t.full
def Table.paid (t : Table) (w : Word) :=
  FiniteBitset.union ((domains w).map (fun j => t.rule (clauses j)))
def Table.gate (t : Table) (w : Word) : Bool :=
  decide ((t.forbidden w ||| t.weakDegree w ||| t.paid w) &&& t.full=t.full)

private theorem no_blocked {w : Word} {G : Graph} (hv : admissible w G=true)
    {p : Edge} (he : p ∈ G) : blocked w p=false := by
  have hallowed := of_decide_eq_true
    ((Finset.checkAll_eq_true _ _).mp (Bool.and_eq_true_iff.mp hv).2 p he)
  by_cases ha : p.1.val<9
  · by_cases hb : p.2.val<9
    · simp [blocked,ha,hb,hallowed ha hb]
    · simp [blocked,ha,hb]
  · simp [blocked,ha]

private theorem meet_bit {i full : Nat} (xs : List Nat) (h : full.testBit i=true) :
    (xs.foldr (· &&& ·) full).testBit i=true ↔ ∀ m∈xs,m.testBit i=true := by
  induction xs with
  | nil => simp [h]
  | cons a xs ih =>
    simp only [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true,ih]
    simp

theorem complete (t : Table) (rows : ∀ i,t.check i=true) (words : ∀ w,t.gate w=true)
    (keys_match : ∀ w, ∀ j∈domains w, (clauses j).word=w)
    (w : Word) (G : Graph) (hG : G ∈ graphs) (hv : admissible w G=true) :
    ∃ j : Fin 7417,j∈domains w ∧ (clauses j).word=w ∧ (clauses j).supported G=true := by
  obtain ⟨i,hi⟩ := original (G := G) hG
  have valid : t.Valid i := @of_decide_eq_true (t.Valid i) (t.validDecision i) (rows i)
  have edge (p : Edge) : (t.edge p).testBit i.val=decide (p∈G) := by simpa only [hi] using valid.2.2 p
  have hw := words w
  unfold Table.gate at hw
  have covered := of_decide_eq_true hw
  have eqv := congrArg (fun n : Nat => n.testBit i.val) covered
  simp only [Nat.testBit_and,Nat.testBit_or,valid.1,Bool.and_true] at eqv
  rcases Bool.or_eq_true_iff.mp eqv with hb|hp
  · rcases Bool.or_eq_true_iff.mp hb with forbidden|degree
    · obtain ⟨v,vm,vb⟩ := (FiniteBitset.mem_union _ _).mp forbidden
      obtain ⟨j,jm,rfl⟩ := List.mem_map.mp vm
      have present : pair j∈G := of_decide_eq_true ((edge (pair j)).symm.trans vb)
      have reject := (List.mem_filter.mp jm).2
      rw [no_blocked hv present] at reject
      exact False.elim (Bool.noConfusion reject)
    · by_cases inj : Function.Injective (support w)
      · have hg := (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1) inj
        have neg : (OneDeepGraph.neighbors G).card<7 := of_decide_eq_true
          (by simpa only [Table.weakDegree,ite_eq_left inj,valid.2.1,hi] using degree)
        omega
      · simp [Table.weakDegree,inj] at degree
  · obtain ⟨v,vm,vb⟩ := (FiniteBitset.mem_union _ _).mp hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp vm
    refine ⟨j,hj,keys_match w j hj,List.all_eq_true.mpr ?_⟩
    intro p he
    rw [← edge p]
    exact (meet_bit _ valid.1).mp vb _ (List.mem_map.mpr ⟨p,he,rfl⟩)

/-! ## Soundness bridge to `NativeKernel.b16MaskCheck` -/

private theorem slot_pair : ∀ j : Fin 100, slot (pair j) = j := by decide +kernel

private theorem mem_fromCode (c : Nat) (p : Edge) :
    p ∈ fromCode c ↔ c.testBit (slot p).val = true := by
  unfold fromCode
  simp

private theorem neighbors_fromCode_card (c : Nat) :
    (OneDeepGraph.neighbors (fromCode c)).card =
      (if c.testBit 9 then 1 else 0) +
      (if c.testBit 19 then 1 else 0) +
      (if c.testBit 29 then 1 else 0) +
      (if c.testBit 39 then 1 else 0) +
      (if c.testBit 49 then 1 else 0) +
      (if c.testBit 59 then 1 else 0) +
      (if c.testBit 69 then 1 else 0) +
      (if c.testBit 79 then 1 else 0) +
      (if c.testBit 89 then 1 else 0) := by
  rw [OneDeepGraph.neighbors, Finset.card_filter]
  have hmem (j : Fin 9) :
      (OneDeepCentralGenerator.shellLabel j, OneDeepCentralGenerator.deepLabel 9) ∈ fromCode c ↔
        c.testBit (slot (OneDeepCentralGenerator.shellLabel j, OneDeepCentralGenerator.deepLabel 9)).val = true :=
    mem_fromCode c _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.reduceSucc, hmem]
  have hslots :
      (slot (OneDeepCentralGenerator.shellLabel (0 : Fin 9), OneDeepCentralGenerator.deepLabel 9)).val = 9 ∧
      (slot (OneDeepCentralGenerator.shellLabel (1 : Fin 9), OneDeepCentralGenerator.deepLabel 9)).val = 19 ∧
      (slot (OneDeepCentralGenerator.shellLabel (2 : Fin 9), OneDeepCentralGenerator.deepLabel 9)).val = 29 ∧
      (slot (OneDeepCentralGenerator.shellLabel (3 : Fin 9), OneDeepCentralGenerator.deepLabel 9)).val = 39 ∧
      (slot (OneDeepCentralGenerator.shellLabel (4 : Fin 9), OneDeepCentralGenerator.deepLabel 9)).val = 49 ∧
      (slot (OneDeepCentralGenerator.shellLabel (5 : Fin 9), OneDeepCentralGenerator.deepLabel 9)).val = 59 ∧
      (slot (OneDeepCentralGenerator.shellLabel (6 : Fin 9), OneDeepCentralGenerator.deepLabel 9)).val = 69 ∧
      (slot (OneDeepCentralGenerator.shellLabel (7 : Fin 9), OneDeepCentralGenerator.deepLabel 9)).val = 79 ∧
      (slot (OneDeepCentralGenerator.shellLabel (8 : Fin 9), OneDeepCentralGenerator.deepLabel 9)).val = 89 := by
    decide
  simp only [hslots]
  omega

private theorem b16MaskCheckAux_iff (t : Table) (c : Nat) (i : Fin 2002) (s : Nat) :
    NativeKernel.b16MaskCheckAux t.columns c i.val s = true ↔
      ∀ j : Fin 100, s ≤ j.val →
        (t.columns[j.val]?.getD 0).testBit i.val = c.testBit j.val := by
  unfold NativeKernel.b16MaskCheckAux
  split
  · rename_i hs
    have ih := b16MaskCheckAux_iff t c i (s + 1)
    split
    · rename_i hcond
      rw [ih]
      have heq : (t.columns[s]?.getD 0).testBit i.val = c.testBit s := beq_iff_eq.mp hcond
      constructor
      · intro hrest j hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact heq
        · exact hrest j hgt
      · intro hall j hgt
        exact hall j (by omega)
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (beq_iff_eq.mpr (hall ⟨s, hs⟩ le_rfl))
  · rename_i hs
    simp only [true_iff]
    intro j hle
    omega
termination_by 100 - s

@[no_expose, noinline] def Table.checkFast (t : Table) (i : Fin 2002) : Bool :=
  NativeKernel.b16MaskCheck t.full t.low t.columns (keysArray[i.val]?.getD 0) i.val

theorem Table.checkFast_eq (t : Table) (i : Fin 2002) :
    t.checkFast i = t.check i := by
  rw [Bool.eq_iff_iff]
  unfold Table.checkFast Table.check
  rw [@decide_eq_true_eq (t.Valid i) (t.validDecision i)]
  unfold NativeKernel.b16MaskCheck Table.Valid graphAt
  generalize hc : keysArray[i.val]?.getD 0 = c
  rw [neighbors_fromCode_card c]
  cases hfull : t.full.testBit i.val with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hlow : t.low.testBit i.val = decide (
        ((if c.testBit 9 then 1 else 0) + (if c.testBit 19 then 1 else 0) +
         (if c.testBit 29 then 1 else 0) + (if c.testBit 39 then 1 else 0) +
         (if c.testBit 49 then 1 else 0) + (if c.testBit 59 then 1 else 0) +
         (if c.testBit 69 then 1 else 0) + (if c.testBit 79 then 1 else 0) +
         (if c.testBit 89 then 1 else 0)) < 7)
    · simp only [hlow, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and,
        b16MaskCheckAux_iff]
      constructor
      · intro h p
        have hp := h (slot p) (Nat.zero_le _)
        rw [Table.edge, hp]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_fromCode]
      · intro h j _
        have hp := h (pair j)
        rw [Table.edge, slot_pair j] at hp
        rw [hp, Bool.eq_iff_iff, decide_eq_true_eq, mem_fromCode, slot_pair j]
    · have hne : (t.low.testBit i.val != decide (
          ((if c.testBit 9 then 1 else 0) + (if c.testBit 19 then 1 else 0) +
           (if c.testBit 29 then 1 else 0) + (if c.testBit 39 then 1 else 0) +
           (if c.testBit 49 then 1 else 0) + (if c.testBit 59 then 1 else 0) +
           (if c.testBit 69 then 1 else 0) + (if c.testBit 79 then 1 else 0) +
           (if c.testBit 89 then 1 else 0)) < 7)) = true := bne_iff_ne.mpr hlow
      simp [hne, hlow]

@[csimp] theorem Table.check_csimp : @Table.check = @Table.checkFast := by
  funext t i
  exact (Table.checkFast_eq t i).symm

end DiskCovering.N27.Classification.B16OneDeepMasks
