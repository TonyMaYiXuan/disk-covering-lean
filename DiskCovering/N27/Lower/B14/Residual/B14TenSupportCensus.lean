module

public import DiskCovering.N27.Lower.B14.Residual.B14TenTargets
meta import DiskCovering.N27.Lower.B14.Residual.B14TenTargets
public import DiskCovering.N27.Lower.B14.Residual.B14TenSources
meta import DiskCovering.N27.Lower.B14.Residual.B14TenSources
public import DiskCovering.N27.Lower.Residual.FramedSourceGraphMap
meta import DiskCovering.N27.Lower.Residual.FramedSourceGraphMap
public import DiskCovering.N27.Lower.Residual.BoundaryGraphRealization
meta import DiskCovering.N27.Lower.Residual.BoundaryGraphRealization
public import DiskCovering.N27.Lower.Residual.PhaseSupportDomain
meta import DiskCovering.N27.Lower.Residual.PhaseSupportDomain
public import DiskCovering.N27.Lower.Residual.SupportGapExtras
meta import DiskCovering.N27.Lower.Residual.SupportGapExtras

public import DiskCovering.N27.Lower.Residual.TenSupportCheck
meta import DiskCovering.N27.Lower.Residual.TenSupportCheck

@[expose] public section


/-! All short raw ten-shell support walks are represented by nine
base-five digits. The finite gate checks all 5^9 codes, all actual owner
origins, and the complete shared-label source map. No monotonicity is
part of the domain. -/
namespace DiskCovering.N27.Residual.B14TenSupportCensus
open B14TenRelabel Classification Classification.ShortPaths
open scoped BigOperators
set_option maxHeartbeats 0

def Valid (u : Support) : Prop :=
  8≤(SupportAccounting.used u).card ∧
    10≤(SupportAccounting.used u).card+(SupportAccounting.repeated u).card ∧
    (∀ j,cyclicSpan (u j) (u (nextShell j))≤2) ∧
    (∀ j,cyclicSpan (u j) (u (nextShell (nextShell j)))≤4)
instance (u : Support) : Decidable (Valid u) := by unfold Valid; infer_instance

def stepValue : Fin 5 → ℕ := ![0,1,2,12,13]
def stepNext (a : Fin 14) (d : Fin 5) : Fin 14 :=
  ⟨(a.val+stepValue d)%14,Nat.mod_lt _ (by decide)⟩
abbrev Walk := Fin 9 → Fin 5
abbrev Code := Fin 1953125
def support (base : Fin 14) (w : Walk) (j : Fin 10) : Fin 14 :=
  ⟨(base.val+∑ i : Fin 9,if i.val<j.val then stepValue (w i) else 0)%14,
    Nat.mod_lt _ (by decide)⟩
def decode (c : Code) (i : Fin 9) : Fin 5 :=
  ⟨(c.val/5^i.val)%5,Nat.mod_lt _ (by decide)⟩
def codeValue (w : Walk) : ℕ := ∑ i,(w i).val*5^i.val

private theorem codeValue_eq (w : Walk) : codeValue w =
    (w 0).val + 5 * (w 1).val + 25 * (w 2).val + 125 * (w 3).val +
    625 * (w 4).val + 3125 * (w 5).val + 15625 * (w 6).val +
    78125 * (w 7).val + 390625 * (w 8).val := by
  rw [codeValue, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  have hc :
      Fin.castSucc (0 : Fin 8) = (0 : Fin 9) ∧ Fin.castSucc (1 : Fin 8) = (1 : Fin 9) ∧
      Fin.castSucc (2 : Fin 8) = (2 : Fin 9) ∧ Fin.castSucc (3 : Fin 8) = (3 : Fin 9) ∧
      Fin.castSucc (4 : Fin 8) = (4 : Fin 9) ∧ Fin.castSucc (5 : Fin 8) = (5 : Fin 9) ∧
      Fin.castSucc (6 : Fin 8) = (6 : Fin 9) ∧ Fin.castSucc (7 : Fin 8) = (7 : Fin 9) ∧
      Fin.last 8 = (8 : Fin 9) := by decide
  have hv :
      (0 : Fin 9).val = 0 ∧ (1 : Fin 9).val = 1 ∧ (2 : Fin 9).val = 2 ∧
      (3 : Fin 9).val = 3 ∧ (4 : Fin 9).val = 4 ∧ (5 : Fin 9).val = 5 ∧
      (6 : Fin 9).val = 6 ∧ (7 : Fin 9).val = 7 ∧ (8 : Fin 9).val = 8 := by decide
  simp only [hc]
  simp only [hv]
  ring

theorem codeValue_lt (w : Walk) : codeValue w<1953125 := by
  have h0 := (w 0).isLt; have h1 := (w 1).isLt
  have h2 := (w 2).isLt; have h3 := (w 3).isLt
  have h4 := (w 4).isLt; have h5 := (w 5).isLt
  have h6 := (w 6).isLt; have h7 := (w 7).isLt
  have h8 := (w 8).isLt
  rw [codeValue_eq w]
  omega

def encode (w : Walk) : Code := ⟨codeValue w,codeValue_lt w⟩

theorem decode_encode (w : Walk) : decode (encode w)=w := by
  funext i
  apply Fin.ext
  have hcode := codeValue_eq w
  have hv :
      (0 : Fin 9).val = 0 ∧ (1 : Fin 9).val = 1 ∧ (2 : Fin 9).val = 2 ∧
      (3 : Fin 9).val = 3 ∧ (4 : Fin 9).val = 4 ∧ (5 : Fin 9).val = 5 ∧
      (6 : Fin 9).val = 6 ∧ (7 : Fin 9).val = 7 ∧ (8 : Fin 9).val = 8 := by decide
  rcases i with ⟨k, hk⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (⟨0, hk⟩ : Fin 9) = 0 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨1, hk⟩ : Fin 9) = 1 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨2, hk⟩ : Fin 9) = 2 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨3, hk⟩ : Fin 9) = 3 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨4, hk⟩ : Fin 9) = 4 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨5, hk⟩ : Fin 9) = 5 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨6, hk⟩ : Fin 9) = 6 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨7, hk⟩ : Fin 9) = 7 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨8, hk⟩ : Fin 9) = 8 from rfl]; simp [decode, encode, hcode]; omega

def supportCode (base : Fin 14) (c : Code) : Support := support base (decode c)

theorem step_complete : ∀ a b : Fin 14,cyclicSpan a b≤2 →
    ∃ d : Fin 5,stepNext a d=b := by native_decide
theorem support_zero (base : Fin 14) (w : Walk) : support base w 0=base := by
  apply Fin.ext
  simp [support,Nat.mod_eq_of_lt base.isLt]
theorem support_succ (base : Fin 14) (w : Walk) (i : Fin 9) :
    support base w i.succ=stepNext (support base w i.castSucc) (w i) := by
  apply Fin.ext
  have hsplit :
      (∑ j : Fin 9, if j.val < i.succ.val then stepValue (w j) else 0) =
        (∑ j : Fin 9, if j.val < i.castSucc.val then stepValue (w j) else 0) +
          stepValue (w i) := by
    have hfun :
        (fun j : Fin 9 => if j.val < i.succ.val then stepValue (w j) else 0) =
          fun j : Fin 9 =>
            (if j.val < i.castSucc.val then stepValue (w j) else 0) +
              (if j = i then stepValue (w i) else 0) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        by_cases hlt : j.val < i.val
        · simp [hj, hlt, show j.val < i.val + 1 by omega]
        · simp [hj, hlt, show ¬(j.val < i.val + 1) by omega]
    rw [hfun, Finset.sum_add_distrib]
    simp
  simp only [support, stepNext, hsplit, Nat.mod_add_mod, Nat.add_assoc]
theorem next_castSucc (i : Fin 9) : nextShell i.castSucc=i.succ := by fin_cases i <;> rfl

theorem exists_code (u : Support) (hu : Valid u) (hzero : u 0=0) :
    ∃ c : Code,supportCode 0 c=u := by
  classical
  have hs (i : Fin 9) : ∃ d : Fin 5,stepNext (u i.castSucc) d=u i.succ := by
    apply step_complete
    simpa only [next_castSucc] using hu.2.2.1 i.castSucc
  let w : Walk := fun i => (hs i).choose
  have hw (i : Fin 9) : stepNext (u i.castSucc) (w i)=u i.succ := (hs i).choose_spec
  have he : support 0 w=u := by
    funext j
    induction j using Fin.induction with
    | zero => rw [support_zero,hzero]
    | succ i ih => rw [support_succ,ih,hw]
  exact ⟨encode w,by simpa only [supportCode,decode_encode] using he⟩

theorem support_rebase (base : Fin 14) (w : Walk) :
    support base w=fun j => PhaseSupportGap.shift base (support 0 w j) := by
  funext j
  apply Fin.ext
  simp only [support,PhaseSupportGap.shift,Fin.val_zero,Nat.zero_add]
  omega
theorem unshift_span : ∀ base a b : Fin 14,
    cyclicSpan (PhaseSupportGap.unshift base a) (PhaseSupportGap.unshift base b)=cyclicSpan a b := by
  native_decide
theorem unshift_zero : ∀ base : Fin 14,PhaseSupportGap.unshift base base=0 := by decide +kernel
theorem shift_unshift : ∀ base i : Fin 14,
    PhaseSupportGap.shift base (PhaseSupportGap.unshift base i)=i := by native_decide
theorem unshift_twice : ∀ base r a : Fin 14,
    PhaseSupportGap.unshift r (PhaseSupportGap.unshift base a)=
      PhaseSupportGap.unshift (PhaseSupportGap.shift base r) a := by native_decide
def normalize (base : Fin 14) (u : Support) : Support := fun j => PhaseSupportGap.unshift base (u j)

theorem normalize_valid (base : Fin 14) (u : Support) (hu : Valid u) : Valid (normalize base u) := by
  let e : Fin 14 ≃ Fin 14 :=
    (PhaseSupportGap.rotation base).gapEquiv
      (Exact.CyclicAngleTransport.Data.check_sound (SupportGapExtras.rotation14_check base))
  have hc : (SupportAccounting.used (normalize base u)).card=(SupportAccounting.used u).card :=
    SupportAccounting.reindex_used_card u (Equiv.refl (Fin 10)) e.symm
  have hr : (SupportAccounting.repeated (normalize base u)).card=(SupportAccounting.repeated u).card :=
    SupportAccounting.reindex_repeated_card u (Equiv.refl (Fin 10)) e.symm
  refine ⟨by rw [hc]; exact hu.1,by rw [hc,hr]; exact hu.2.1,?_,?_⟩
  · intro j
    simpa only [normalize,unshift_span] using hu.2.2.1 j
  · intro j
    simpa only [normalize,unshift_span] using hu.2.2.2 j
theorem normalize_hits (base : Fin 14) (u : Support)
    (hu : PhaseSupportGap.HitsEvery 4 u) : PhaseSupportGap.HitsEvery 4 (normalize base u) := by
  intro r
  obtain ⟨j,hj⟩ := hu (PhaseSupportGap.shift base r)
  exact ⟨j,by simpa only [normalize,unshift_twice] using hj⟩

inductive Case where
  | invalid
  | source (id : Fin 659) (r : B14TenRelabel.Data)
      (center : Fin 24 → Fin 24) (image : Fin 10 → Fin 3 → Fin 24)
  | survivor (id : Fin 18) (r : B14TenRelabel.Data)
instance : Inhabited Case := ⟨.invalid⟩
def sourceMap (center : Fin 24 → Fin 24) (image : Fin 10 → Fin 3 → Fin 24) :
    SourceGraphMap.Map 24 where
  center := fun v => if h : v<24 then center ⟨v,h⟩ else 0
  image := fun f j => if h : f<10 then image ⟨f,h⟩ j else 0
def Case.transport (c : Case) (r : B14TenRelabel.Data) : Case :=
  match c with
  | .invalid => .invalid
  | .source id s center image => .source id (compose r s)
      (fun i => B14TenRelabel.center r (center i))
      (fun f j => B14TenRelabel.center r (image f j))
  | .survivor id s => .survivor id (compose r s)
def Case.check (c : Case) (u : Support) : Bool :=
  match c with
  | .invalid => false
  | .source id r center image => (sourceMap center image).check
      ((BoundaryGraphRealization.graph u).reframe (frame r)) (B14TenSources.data id)
  | .survivor id r => decide (Relabels r (B14TenTargets.support id) u)

/-- The directed owner and triangle pairs of the original boundary graph. -/
def graphPairs (u : Support) : List (Fin 24 × Fin 24) :=
  ((List.finRange 14).flatMap fun i =>
    let a := BoundaryGraph.ownerLabel (k := 10) i
    let d := BoundaryGraph.ownerLabel (k := 10) (finRotate 14 i)
    [(a,d), (d,a)]) ++
  ((List.finRange 10).flatMap fun j =>
    let corner := BoundaryGraph.corner u j
    (List.finRange 3).flatMap fun i => (List.finRange 3).map fun k => (corner i, corner k))

def addGraphPair (rows : Vector Nat 24) (pair : Fin 24 × Fin 24) : Vector Nat 24 :=
  let (a, d) := pair
  rows.set a.val (rows[a.val] ||| 2 ^ d.val) a.isLt

private theorem graphPairs_bit (pairs : List (Fin 24 × Fin 24)) (rows : Vector Nat 24)
    (a d : Fin 24) :
    ((pairs.foldl addGraphPair rows)[a.val]).testBit d.val = true ↔
      rows[a.val].testBit d.val = true ∨ (a,d) ∈ pairs := by
  induction pairs generalizing rows with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨i, j⟩ := pair
    rw [List.foldl_cons, ih, addGraphPair, Vector.getElem_set]
    by_cases h : i = a
    · subst i
      simp [Nat.testBit_or, Nat.testBit_two_pow, Fin.ext_iff, or_assoc]
      grind
    · have hv : i.val ≠ a.val := fun eq => h (Fin.ext eq)
      simp [hv, Ne.symm h]

def graphFast (u : Support) : SourceGraphMap.Graph 14 24 :=
  let rows := (graphPairs u).foldl addGraphPair (Vector.replicate 24 0)
  { BoundaryGraphRealization.graph u with
    adjacency := fun a d => decide (a ≠ d) && rows[a.val].testBit d.val }

private theorem graphFast_eq (u : Support) : graphFast u = BoundaryGraphRealization.graph u := by
  have h (a d : Fin 24) : (graphFast u).adjacency a d =
      (BoundaryGraphRealization.graph u).adjacency a d := by
    apply Bool.eq_iff_iff.mpr
    simp only [graphFast, Bool.and_eq_true, decide_eq_true_eq, graphPairs_bit,
      Vector.getElem_replicate, Nat.zero_testBit, Bool.false_eq_true, false_or,
      BoundaryGraphRealization.graph, BoundaryGraph.edge_iff]
    simp [graphPairs, eq_comm]
  exact congrArg (fun adjacent => { BoundaryGraphRealization.graph u with adjacency := adjacent })
    (funext fun a => funext (h a))

/-- Compute the original required source arms before transporting their labels. -/
def requiredRods (d : DiskCovering.N27.Residual.Data) : List (Hub × ℕ) :=
  (List.finRange d.geometry.rods.length).filterMap fun e =>
    if d.Required e then some (d.geometry.rods.get e) else none

def checkRod (m : SourceGraphMap.Map 24) (g : SourceGraphMap.Graph 14 24) : Hub × ℕ → Bool
  | (.anchor i, v) =>
    if h : i < 14 then
      let j : Fin 14 := ⟨i,h⟩
      decide (m.center v = g.owner j 0 ∨ m.center v = g.owner j 1)
    else false
  | (.face f, v) => decide (
    (∃ j : Fin 3, m.center v = m.image f j) ∧ ∀ i j, g.Related (m.image f i) (m.image f j))

private theorem checkRod_eq (m : SourceGraphMap.Map 24) (g : SourceGraphMap.Graph 14 24)
    (rod : Hub × ℕ) : checkRod m g rod = true ↔
    match rod with
    | (.anchor i, v) => ∃ j : Fin 14, i = j.val ∧ (m.center v = g.owner j 0 ∨ m.center v = g.owner j 1)
    | (.face f, v) => (∃ j : Fin 3, m.center v = m.image f j) ∧
        ∀ i j, g.Related (m.image f i) (m.image f j) := by
  obtain ⟨hub,v⟩ := rod
  cases hub with
  | anchor i =>
    simp only [checkRod]
    split
    · rename_i hi
      rw [decide_eq_true_eq]
      constructor
      · exact fun h => ⟨⟨i,hi⟩,rfl,h⟩
      · rintro ⟨j,hj,h⟩
        have eq : j = ⟨i,hi⟩ := Fin.ext hj.symm
        simpa only [eq] using h
    · rename_i hi
      constructor
      · intro h
        contradiction
      · rintro ⟨j,hj,_⟩
        exact (hi (hj.symm ▸ j.isLt)).elim
  | face f => exact Iff.of_eq decide_eq_true_eq

private theorem checkRods_eq (m : SourceGraphMap.Map 24) (g : SourceGraphMap.Graph 14 24)
    (d : DiskCovering.N27.Residual.Data) :
    (requiredRods d).all (checkRod m g) = decide (m.Valid g d) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [List.all_eq_true, checkRod_eq, SourceGraphMap.Map.Valid]
  constructor
  · intro h e he
    exact h _ (List.mem_filterMap.mpr ⟨e,List.mem_finRange _,by simp [he]⟩)
  · intro h rod hm
    obtain ⟨e,_,he⟩ := List.mem_filterMap.mp hm
    split at he
    · rename_i hr
      have same := Option.some.inj he
      rw [← same]
      exact h e hr
    · contradiction

def sources :=
  Vector.ofFn fun i : Fin 659 =>
    let data := B14TenSources.data i
    (requiredRods data, data.check)

def Case.checkFast (c : Case) (u : Support) : Bool :=
  match c with
  | .invalid => false
  | .source id r center image =>
    let (rods, checked) := sources[id.val]
    checked && rods.all (checkRod (sourceMap center image) ((graphFast u).reframe (frame r)))
  | .survivor id r => decide (Relabels r (B14TenTargets.support id) u)

@[csimp] theorem Case.check_eq_fast : Case.check = Case.checkFast := by
  funext c u
  cases c <;> simp [Case.check, Case.checkFast, sources, graphFast_eq, checkRods_eq, SourceGraphMap.Map.check]

structure Table where
  cases : Array Case
  codes : Array ℕ
  orbits : Array ℕ
namespace Table
def formatCheck (t : Table) : Bool :=
  decide (t.cases.size=243 ∧ t.codes.size=t.orbits.size) &&
  t.codes.all (fun n => decide (n<1953125)) &&
  t.orbits.all (fun n => decide (n<243*560)) &&
  (List.range (t.codes.size-1)).all (fun i => decide (t.codes[i]!<t.codes[i+1]!))
def search (t : Table) (code : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,lo,_ => lo
  | fuel+1,lo,hi =>
    if lo<hi then
      let mid := (lo+hi)/2
      if t.codes[mid]!<code then t.search code fuel (mid+1) hi
      else t.search code fuel lo mid
    else lo
def entry (t : Table) (code : Code) (base : Fin 14) : Case :=
  let row := t.search code.val 20 0 t.codes.size
  if hrow : row<t.orbits.size then
    let packed := t.orbits[row]
    if hp : packed<243*560 then
      let r : B14TenRelabel.Data := {
        ownerReverse := decide ((packed/280)%2=1)
        ownerBase := ⟨(packed/20)%14,Nat.mod_lt _ (by decide)⟩
        shellReverse := decide ((packed/10)%2=1)
        shellBase := ⟨packed%10,Nat.mod_lt _ (by decide)⟩ }
      (t.cases[packed/560]!).transport (rebase r base)
    else .invalid
  else .invalid
def join (part : Fin 125) (offset : Fin 15625) : Code :=
  ⟨part.val*15625+offset.val,by have hp:=part.isLt; have ho:=offset.isLt; omega⟩
def BlockPass (t : Table) (part : Fin 125) : Prop :=
  ∀ offset : Fin 15625, Valid (supportCode 0 (join part offset)) →
    PhaseSupportGap.HitsEvery 4 (supportCode 0 (join part offset)) →
    ∀ base : Fin 14,(t.entry (join part offset) base).check (supportCode base (join part offset))=true

opaque blockDecision (t : Table) (part : Fin 125) : Decidable (BlockPass t part) := by
  unfold BlockPass
  infer_instance

def blockCheck (t : Table) (part : Fin 125) : Bool :=
  @decide (BlockPass t part) (blockDecision t part)

def validFast (u : Support) : Bool :=
  (List.finRange 10).all (fun j => decide (cyclicSpan (u j) (u (nextShell j)) ≤ 2) &&
    decide (cyclicSpan (u j) (u (nextShell (nextShell j))) ≤ 4)) &&
  let (used, repeated) := TenSupportCheck.counts u
  decide (8 ≤ used ∧ 10 ≤ used + repeated)

private theorem validFast_eq (u : Support) : validFast u = decide (Valid u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [validFast, Valid, TenSupportCheck.counts_eq, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor
  · intro ⟨h, hb⟩
    exact ⟨hb.1, hb.2, fun j => (h j).1, fun j => (h j).2⟩
  · exact fun h => ⟨fun j => ⟨h.2.2.1 j, h.2.2.2 j⟩, h.1, h.2.1⟩

/-- Enumerate the original bounded codes with a materialized support word per code. -/
def blockCheckFast (t : Table) (part : Fin 125) : Bool :=
  (List.finRange 15625).all fun offset =>
    let code := join part offset
    let zero := TenSupportCheck.walk stepNext 0 (decode code)
    !(validFast zero.get && decide (PhaseSupportGap.HitsEvery 4 zero.get)) ||
      (List.finRange 14).all fun base =>
        let shifted (base : Fin 14) : Support := fun j => PhaseSupportGap.shift base (zero.get j)
        (t.entry code base).check (shifted base) 

@[csimp] theorem blockCheck_eq_fast : blockCheck = blockCheckFast := by
  funext t part
  have hw (code : Code) : (TenSupportCheck.walk stepNext 0 (decode code)).get =
      supportCode 0 code :=
    TenSupportCheck.walk_eq _ _ _ _ (support_zero _ _) (support_succ _ _)
  have hs (base : Fin 14) (code : Code) : (fun j =>
      PhaseSupportGap.shift base (supportCode 0 code j)) = supportCode base code :=
    (support_rebase base (decode code)).symm
  apply Bool.eq_iff_iff.mpr
  rw [blockCheck, @decide_eq_true_eq (BlockPass t part) (blockDecision t part)]
  simp only [blockCheckFast, BlockPass, hw, hs, validFast_eq,
    List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · intro h off
    by_cases hv : Valid (supportCode 0 (join part off))
    · by_cases hh : PhaseSupportGap.HitsEvery 4 (supportCode 0 (join part off))
      · exact Or.inr (h off hv hh)
      · exact Or.inl (Or.inr hh)
    · exact Or.inl (Or.inl hv)
  · intro h off hv hh
    exact (h off).resolve_left (fun bad => bad.elim (fun f => f hv) (fun f => f hh))

theorem complete (t : Table) (h : ∀ part,t.blockCheck part=true)
    (code : Code) (hv : Valid (supportCode 0 code))
    (hh : PhaseSupportGap.HitsEvery 4 (supportCode 0 code)) (base : Fin 14) :
    (t.entry code base).check (supportCode base code)=true := by
  let part : Fin 125 := ⟨code.val/15625,by have hc:=code.isLt; omega⟩
  let offset : Fin 15625 := ⟨code.val%15625,Nat.mod_lt _ (by decide)⟩
  have he : join part offset=code := by
    apply Fin.ext
    dsimp [join,part,offset]
    omega
  have hp := @of_decide_eq_true (BlockPass t part) (blockDecision t part) (h part)
  unfold BlockPass at hp
  simpa only [he] using hp offset (by simpa only [he] using hv)
    (by simpa only [he] using hh) base
end Table
end DiskCovering.N27.Residual.B14TenSupportCensus
