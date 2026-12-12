module

public import DiskCovering.N27.Lower.B15.Elimination.TenTargets
meta import DiskCovering.N27.Lower.B15.Elimination.TenTargets
public import DiskCovering.N27.Lower.B15.K10.SupportHistograms
meta import DiskCovering.N27.Lower.B15.K10.SupportHistograms
public import DiskCovering.N27.Lower.Residual.MixedSupportOrder
meta import DiskCovering.N27.Lower.Residual.MixedSupportOrder
public import DiskCovering.N27.Lower.Residual.SupportGapExtras
meta import DiskCovering.N27.Lower.Residual.SupportGapExtras

public import DiskCovering.N27.Lower.Residual.TenSupportCheck
meta import DiskCovering.N27.Lower.Residual.TenSupportCheck

@[expose] public section


/-! Complete raw short-walk census for the B15 ten-shell word.
The actual cyclic order is a proved geometric input, not an assumption
about the finite catalogue. Every one of the 7^9 raw codes is checked in
every physical owner origin. The returned shell edge and owner maps are
one global transport used unchanged by all later annular and central faces.
-/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenSupportCensus
open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Classification.ShortPaths DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def Valid (u : Support) : Prop :=
  DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles.scalarAdmissible 15 (DiskCovering.N27.Lower.Classification.SupportAccounting.used u).card
      (DiskCovering.N27.Lower.Classification.SupportAccounting.repeated u).card=true ∧
    (∀ j,cyclicSpan (u j) (u (nextShell j))≤3) ∧
    (∀ j,cyclicSpan (u j) (u (nextShell (nextShell j)))≤5)
instance (u : Support) : Decidable (Valid u) := by unfold Valid;infer_instance

def stepValue : Fin 7 → ℕ := ![0,1,2,3,12,13,14]
def stepNext (a : Fin 15) (d : Fin 7) : Fin 15 :=
  ⟨(a.val+stepValue d)%15,Nat.mod_lt _ (by decide)⟩
abbrev Walk := Fin 9 → Fin 7
abbrev Code := Fin 40353607
def support (base : Fin 15) (w : Walk) (j : Fin 10) : Fin 15 :=
  ⟨(base.val+∑ i : Fin 9,if i.val<j.val then stepValue (w i) else 0)%15,
    Nat.mod_lt _ (by decide)⟩
def decode (c : Code) (i : Fin 9) : Fin 7 :=
  ⟨(c.val/7^i.val)%7,Nat.mod_lt _ (by decide)⟩
def codeValue (w : Walk) : ℕ := ∑ i,(w i).val*7^i.val

private theorem codeValue_eq (w : Walk) : codeValue w =
    (w 0).val + 7 * (w 1).val + 49 * (w 2).val + 343 * (w 3).val +
    2401 * (w 4).val + 16807 * (w 5).val + 117649 * (w 6).val +
    823543 * (w 7).val + 5764801 * (w 8).val := by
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

theorem codeValue_lt (w : Walk) : codeValue w<40353607 := by
  have h0 := (w 0).isLt;have h1 := (w 1).isLt
  have h2 := (w 2).isLt;have h3 := (w 3).isLt
  have h4 := (w 4).isLt;have h5 := (w 5).isLt
  have h6 := (w 6).isLt;have h7 := (w 7).isLt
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

def supportCode (base : Fin 15) (c : Code) : Support := support base (decode c)

theorem step_complete : ∀ a b : Fin 15,cyclicSpan a b≤3 →
    ∃ d : Fin 7,stepNext a d=b := by native_decide
theorem support_zero (base : Fin 15) (w : Walk) : support base w 0=base := by
  apply Fin.ext
  simp [support,Nat.mod_eq_of_lt base.isLt]
theorem support_succ (base : Fin 15) (w : Walk) (i : Fin 9) :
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
  have hs (i : Fin 9) : ∃ d : Fin 7,stepNext (u i.castSucc) d=u i.succ := by
    apply step_complete
    simpa only [next_castSucc] using hu.2.1 i.castSucc
  let w : Walk := fun i => (hs i).choose
  have hw (i : Fin 9) : stepNext (u i.castSucc) (w i)=u i.succ := (hs i).choose_spec
  have he : support 0 w=u := by
    funext j
    induction j using Fin.induction with
    | zero => rw [support_zero,hzero]
    | succ i ih => rw [support_succ,ih,hw]
  exact ⟨encode w,by simpa only [supportCode,decode_encode] using he⟩

theorem support_rebase (base : Fin 15) (w : Walk) :
    support base w=fun j => DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (support 0 w j) := by
  funext j
  apply Fin.ext
  simp only [support,DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift,Fin.val_zero,Nat.zero_add]
  omega
theorem unshift_span : ∀ base a b : Fin 15,
    cyclicSpan (DiskCovering.N27.Lower.Residual.PhaseSupportGap.unshift base a) (DiskCovering.N27.Lower.Residual.PhaseSupportGap.unshift base b)=cyclicSpan a b := by native_decide
theorem unshift_zero : ∀ base : Fin 15,DiskCovering.N27.Lower.Residual.PhaseSupportGap.unshift base base=0 := by native_decide
theorem shift_unshift : ∀ base i : Fin 15,
    DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (DiskCovering.N27.Lower.Residual.PhaseSupportGap.unshift base i)=i := by native_decide
def normalize (base : Fin 15) (u : Support) : Support := fun j => DiskCovering.N27.Lower.Residual.PhaseSupportGap.unshift base (u j)

theorem normalize_valid (base : Fin 15) (u : Support) (hu : Valid u) : Valid (normalize base u) := by
  let e : Fin 15 ≃ Fin 15 := (DiskCovering.N27.Lower.Residual.PhaseSupportGap.rotation base).gapEquiv
    (DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound (DiskCovering.N27.Lower.Residual.SupportGapExtras.rotation15_check base))
  have hc : (DiskCovering.N27.Lower.Classification.SupportAccounting.used (normalize base u)).card=(DiskCovering.N27.Lower.Classification.SupportAccounting.used u).card :=
    DiskCovering.N27.Lower.Classification.SupportAccounting.reindex_used_card u (Equiv.refl (Fin 10)) e.symm
  have hr : (DiskCovering.N27.Lower.Classification.SupportAccounting.repeated (normalize base u)).card=(DiskCovering.N27.Lower.Classification.SupportAccounting.repeated u).card :=
    DiskCovering.N27.Lower.Classification.SupportAccounting.reindex_repeated_card u (Equiv.refl (Fin 10)) e.symm
  refine ⟨?_,?_,?_⟩
  · rw [hc,hr];exact hu.1
  · intro j;simpa only [normalize,unshift_span] using hu.2.1 j
  · intro j;simpa only [normalize,unshift_span] using hu.2.2 j

structure Table where
  codes : Array ℕ
  orbits : Array ℕ
namespace Table
def formatCheck (t : Table) : Bool :=
  decide (t.codes.size=116144 ∧ t.codes.size=t.orbits.size) &&
    t.codes.all (fun n => decide (n<40353607)) &&
    t.orbits.all (fun n => decide (n<2967*600)) &&
    (List.range (t.codes.size-1)).all (fun i => decide (t.codes[i]!<t.codes[i+1]!))
def search (t : Table) (code : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,lo,_ => lo
  | fuel+1,lo,hi =>
    if lo<hi then
      let mid := (lo+hi)/2
      if t.codes[mid]!<code then t.search code fuel (mid+1) hi
      else t.search code fuel lo mid
    else lo
def entry (t : Table) (code : Code) (base : Fin 15) : Fin 2967 × DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.Data :=
  let row := t.search code.val 20 0 t.codes.size
  if hrow : row<t.orbits.size then
    let packed := t.orbits[row]
    if hp : packed<2967*600 then
      let r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.Data := {
        ownerReverse := decide ((packed/300)%2=1)
        ownerBase := ⟨(packed/20)%15,Nat.mod_lt _ (by decide)⟩
        shellReverse := decide ((packed/10)%2=1)
        shellBase := ⟨packed%10,Nat.mod_lt _ (by decide)⟩ }
      (⟨packed/600,by omega⟩,rebase r base)
    else (0,⟨false,base,false,0⟩)
  else (0,⟨false,base,false,0⟩)
def join (part : Fin 2401) (offset : Fin 16807) : Code :=
  ⟨part.val*16807+offset.val,by have hp:=part.isLt;have ho:=offset.isLt;omega⟩
def BlockPass (t : Table) (part : Fin 2401) : Prop :=
  ∀ offset : Fin 16807,Valid (supportCode 0 (join part offset)) →
    ∀ base : Fin 15,DiskCovering.N27.Lower.Residual.MixedSupportOrder.CyclicOrdered (supportCode base (join part offset)) →
      Relabels (t.entry (join part offset) base).2
        (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets.support (t.entry (join part offset) base).1)
        (supportCode base (join part offset))

opaque blockDecision (t : Table) (part : Fin 2401) : Decidable (BlockPass t part) := by
  unfold BlockPass
  infer_instance

def blockCheck (t : Table) (part : Fin 2401) : Bool :=
  @decide (BlockPass t part) (blockDecision t part)

def budget : Vector (Vector Bool 16) 16 :=
  Vector.ofFn fun k => Vector.ofFn fun m =>
    DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles.scalarAdmissible 15 k.val m.val

def supportCount (s : Finset (Fin 15)) : Fin 16 :=
  ⟨s.card, Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ s)⟩

def lookupBudget (k m : Fin 16) : Bool :=
  let row : Vector Bool 16 := budget[k.val]'k.isLt
  row[m.val]'m.isLt

def censusBudget (u : Support) : Bool :=
  lookupBudget (supportCount (DiskCovering.N27.Lower.Classification.SupportAccounting.used u)) (supportCount (DiskCovering.N27.Lower.Classification.SupportAccounting.repeated u))

private theorem budget_eq (u : Support) :
    censusBudget u = DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles.scalarAdmissible 15 (DiskCovering.N27.Lower.Classification.SupportAccounting.used u).card
        (DiskCovering.N27.Lower.Classification.SupportAccounting.repeated u).card := by
  simp only [censusBudget, lookupBudget, budget, Vector.getElem_ofFn, supportCount]

def validFast (u : Support) : Bool :=
  (List.finRange 10).all (fun j => decide (cyclicSpan (u j) (u (nextShell j)) ≤ 3) &&
    decide (cyclicSpan (u j) (u (nextShell (nextShell j))) ≤ 5)) &&
  censusBudget u

private theorem validFast_eq (u : Support) : validFast u = decide (Valid u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [validFast, Valid, budget_eq, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor
  · intro ⟨h, hb⟩
    exact ⟨hb, fun j => (h j).1, fun j => (h j).2⟩
  · exact fun h => ⟨fun j => ⟨h.2.1 j, h.2.2 j⟩, h.1⟩

/-- Enumerate the original bounded codes with a materialized support word per code. -/
def blockCheckFast (t : Table) (part : Fin 2401) : Bool :=
  (List.finRange 16807).all fun offset =>
    let code := join part offset
    let zero := DiskCovering.N27.Lower.Residual.TenSupportCheck.walk stepNext 0 (decode code)
    !(validFast zero.get && DiskCovering.N27.Lower.Residual.TenSupportCheck.ordered zero.get) ||
      (List.finRange 15).all fun base =>
        let shifted (base : Fin 15) : Support := fun j => DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (zero.get j)
        let entry := t.entry code base
        decide (Relabels entry.2 (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets.support entry.1) (shifted base))

set_option maxHeartbeats 300000 in
@[csimp] theorem blockCheck_eq_fast : blockCheck = blockCheckFast := by
  funext t part
  have hw (code : Code) : (DiskCovering.N27.Lower.Residual.TenSupportCheck.walk stepNext 0 (decode code)).get =
      supportCode 0 code :=
    DiskCovering.N27.Lower.Residual.TenSupportCheck.walk_eq _ _ _ _ (support_zero _ _) (support_succ _ _)
  have hs (base : Fin 15) (code : Code) : (fun j =>
      DiskCovering.N27.Lower.Residual.PhaseSupportGap.shift base (supportCode 0 code j)) = supportCode base code :=
    (support_rebase base (decode code)).symm
  apply Bool.eq_iff_iff.mpr
  rw [blockCheck, @decide_eq_true_eq (BlockPass t part) (blockDecision t part)]
  simp only [blockCheckFast, BlockPass, hw, hs, validFast_eq, DiskCovering.N27.Lower.Residual.TenSupportCheck.ordered_eq,
    List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  have order (base : Fin 15) (c : Code) :
      DiskCovering.N27.Lower.Residual.MixedSupportOrder.CyclicOrdered (supportCode base c) ↔
        DiskCovering.N27.Lower.Residual.MixedSupportOrder.CyclicOrdered (supportCode 0 c) := by
    have h := Bool.eq_iff_iff.mp (DiskCovering.N27.Lower.Residual.TenSupportCheck.ordered_shift base (supportCode 0 c))
    simpa only [hs, DiskCovering.N27.Lower.Residual.TenSupportCheck.ordered_eq, decide_eq_true_eq] using h
  constructor
  · intro h off
    by_cases hv : Valid (supportCode 0 (join part off))
    · by_cases ho : DiskCovering.N27.Lower.Residual.MixedSupportOrder.CyclicOrdered (supportCode 0 (join part off))
      · exact Or.inr (fun base => decide_eq_true (h off hv base ((order base _).mpr ho)))
      · exact Or.inl (Or.inr ho)
    · exact Or.inl (Or.inl hv)
  · intro h off hv base ho
    exact of_decide_eq_true ((h off).resolve_left
      (fun hn => hn.elim (fun hv' => hv' hv) (fun ho' => ho' ((order base _).mp ho))) base)


theorem complete (t : Table) (h : ∀ part,t.blockCheck part=true)
    (code : Code) (hv : Valid (supportCode 0 code)) (base : Fin 15)
    (horder : DiskCovering.N27.Lower.Residual.MixedSupportOrder.CyclicOrdered (supportCode base code)) :
    Relabels (t.entry code base).2 (DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenTargets.support (t.entry code base).1)
      (supportCode base code) := by
  let part : Fin 2401 := ⟨code.val/16807,by have hc:=code.isLt;omega⟩
  let offset : Fin 16807 := ⟨code.val%16807,Nat.mod_lt _ (by decide)⟩
  have he : join part offset=code := by apply Fin.ext;dsimp [join,part,offset];omega
  have hp := @of_decide_eq_true (BlockPass t part) (blockDecision t part) (h part)
  unfold BlockPass at hp
  simpa only [he] using hp offset (by simpa only [he] using hv) base
    (by simpa only [he] using horder)
end Table
end DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenSupportCensus
