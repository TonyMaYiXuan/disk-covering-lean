module

public import DiskCovering.N27.Lower.B15.Elimination.SupportTargets
meta import DiskCovering.N27.Lower.B15.Elimination.SupportTargets
public import DiskCovering.N27.Lower.B15.Elimination.Ordinary.Compact.Sources
meta import DiskCovering.N27.Lower.B15.Elimination.Ordinary.Compact.Sources
public import DiskCovering.N27.Lower.Residual.FramedSourceGraphMap
meta import DiskCovering.N27.Lower.Residual.FramedSourceGraphMap
public import DiskCovering.N27.Lower.Residual.BoundaryGraphRealization
meta import DiskCovering.N27.Lower.Residual.BoundaryGraphRealization
public import DiskCovering.N27.Lower.Classification.SupportGap
meta import DiskCovering.N27.Lower.Classification.SupportGap
public import DiskCovering.N27.Lower.Classification.FifteenSupportPrice
meta import DiskCovering.N27.Lower.Classification.FifteenSupportPrice
public import DiskCovering.N27.Lower.NativeKernel
meta import DiskCovering.N27.Lower.NativeKernel

@[expose] public section


/-! The complete raw support domain is a base-seven code with eight
short steps. No cyclic monotonicity is imposed. Every accepted source is
checked on the target graph, after composing all physical relabelings.
The table lookup and orbit packing are computational conveniences only:
the final finite gate checks the actual target support for every code.
-/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel DiskCovering.N27.Lower.Classification Classification.ShortPaths
open scoped BigOperators

def Valid (u : Support) : Prop :=
  8≤(Classification.SupportAccounting.used u).card ∧
    (∀ j,cyclicSpan (u j) (u (nextShell j))≤3) ∧
    (∀ j,cyclicSpan (u j) (u (nextShell (nextShell j)))≤5)
instance (u : Support) : Decidable (Valid u) := by unfold Valid; infer_instance

def stepValue : Fin 7 → ℕ := ![0,1,2,3,12,13,14]
def stepNext (a : Fin 15) (d : Fin 7) : Fin 15 :=
  ⟨(a.val+stepValue d)%15,Nat.mod_lt _ (by decide)⟩
abbrev Walk := Fin 8 → Fin 7
abbrev Code := Fin 5764801

def support (base : Fin 15) (w : Walk) (j : Fin 9) : Fin 15 :=
  ⟨(base.val+∑ i : Fin 8,if i.val<j.val then stepValue (w i) else 0)%15,
    Nat.mod_lt _ (by decide)⟩
def decode (c : Code) (i : Fin 8) : Fin 7 :=
  ⟨(c.val/7^i.val)%7,Nat.mod_lt _ (by decide)⟩
def codeValue (w : Walk) : ℕ := ∑ i,(w i).val*7^i.val

private theorem codeValue_eq (w : Walk) : codeValue w =
    (w 0).val + 7 * (w 1).val + 49 * (w 2).val + 343 * (w 3).val +
    2401 * (w 4).val + 16807 * (w 5).val + 117649 * (w 6).val + 823543 * (w 7).val := by
  rw [codeValue, Fin.sum_univ_eight]
  have hv : (0 : Fin 8).val = 0 ∧ (1 : Fin 8).val = 1 ∧ (2 : Fin 8).val = 2 ∧
      (3 : Fin 8).val = 3 ∧ (4 : Fin 8).val = 4 ∧ (5 : Fin 8).val = 5 ∧
      (6 : Fin 8).val = 6 ∧ (7 : Fin 8).val = 7 := by decide
  simp only [hv]
  ring

theorem codeValue_lt (w : Walk) : codeValue w<5764801 := by
  have h0 := (w 0).isLt; have h1 := (w 1).isLt
  have h2 := (w 2).isLt; have h3 := (w 3).isLt
  have h4 := (w 4).isLt; have h5 := (w 5).isLt
  have h6 := (w 6).isLt; have h7 := (w 7).isLt
  rw [codeValue_eq w]
  omega

def encode (w : Walk) : Code := ⟨codeValue w,codeValue_lt w⟩

theorem decode_encode (w : Walk) : decode (encode w) = w := by
  funext i
  apply Fin.ext
  have hcode := codeValue_eq w
  have hv : (0 : Fin 8).val = 0 ∧ (1 : Fin 8).val = 1 ∧ (2 : Fin 8).val = 2 ∧
      (3 : Fin 8).val = 3 ∧ (4 : Fin 8).val = 4 ∧ (5 : Fin 8).val = 5 ∧
      (6 : Fin 8).val = 6 ∧ (7 : Fin 8).val = 7 := by decide
  rcases i with ⟨k, hk⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (⟨0, hk⟩ : Fin 8) = 0 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨1, hk⟩ : Fin 8) = 1 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨2, hk⟩ : Fin 8) = 2 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨3, hk⟩ : Fin 8) = 3 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨4, hk⟩ : Fin 8) = 4 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨5, hk⟩ : Fin 8) = 5 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨6, hk⟩ : Fin 8) = 6 from rfl]; simp [decode, encode, hcode]; omega
  · rw [show (⟨7, hk⟩ : Fin 8) = 7 from rfl]; simp [decode, encode, hcode]; omega

def supportCode (base : Fin 15) (c : Code) : Support := support base (decode c)

theorem step_complete : ∀ a b : Fin 15,cyclicSpan a b≤3 →
    ∃ d : Fin 7,stepNext a d=b := by native_decide
theorem support_zero (base : Fin 15) (w : Walk) : support base w 0=base := by
  apply Fin.ext
  simp [support,Nat.mod_eq_of_lt base.isLt]
theorem support_succ (base : Fin 15) (w : Walk) (i : Fin 8) :
    support base w i.succ=stepNext (support base w i.castSucc) (w i) := by
  apply Fin.ext
  have hsplit :
      (∑ j : Fin 8, if j.val < i.succ.val then stepValue (w j) else 0) =
        (∑ j : Fin 8, if j.val < i.castSucc.val then stepValue (w j) else 0) +
          stepValue (w i) := by
    have hfun :
        (fun j : Fin 8 => if j.val < i.succ.val then stepValue (w j) else 0) =
          fun j : Fin 8 =>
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
theorem next_castSucc (i : Fin 8) : nextShell i.castSucc=i.succ := by fin_cases i <;> rfl

theorem exists_code (u : Support) (hu : Valid u) (hzero : u 0=0) :
    ∃ c : Code,supportCode 0 c=u := by
  classical
  have hs (i : Fin 8) : ∃ d : Fin 7,stepNext (u i.castSucc) d=u i.succ := by
    apply step_complete
    simpa only [next_castSucc] using hu.2.1 i.castSucc
  let w : Walk := fun i => (hs i).choose
  have hw (i : Fin 8) : stepNext (u i.castSucc) (w i)=u i.succ := (hs i).choose_spec
  have he : support 0 w=u := by
    funext j
    induction j using Fin.induction with
    | zero => rw [support_zero,hzero]
    | succ i ih => rw [support_succ,ih,hw]
  refine ⟨encode w,?_⟩
  simpa only [supportCode,decode_encode] using he

theorem support_rebase (base : Fin 15) (w : Walk) :
    support base w=fun j => Classification.SupportGap.shift base (support 0 w j) := by
  funext j
  apply Fin.ext
  simp only [support,Classification.SupportGap.shift,Fin.val_zero,Nat.zero_add]
  omega

theorem unshift_span : ∀ base a b : Fin 15,
    cyclicSpan (Classification.SupportGap.unshift base a) (Classification.SupportGap.unshift base b)=cyclicSpan a b := by
  native_decide
theorem unshift_zero : ∀ base : Fin 15,Classification.SupportGap.unshift base base=0 := by decide +kernel
theorem unshift_twice : ∀ base r a : Fin 15,
    Classification.SupportGap.unshift r (Classification.SupportGap.unshift base a)=
      Classification.SupportGap.unshift (Classification.SupportGap.shift base r) a := by native_decide

def normalize (base : Fin 15) (u : Support) : Support := fun j => Classification.SupportGap.unshift base (u j)

theorem normalize_valid (base : Fin 15) (u : Support) (hu : Valid u) : Valid (normalize base u) := by
  let e : Fin 15 ≃ Fin 15 :=
    (Classification.SupportGap.rotation base).gapEquiv
      (DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound (Classification.SupportGap.rotation_check base))
  have hcard := Classification.SupportAccounting.reindex_used_card u (Equiv.refl (Fin 9)) e.symm
  have hc : (Classification.SupportAccounting.used (normalize base u)).card=(Classification.SupportAccounting.used u).card := by
    exact hcard
  refine ⟨by rw [hc]; exact hu.1,?_,?_⟩
  · intro j
    simpa only [normalize,unshift_span] using hu.2.1 j
  · intro j
    simpa only [normalize,unshift_span] using hu.2.2 j

theorem normalize_hits (base : Fin 15) (u : Support)
    (hu : Classification.SupportGap.HitsEverySix u) : Classification.SupportGap.HitsEverySix (normalize base u) := by
  intro r
  obtain ⟨j,hj⟩ := hu (Classification.SupportGap.shift base r)
  refine ⟨j,?_⟩
  simpa only [normalize,unshift_twice] using hj

inductive Case where
  | gap
  | source (id : Fin 574) (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data)
      (center : Fin 24 → Fin 24) (image : Fin 9 → Fin 3 → Fin 24)
  | survivor (id : Fin 15) (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data)

instance : Inhabited Case := ⟨.gap⟩

def sourceMap (center : Fin 24 → Fin 24) (image : Fin 9 → Fin 3 → Fin 24) :
    DiskCovering.N27.Lower.Residual.SourceGraphMap.Map 24 where
  center := fun v => if h : v<24 then center ⟨v,h⟩ else 0
  image := fun f j => if h : f<9 then image ⟨f,h⟩ j else 0

def Case.transport (c : Case) (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) : Case :=
  match c with
  | .gap => .gap
  | .source id s center image => .source id (compose r s)
      (fun i => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r (center i))
      (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r (image f j))
  | .survivor id s => .survivor id (compose r s)

def Case.check (c : Case) (u : Support) : Bool :=
  match c with
  | .gap => false
  | .source id r center image => (sourceMap center image).check
      ((DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph u).reframe (frame r)) (Ordinary.Compact.Residual.B15Ordinary.Sources.data id)
  | .survivor id r => decide (Relabels r (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportTargets.support id) u)

structure Table where
  cases : Array Case
  codes : Array ℕ
  orbits : Array ℕ

namespace Table

def formatCheck (t : Table) : Bool :=
  decide (t.cases.size=1979 ∧ t.codes.size=t.orbits.size) &&
  t.codes.all (fun n => decide (n<5764801)) &&
  t.orbits.all (fun n => decide (n<1979*540)) &&
  (List.range (t.codes.size-1)).all (fun i => decide (t.codes[i]!<t.codes[i+1]!))

def search (t : Table) (code : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,lo,_ => lo
  | fuel+1,lo,hi =>
    if lo<hi then
      let mid := (lo+hi)/2
      if t.codes[mid]!<code then t.search code fuel (mid+1) hi
      else t.search code fuel lo mid
    else lo

def entry (t : Table) (code : Code) (base : Fin 15) : Case :=
  let row := t.search code.val 20 0 t.codes.size
  if hrow : row<t.orbits.size then
    let packed := t.orbits[row]
    if hp : packed<1979*540 then
      let r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data := {
        ownerReverse := decide ((packed/270)%2=1)
        ownerBase := ⟨(packed/18)%15,Nat.mod_lt _ (by decide)⟩
        shellReverse := decide ((packed/9)%2=1)
        shellBase := ⟨packed%9,Nat.mod_lt _ (by decide)⟩ }
      (t.cases[packed/540]!).transport (rebase r base)
    else .gap
  else .gap

def join (part : Fin 49) (offset : Fin 117649) : Code :=
  ⟨part.val*117649+offset.val,by have hp:=part.isLt; have ho:=offset.isLt; omega⟩

def BlockPass (t : Table) (part : Fin 49) : Prop :=
  ∀ offset : Fin 117649,
    Valid (supportCode 0 (join part offset)) →
    Classification.SupportGap.HitsEverySix (supportCode 0 (join part offset)) →
    ∀ base : Fin 15,(t.entry (join part offset) base).check (supportCode base (join part offset))=true

opaque blockDecision (t : Table) (part : Fin 49) : Decidable (BlockPass t part) := by
  unfold BlockPass
  infer_instance

def blockCheck (t : Table) (part : Fin 49) : Bool :=
  @decide (BlockPass t part) (blockDecision t part)


theorem complete (t : Table) (h : ∀ part,t.blockCheck part=true)
    (code : Code) (hv : Valid (supportCode 0 code))
    (hh : Classification.SupportGap.HitsEverySix (supportCode 0 code)) (base : Fin 15) :
    (t.entry code base).check (supportCode base code)=true := by
  let part : Fin 49 := ⟨code.val/117649,by have hc:=code.isLt; omega⟩
  let offset : Fin 117649 := ⟨code.val%117649,Nat.mod_lt _ (by decide)⟩
  have he : join part offset=code := by
    apply Fin.ext
    dsimp [join,part,offset]
    omega
  have hp := @of_decide_eq_true (BlockPass t part) (blockDecision t part) (h part)
  unfold BlockPass at hp
  simpa only [he] using hp offset (by simpa only [he] using hv)
    (by simpa only [he] using hh) base

/-! ## Soundness bridge to `NativeKernel.b15BlockCheck` -/

private def rodBaseCompatible (d : DiskCovering.N27.Lower.Residual.Data) : Bool :=
  (List.finRange d.geometry.rods.length).all fun e =>
    if d.Required e then
      match d.geometry.rods.get e with
      | (.anchor i, v) => decide (i < 15 ∧ v < 24)
      | (.face f, v) => decide ((f < 9 ∧ v < 24) ∨ (9 ≤ f ∧ 24 ≤ v))
    else true

private def compileSource (d : DiskCovering.N27.Lower.Residual.Data) : DiskCovering.N27.Lower.NativeKernel.B15Source :=
  let req := (List.finRange d.geometry.rods.length).filter (fun e => decide (d.Required e))
  let anchorRods := (req.filterMap fun e =>
    match d.geometry.rods.get e with
    | (.anchor i, v) => some (i, v)
    | _ => none).toArray
  let faceRods := (req.filterMap fun e =>
    match d.geometry.rods.get e with
    | (.face f, v) => some (f, v)
    | _ => none).toArray
  let activeFaces := (faceRods.toList.map Prod.fst).eraseDups.toArray
  ⟨d.check && rodBaseCompatible d, anchorRods, faceRods, activeFaces⟩

private def flatImages {m n : ℕ} (image : Fin m → Fin n → Fin 24) : Array Nat :=
  Array.ofFn (fun k : Fin (m * n) =>
    if hn : 0 < n then
      (image ⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m n))⟩
        ⟨k.val % n, Nat.mod_lt _ hn⟩).val
    else 0)

private def compileImages (image : Fin 9 → Fin 3 → Fin 24) : Array Nat :=
  flatImages image

private def compileCase : Case → DiskCovering.N27.Lower.NativeKernel.B15Case
  | .gap => .gap
  | .source id r center image =>
      .source id.val r.ownerReverse r.ownerBase.val r.shellReverse r.shellBase.val
        (Array.ofFn (fun i : Fin 24 => (center i).val))
        (compileImages image)
  | .survivor id r =>
      .survivor id.val r.ownerReverse r.ownerBase.val r.shellReverse r.shellBase.val

private def compileTable (t : Table) : DiskCovering.N27.Lower.NativeKernel.B15Table :=
  ⟨t.cases.map compileCase, t.codes, t.orbits⟩

private def compiledSources : Array DiskCovering.N27.Lower.NativeKernel.B15Source :=
  Ordinary.Compact.Residual.B15Ordinary.Sources.rows.toArray.map compileSource

private def compiledTargets : Array (Array Nat) :=
  Array.ofFn (fun id : Fin 15 => Array.ofFn (fun j : Fin 9 => (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportTargets.support id j).val))

private theorem compiledSources_get (id : Fin 574) :
    compiledSources[id.val]! = compileSource (Ordinary.Compact.Residual.B15Ordinary.Sources.data id) := by
  have hlen : Ordinary.Compact.Residual.B15Ordinary.Sources.rows.length = 574 :=
    Ordinary.Compact.Residual.B15Ordinary.Sources.length_checked
  have hlt : id.val < compiledSources.size := by
    simp [compiledSources, hlen]
  rw [getElem!_pos compiledSources id.val hlt]
  simp only [compiledSources, Array.getElem_map, List.getElem_toArray]
  rfl

private theorem compiledTargets_get (id : Fin 15) (j : Fin 9) :
    (compiledTargets[id.val]!)[j.val]! = (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportTargets.support id j).val := by
  have h1 : id.val < compiledTargets.size := by simp [compiledTargets]
  rw [getElem!_pos compiledTargets id.val h1]
  simp only [compiledTargets, Array.getElem_ofFn]
  have h2 : j.val < (Array.ofFn (fun j : Fin 9 => (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportTargets.support id j).val)).size := by simp
  rw [getElem!_pos (Array.ofFn (fun j : Fin 9 => (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportTargets.support id j).val)) j.val h2]
  simp only [Array.getElem_ofFn]

private theorem flatImages_get {m n : ℕ} (image : Fin m → Fin n → Fin 24) (f : Fin m) (j : Fin n) :
    (flatImages image)[f.val * n + j.val]! = (image f j).val := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hlt : f.val * n + j.val < m * n := by
    calc f.val * n + j.val < f.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (f.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n f.isLt
  rw [flatImages, getElem!_pos _ _ (by simp [hlt]), Array.getElem_ofFn]
  simp only [hn, ↓reduceDIte]
  have hdiv : (f.val * n + j.val) / n = f.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (f.val * n + j.val) % n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1; congr 1 <;> apply Fin.ext <;> assumption

private theorem compileImages_get (image : Fin 9 → Fin 3 → Fin 24) (f : Fin 9) (j : Fin 3) :
    (compileImages image)[f.val * 3 + j.val]! = (image f j).val :=
  flatImages_get image f j

/-! ### Base-shift equivariance -/

private def shiftVertex (base : Fin 15) (v : Fin 24) : Fin 24 :=
  if h : v.val < 15 then (Classification.SupportGap.shift base ⟨v.val, h⟩).castAdd 9 else v

private theorem shiftVertex_injective (base : Fin 15) (a b : Fin 24)
    (h : shiftVertex base a = shiftVertex base b) : a = b := by
  unfold shiftVertex at h
  split_ifs at h with ha hb hb
  · have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Classification.SupportGap.shift] at hv
    apply Fin.ext; omega
  · have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Classification.SupportGap.shift] at hv
    omega
  · have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Classification.SupportGap.shift] at hv
    omega
  · exact h

private theorem shift_injective :
    ∀ base a b : Fin 15, Classification.SupportGap.shift base a = Classification.SupportGap.shift base b → a = b := by
  decide +kernel

private theorem shift_finRotate :
    ∀ base a : Fin 15, finRotate 15 (Classification.SupportGap.shift base a) = Classification.SupportGap.shift base (finRotate 15 a) := by
  decide +kernel

private theorem shift_not_zero_two :
    ∀ a : Fin 15, ∃ base : Fin 15,
      Classification.SupportGap.shift base a ≠ 0 ∧ Classification.SupportGap.shift base (finRotate 15 a) ≠ 0 := by
  decide +kernel

private theorem shiftVertex_not_zero :
    ∀ x : Fin 24, ∃ base : Fin 15, shiftVertex base x ≠ 0 := by
  decide +kernel

private theorem shiftVertex_not_zero_three (y0 y1 y2 : Fin 24) :
    ∃ base : Fin 15,
      shiftVertex base y0 ≠ 0 ∧ shiftVertex base y1 ≠ 0 ∧ shiftVertex base y2 ≠ 0 := by
  let bad (y : Fin 24) : Fin 15 := ⟨(15 - y.val % 15) % 15, Nat.mod_lt _ (by decide)⟩
  have hbad (base : Fin 15) (y : Fin 24) (h : shiftVertex base y = 0) : base = bad y := by
    unfold shiftVertex at h
    split_ifs at h with hy
    · have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Classification.SupportGap.shift, Fin.val_zero] at hv
      apply Fin.ext; dsimp [bad]; omega
    · have hv := congrArg Fin.val h
      simp only [Fin.val_zero] at hv
      omega
  let s : Finset (Fin 15) := {bad y0, bad y1, bad y2}
  have hcard : s.card < (Finset.univ : Finset (Fin 15)).card := by
    have h1 : s.card ≤ 3 := by
      calc s.card ≤ ({bad y1, bad y2} : Finset (Fin 15)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({bad y2} : Finset (Fin 15)).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by simp
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨base, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨base, fun h => hnot ?_, fun h => hnot ?_, fun h => hnot ?_⟩
  · rw [hbad base y0 h]; simp [s]
  · rw [hbad base y1 h]; simp [s]
  · rw [hbad base y2 h]; simp [s]

private theorem shiftVertex_ownerLabel (base i : Fin 15) :
    shiftVertex base (Classification.BoundaryGraph.ownerLabel (k := 9) i) =
      Classification.BoundaryGraph.ownerLabel (k := 9) (Classification.SupportGap.shift base i) := by
  simp [shiftVertex, Classification.BoundaryGraph.ownerLabel, i.isLt]

private theorem shiftVertex_shellLabel (base : Fin 15) (j : Fin 9) :
    shiftVertex base (Classification.BoundaryGraph.shellLabel (b := 15) j) =
      Classification.BoundaryGraph.shellLabel (b := 15) j := by
  have hge : ¬(15 + j.val < 15) := by omega
  simp [shiftVertex, Classification.BoundaryGraph.shellLabel, hge]

private theorem shiftVertex_corner (base : Fin 15) (u : Support) (j : Fin 9) (s : Fin 3) :
    shiftVertex base (Classification.BoundaryGraph.corner u j s) =
      Classification.BoundaryGraph.corner (fun k => Classification.SupportGap.shift base (u k)) j s := by
  fin_cases s
  · simpa [Classification.BoundaryGraph.corner] using shiftVertex_shellLabel base (finRotate 9 j)
  · simpa [Classification.BoundaryGraph.corner] using shiftVertex_shellLabel base j
  · simpa [Classification.BoundaryGraph.corner] using shiftVertex_ownerLabel base (u j)

private theorem center_rebase (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (base : Fin 15) (v : Fin 24) :
    DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r base) v = shiftVertex base (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r v) := by
  rcases v with ⟨k, hk⟩
  by_cases h15 : k < 15
  · have hv : (⟨k, hk⟩ : Fin 24) = (⟨k, h15⟩ : Fin 15).castAdd 9 := rfl
    rw [hv]
    simp only [DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center, Fin.addCases_left, owner_rebase, shiftVertex,
      Fin.val_castAdd, Fin.is_lt, ↓reduceDIte]
    rfl
  · have hv : (⟨k, hk⟩ : Fin 24) = Fin.natAdd (n := 15) (m := 9) ⟨k - 15, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hv]
    simp only [DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center, Fin.addCases_right]
    have hge : ¬((Fin.natAdd (n := 15) (m := 9) (shell r ⟨k - 15, by omega⟩)).val < 15) := by
      simp [Fin.natAdd]
    simp only [shiftVertex, rebase, hge, ↓reduceDIte]
    rfl

private theorem compose_rebase (r s : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (base : Fin 15) :
    compose (rebase r base) s = rebase (compose r s) base := by
  unfold compose rebase
  dsimp only
  congr 1
  exact owner_rebase r base s.ownerBase

private theorem anchor_rebase (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (base i : Fin 15) :
    anchor (rebase r base) i = Classification.SupportGap.shift base (anchor r i) := by
  unfold anchor
  have hr : (rebase r base).ownerReverse = r.ownerReverse := rfl
  rw [hr]
  split_ifs
  · exact owner_rebase r base (nextOwner i)
  · exact owner_rebase r base i

private theorem rebase_zero (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) : rebase r 0 = r := by
  cases r with
  | mk oRev oBase sRev sBase =>
    simp only [rebase, Fin.val_zero, Nat.zero_add, Nat.mod_eq_of_lt oBase.isLt]

private theorem edge_shift_eq (base : Fin 15) (u : Support) (a b : Fin 24) :
    Classification.BoundaryGraph.edge (fun k => Classification.SupportGap.shift base (u k))
      (shiftVertex base a) (shiftVertex base b) = Classification.BoundaryGraph.edge u a b := by
  rw [Bool.eq_iff_iff, Classification.BoundaryGraph.edge_iff, Classification.BoundaryGraph.edge_iff]
  constructor
  · rintro ⟨hne, hor⟩
    refine ⟨fun h => hne (congrArg (shiftVertex base) h), ?_⟩
    rcases hor with ⟨i, hfwd | hrev⟩ | ⟨j, s, t, ha, hb⟩
    · left
      refine ⟨Classification.SupportGap.unshift base i, Or.inl ⟨?_, ?_⟩⟩
      · apply shiftVertex_injective base
        rw [shiftVertex_ownerLabel, Classification.SupportGap.shift_unshift]
        exact hfwd.1
      · apply shiftVertex_injective base
        rw [shiftVertex_ownerLabel, ← shift_finRotate, Classification.SupportGap.shift_unshift]
        exact hfwd.2
    · left
      refine ⟨Classification.SupportGap.unshift base i, Or.inr ⟨?_, ?_⟩⟩
      · apply shiftVertex_injective base
        rw [shiftVertex_ownerLabel, ← shift_finRotate, Classification.SupportGap.shift_unshift]
        exact hrev.1
      · apply shiftVertex_injective base
        rw [shiftVertex_ownerLabel, Classification.SupportGap.shift_unshift]
        exact hrev.2
    · right
      refine ⟨j, s, t, ?_, ?_⟩
      · apply shiftVertex_injective base
        rw [shiftVertex_corner]; exact ha
      · apply shiftVertex_injective base
        rw [shiftVertex_corner]; exact hb
  · rintro ⟨hne, hor⟩
    refine ⟨fun h => hne (shiftVertex_injective base a b h), ?_⟩
    rcases hor with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨j, s, t, rfl, rfl⟩
    · left
      refine ⟨Classification.SupportGap.shift base i, Or.inl ⟨shiftVertex_ownerLabel base i, ?_⟩⟩
      rw [shiftVertex_ownerLabel, shift_finRotate]
    · left
      refine ⟨Classification.SupportGap.shift base i, Or.inr ⟨?_, shiftVertex_ownerLabel base i⟩⟩
      rw [shiftVertex_ownerLabel, shift_finRotate]
    · right
      exact ⟨j, s, t, shiftVertex_corner base u j s, shiftVertex_corner base u j t⟩

private theorem forall_base_survivor_iff (id : Fin 15) (r0 s : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (code : Code) :
    (∀ base : Fin 15,
      ((Case.survivor id s).transport (rebase r0 base)).check (supportCode base code) = true) ↔
    ((Case.survivor id s).transport r0).check (supportCode 0 code) = true := by
  have heq (base : Fin 15) :
      ((Case.survivor id s).transport (rebase r0 base)).check (supportCode base code) =
      ((Case.survivor id s).transport r0).check (supportCode 0 code) := by
    unfold supportCode
    rw [support_rebase base (decode code)]
    rw [Bool.eq_iff_iff]
    simp only [DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.transport, DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.check, compose_rebase, decide_eq_true_eq]
    unfold Relabels
    constructor
    · intro h j
      have hj := h j
      rw [edge_rebase, owner_rebase] at hj
      exact shift_injective base _ _ hj
    · intro h j
      rw [edge_rebase, owner_rebase]
      exact congrArg (Classification.SupportGap.shift base) (h j)
  constructor
  · intro h; rw [← heq 0]; exact h 0
  · intro h base; rw [heq base]; exact h

private theorem forall_base_source_iff (id : Fin 574) (r0 s : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data)
    (center : Fin 24 → Fin 24) (image : Fin 9 → Fin 3 → Fin 24) (code : Code) :
    (∀ base : Fin 15,
      ((Case.source id s center image).transport (rebase r0 base)).check (supportCode base code) = true) ↔
    (rodBaseCompatible (Ordinary.Compact.Residual.B15Ordinary.Sources.data id) = true ∧
      ((Case.source id s center image).transport r0).check (supportCode 0 code) = true) := by
  set d := Ordinary.Compact.Residual.B15Ordinary.Sources.data id
  have hcenter (base : Fin 15) (v : Nat) (hv : v < 24) :
      (sourceMap (fun i => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r0 base) (center i))
        (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r0 base) (image f j))).center v =
      shiftVertex base
        ((sourceMap (fun i => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center i))
          (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (image f j))).center v) := by
    simp only [sourceMap, hv, ↓reduceDIte, center_rebase]
  have himage (base : Fin 15) (f : Nat) (hf : f < 9) (j : Fin 3) :
      (sourceMap (fun i => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r0 base) (center i))
        (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r0 base) (image f j))).image f j =
      shiftVertex base
        ((sourceMap (fun i => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center i))
          (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (image f j))).image f j) := by
    simp only [sourceMap, hf, ↓reduceDIte, center_rebase]
  have howner (base : Fin 15) (j : Fin 15) (k : Fin 2) :
      ((DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph (fun m => Classification.SupportGap.shift base (supportCode 0 code m))).reframe
        (frame (rebase (compose r0 s) base))).owner j k =
      shiftVertex base
        (((DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph (supportCode 0 code)).reframe
          (frame (compose r0 s))).owner j k) := by
    fin_cases k
    · change Classification.BoundaryGraph.ownerLabel (k := 9) (anchor (rebase (compose r0 s) base) j) =
        shiftVertex base (Classification.BoundaryGraph.ownerLabel (k := 9) (anchor (compose r0 s) j))
      rw [anchor_rebase, shiftVertex_ownerLabel]
    · change Classification.BoundaryGraph.ownerLabel (k := 9) (finRotate 15 (anchor (rebase (compose r0 s) base) j)) =
        shiftVertex base (Classification.BoundaryGraph.ownerLabel (k := 9) (finRotate 15 (anchor (compose r0 s) j)))
      rw [anchor_rebase, shift_finRotate, shiftVertex_ownerLabel]
  have hrel (base : Fin 15) (a b : Fin 24) :
      ((DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph (fun m => Classification.SupportGap.shift base (supportCode 0 code m))).reframe
        (frame (rebase (compose r0 s) base))).Related (shiftVertex base a) (shiftVertex base b) ↔
      ((DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph (supportCode 0 code)).reframe
        (frame (compose r0 s))).Related a b := by
    simp only [DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.Related, DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.reframe,
      DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph, edge_shift_eq]
    exact or_congr ⟨shiftVertex_injective base a b, congrArg (shiftVertex base)⟩ Iff.rfl
  constructor
  · intro hall
    have h0 : ((Case.source id s center image).transport r0).check (supportCode 0 code) = true := by
      have h := hall 0
      rwa [rebase_zero] at h
    refine ⟨?_, h0⟩
    unfold rodBaseCompatible
    rw [List.all_eq_true]
    intro e _
    by_cases he : d.Required e
    · simp only [ite_eq_left he]
      rcases hr : d.geometry.rods.get e with ⟨hub, v⟩
      cases hub with
      | anchor i =>
        rw [decide_eq_true_eq]
        have hvalid (base : Fin 15) :
            ∃ j : Fin 15, i = j.val ∧
              ((sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r0 base) (center x))
                (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r0 base) (image f j))).center v =
                ((DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph (fun m => Classification.SupportGap.shift base (supportCode 0 code m))).reframe
                  (frame (rebase (compose r0 s) base))).owner j 0 ∨
               (sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r0 base) (center x))
                (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r0 base) (image f j))).center v =
                ((DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph (fun m => Classification.SupportGap.shift base (supportCode 0 code m))).reframe
                  (frame (rebase (compose r0 s) base))).owner j 1) := by
          have hb := hall base
          unfold supportCode at hb
          rw [support_rebase base (decode code)] at hb
          simp only [DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.transport, DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.check, compose_rebase, DiskCovering.N27.Lower.Residual.SourceGraphMap.Map.check,
            Bool.and_eq_true, decide_eq_true_eq] at hb
          have hv := hb.2 e he
          rw [hr] at hv
          exact hv
        obtain ⟨j0, rfl, _⟩ := hvalid 0
        refine ⟨j0.isLt, ?_⟩
        by_contra hge
        have hv24 : ¬(v < 24) := hge
        obtain ⟨base, hne0, hne1⟩ := shift_not_zero_two (anchor (compose r0 s) j0)
        obtain ⟨j, hj, hdisj⟩ := hvalid base
        have hje : j = j0 := Fin.ext hj.symm
        subst hje
        simp only [sourceMap, hv24, ↓reduceDIte] at hdisj
        rw [howner base j 0, howner base j 1] at hdisj
        change (0 : Fin 24) = shiftVertex base (Classification.BoundaryGraph.ownerLabel (k := 9) (anchor (compose r0 s) j)) ∨
          (0 : Fin 24) = shiftVertex base (Classification.BoundaryGraph.ownerLabel (k := 9) (finRotate 15 (anchor (compose r0 s) j))) at hdisj
        rw [shiftVertex_ownerLabel, shiftVertex_ownerLabel] at hdisj
        rcases hdisj with h1 | h2
        · exact hne0 (Fin.ext (by simpa [Classification.BoundaryGraph.ownerLabel] using (congrArg Fin.val h1).symm))
        · exact hne1 (Fin.ext (by simpa [Classification.BoundaryGraph.ownerLabel] using (congrArg Fin.val h2).symm))
      | face f =>
        rw [decide_eq_true_eq]
        have hvalid (base : Fin 15) :
            ∃ j : Fin 3,
              (sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r0 base) (center x))
                (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r0 base) (image f j))).center v =
              (sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r0 base) (center x))
                (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center (rebase r0 base) (image f j))).image f j := by
          have hb := hall base
          unfold supportCode at hb
          rw [support_rebase base (decode code)] at hb
          simp only [DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.transport, DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.check, compose_rebase, DiskCovering.N27.Lower.Residual.SourceGraphMap.Map.check,
            Bool.and_eq_true, decide_eq_true_eq] at hb
          have hv := hb.2 e he
          rw [hr] at hv
          exact hv.1
        by_cases hf : f < 9
        · left; refine ⟨hf, ?_⟩
          by_contra hge
          have hv24 : ¬(v < 24) := hge
          let im (j : Fin 3) : Fin 24 := DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (image ⟨f, hf⟩ j)
          obtain ⟨base, h0, h1, h2⟩ := shiftVertex_not_zero_three (im 0) (im 1) (im 2)
          obtain ⟨j, hj⟩ := hvalid base
          simp only [sourceMap, hv24, hf, ↓reduceDIte, center_rebase] at hj
          fin_cases j
          · exact h0 hj.symm
          · exact h1 hj.symm
          · exact h2 hj.symm
        · right; refine ⟨by omega, ?_⟩
          by_contra hlt
          have hv24 : v < 24 := by omega
          obtain ⟨base, hne⟩ := shiftVertex_not_zero (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center ⟨v, hv24⟩))
          obtain ⟨j, hj⟩ := hvalid base
          simp only [sourceMap, hv24, hf, ↓reduceDIte, center_rebase] at hj
          exact hne hj
    · simp only [ite_eq_right he]
  · rintro ⟨hcomp, h0⟩ base
    have hsup : supportCode base code = fun m => Classification.SupportGap.shift base (supportCode 0 code m) :=
      support_rebase base (decode code)
    rw [hsup]
    simp only [DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.transport, DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.check, compose_rebase, DiskCovering.N27.Lower.Residual.SourceGraphMap.Map.check,
      Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
    refine ⟨h0.1, ?_⟩
    unfold DiskCovering.N27.Lower.Residual.SourceGraphMap.Map.Valid
    intro e he
    unfold rodBaseCompatible at hcomp
    have hce : (if d.Required e then
        match d.geometry.rods.get e with
        | (.anchor i, v) => decide (i < 15 ∧ v < 24)
        | (.face f, v) => decide ((f < 9 ∧ v < 24) ∨ (9 ≤ f ∧ 24 ≤ v))
      else true) = true := List.all_eq_true.mp hcomp e (List.mem_finRange e)
    rw [ite_eq_left he] at hce
    have h0e := h0.2 e he
    rcases hr : d.geometry.rods.get e with ⟨hub, v⟩
    rw [hr] at hce h0e
    cases hub with
    | anchor i =>
      rw [decide_eq_true_eq] at hce
      obtain ⟨_, hv⟩ := hce
      obtain ⟨j, hj, hdisj⟩ := h0e
      refine ⟨j, hj, ?_⟩
      rw [hcenter base v hv, howner base j 0, howner base j 1]
      rcases hdisj with h1 | h2
      · exact Or.inl (congrArg (shiftVertex base) h1)
      · exact Or.inr (congrArg (shiftVertex base) h2)
    | face f =>
      rw [decide_eq_true_eq] at hce
      rcases hce with ⟨hf, hv⟩ | ⟨hf, hv⟩
      · refine ⟨?_, ?_⟩
        · obtain ⟨j, hj⟩ := h0e.1
          refine ⟨j, ?_⟩
          rw [hcenter base v hv, himage base f hf j]
          exact congrArg (shiftVertex base) hj
        · intro i j
          rw [himage base f hf i, himage base f hf j, hrel base]
          exact h0e.2 i j
      · have hfn : ¬(f < 9) := by omega
        have hvn : ¬(v < 24) := by omega
        simp only [sourceMap, hfn, hvn, ↓reduceDIte, DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.Related]
        exact ⟨⟨0, trivial⟩, fun _ _ => Or.inl trivial⟩

/-! ### Bitmask and arithmetic bridge lemmas -/

private theorem b15StepVal_eq (d : Fin 7) : DiskCovering.N27.Lower.NativeKernel.b15StepVal d.val = stepValue d := by
  fin_cases d <;> rfl

private theorem b15AddMod15_eq (a b : Nat) (ha : a < 15) (hb : b < 15) :
    DiskCovering.N27.Lower.NativeKernel.b15AddMod15 a b = (a + b) % 15 := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15AddMod15
  dsimp only
  split_ifs <;> omega

private theorem b15Span15_eq (a b : Fin 15) :
    DiskCovering.N27.Lower.NativeKernel.b15Span15 a.val b.val = cyclicSpan a b := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15Span15 cyclicSpan
  dsimp only
  split_ifs <;> omega

private theorem stepValue_lt (d : Fin 7) : stepValue d < 15 := by
  fin_cases d <;> decide

private theorem stepNext_span :
    ∀ (a : Fin 15) (d : Fin 7), cyclicSpan a (stepNext a d) ≤ 3 := by
  decide +kernel

private theorem b15Owner_eq (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (i : Fin 15) :
    DiskCovering.N27.Lower.NativeKernel.b15Owner r.ownerReverse r.ownerBase.val i.val = (owner r i).val := by
  rfl

private theorem b15Shell_eq (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (i : Fin 9) :
    DiskCovering.N27.Lower.NativeKernel.b15Shell r.shellReverse r.shellBase.val i.val = (shell r i).val := by
  rfl

private theorem b15Edge_eq (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (i : Fin 9) :
    DiskCovering.N27.Lower.NativeKernel.b15Edge r.shellReverse r.shellBase.val i.val = (edge r i).val := by
  cases h : r.shellReverse <;>
    simp [DiskCovering.N27.Lower.NativeKernel.b15Edge, edge, nextShell, DiskCovering.N27.Lower.NativeKernel.b15Shell, shell, h]

private theorem b15Anchor_eq (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (i : Fin 15) :
    DiskCovering.N27.Lower.NativeKernel.b15Anchor r.ownerReverse r.ownerBase.val i.val = (anchor r i).val := by
  cases h : r.ownerReverse <;>
    simp [DiskCovering.N27.Lower.NativeKernel.b15Anchor, anchor, nextOwner, DiskCovering.N27.Lower.NativeKernel.b15Owner, owner, h]

private theorem b15Center_eq (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (v : Fin 24) :
    DiskCovering.N27.Lower.NativeKernel.b15Center r.ownerReverse r.ownerBase.val r.shellReverse r.shellBase.val v.val =
      (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r v).val := by
  rcases v with ⟨k, hk⟩
  by_cases h15 : k < 15
  · have hv : (⟨k, hk⟩ : Fin 24) = (⟨k, h15⟩ : Fin 15).castAdd 9 := rfl
    rw [hv]
    simp only [DiskCovering.N27.Lower.NativeKernel.b15Center, DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center, Fin.addCases_left,
      Fin.val_castAdd, h15, ↓reduceIte]
    rfl
  · have hv : (⟨k, hk⟩ : Fin 24) = Fin.natAdd (n := 15) (m := 9) ⟨k - 15, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hv]
    simp only [DiskCovering.N27.Lower.NativeKernel.b15Center, DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center, Fin.addCases_right,
      Fin.val_natAdd, show ¬(15 + (k - 15) < 15) by omega, ↓reduceIte]
    simp only [DiskCovering.N27.Lower.NativeKernel.b15Shell, shell, Nat.add_sub_cancel_left]

private theorem b15Bit32_toNat (k : Fin 24) :
    (DiskCovering.N27.Lower.NativeKernel.b15Bit32 k.val).toNat = 2 ^ k.val := by
  revert k; decide +kernel

private theorem b15HasBit32_eq_testBit (m : UInt32) (k : Fin 24) :
    DiskCovering.N27.Lower.NativeKernel.b15HasBit32 m k.val = m.toNat.testBit k.val := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15HasBit32
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt32.toNat_inj]
  simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.toUInt32, UInt32.toNat_ofNat']
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have h0 : (0 : UInt32).toNat = 0 := rfl
  have hmod : k.val % 2 ^ 32 % 32 = k.val := by have hk := k.isLt; omega
  rw [h1, h0, hmod, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
    Nat.shiftRight_eq_div_pow, decide_eq_true_eq]
  omega

private theorem pop4_spec : ∀ n : Fin 16,
    DiskCovering.N27.Lower.NativeKernel.b15Pop4[n.val]! =
      (if n.val.testBit 0 then 1 else 0) + (if n.val.testBit 1 then 1 else 0) +
      (if n.val.testBit 2 then 1 else 0) + (if n.val.testBit 3 then 1 else 0) := by
  decide +kernel

private theorem pop4_spec3 : ∀ n : Fin 8,
    DiskCovering.N27.Lower.NativeKernel.b15Pop4[n.val]! =
      (if n.val.testBit 0 then 1 else 0) + (if n.val.testBit 1 then 1 else 0) +
      (if n.val.testBit 2 then 1 else 0) := by
  decide +kernel

private theorem b15Popcount15_eq (m : UInt32) :
    DiskCovering.N27.Lower.NativeKernel.b15Popcount15 m =
      (Finset.univ.filter (fun x : Fin 15 => m.toNat.testBit x.val = true)).card := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15Popcount15
  dsimp only
  set n := m.toNat
  have h0 : n &&& 15 < 16 := by
    have := Nat.and_le_right (n := n) (m := 15); omega
  have h1 : (n >>> 4) &&& 15 < 16 := by
    have := Nat.and_le_right (n := n >>> 4) (m := 15); omega
  have h2 : (n >>> 8) &&& 15 < 16 := by
    have := Nat.and_le_right (n := n >>> 8) (m := 15); omega
  have h3 : (n >>> 12) &&& 7 < 8 := by
    have := Nat.and_le_right (n := n >>> 12) (m := 7); omega
  rw [pop4_spec ⟨n &&& 15, h0⟩, pop4_spec ⟨(n >>> 4) &&& 15, h1⟩,
      pop4_spec ⟨(n >>> 8) &&& 15, h2⟩, pop4_spec3 ⟨(n >>> 12) &&& 7, h3⟩]
  have ht4 (x : Nat) (k : Nat) (hk : k < 4) : (x &&& 15).testBit k = x.testBit k := by
    rw [Nat.testBit_and]
    have h15 : (15 : Nat).testBit k = true := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
    simp [h15]
  have ht3 (x : Nat) (k : Nat) (hk : k < 3) : (x &&& 7).testBit k = x.testBit k := by
    rw [Nat.testBit_and]
    have h7 : (7 : Nat).testBit k = true := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide
    simp [h7]
  simp only [ht4 _ 0 (by omega), ht4 _ 1 (by omega), ht4 _ 2 (by omega), ht4 _ 3 (by omega),
    ht3 _ 0 (by omega), ht3 _ 1 (by omega), ht3 _ 2 (by omega), Nat.testBit_shiftRight]
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero, Nat.reduceAdd]
  omega

private theorem mask_or_testBit (a b : UInt32) (k : Nat) :
    (a ||| b).toNat.testBit k = (a.toNat.testBit k || b.toNat.testBit k) := by
  rw [UInt32.toNat_or, Nat.testBit_or]

private theorem bit32_testBit (a b : Fin 15) :
    (DiskCovering.N27.Lower.NativeKernel.b15Bit32 a.val).toNat.testBit b.val = decide (a = b) := by
  revert a b; decide +kernel

private theorem bit32_lt_32768 (a : Fin 15) :
    (DiskCovering.N27.Lower.NativeKernel.b15Bit32 a.val).toNat < 32768 := by
  revert a; decide +kernel

private theorem or_lt_32768 {a b : UInt32} (ha : a.toNat < 32768) (hb : b.toNat < 32768) :
    (a ||| b).toNat < 32768 := by
  rw [UInt32.toNat_or]
  exact Nat.or_lt_two_pow (n := 15) ha hb

private theorem and_0x7E_iff (n : Nat) :
    ((n &&& 0x7E) != 0) =
      (n.testBit 1 || n.testBit 2 || n.testBit 3 || n.testBit 4 || n.testBit 5 || n.testBit 6) := by
  have h128 : ∀ x : Fin 128,
      ((x.val &&& 0x7E) != 0) =
        (x.val.testBit 1 || x.val.testBit 2 || x.val.testBit 3 ||
         x.val.testBit 4 || x.val.testBit 5 || x.val.testBit 6) := by
    decide +kernel
  have hmod : n &&& 0x7E = (n % 128) &&& 0x7E := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and]
    by_cases hk : k < 7
    · rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow n 7 k]; simp [hk]
    · have hz : (0x7E : Nat).testBit k = false := by
        apply Nat.testBit_lt_two_pow
        have : 128 ≤ 2 ^ k := by
          calc (128 : Nat) = 2 ^ 7 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      simp [hz]
  have htb (k : Nat) (hk : k < 7) : n.testBit k = (n % 128).testBit k := by
    rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow n 7 k]; simp [hk]
  rw [hmod, htb 1 (by omega), htb 2 (by omega), htb 3 (by omega),
      htb 4 (by omega), htb 5 (by omega), htb 6 (by omega)]
  exact h128 ⟨n % 128, Nat.mod_lt _ (by decide)⟩

private theorem m30_testBit (m : UInt32) (hm : m.toNat < 32768) (k : Nat) (hk : k < 30) :
    (m ||| (m <<< (15 : UInt32))).toNat.testBit k = m.toNat.testBit (k % 15) := by
  rw [UInt32.toNat_or, Nat.testBit_or, UInt32.toNat_shiftLeft]
  have h15 : (15 : UInt32).toNat % 32 = 15 := by decide
  rw [h15]
  have hlt32 : m.toNat <<< 15 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt hlt32, Nat.testBit_shiftLeft]
  by_cases h : k < 15
  · have hge : ¬(15 ≤ k) := by omega
    simp [hge, Nat.mod_eq_of_lt h]
  · have hge : 15 ≤ k := by omega
    have hm_zero : m.toNat.testBit k = false := by
      apply Nat.testBit_lt_two_pow
      have : 32768 ≤ 2 ^ k := by
        calc (32768 : Nat) = 2 ^ 15 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
      omega
    have hmod : k % 15 = k - 15 := by omega
    simp [hge, hm_zero, hmod]

private theorem hitsSix_step (m : UInt32) (hm : m.toNat < 32768) (b : Fin 15) :
    (((m ||| (m <<< (15 : UInt32))) >>> b.val.toUInt32 &&& (0x7E : UInt32)) != (0 : UInt32)) = true ↔
      ∃ x : Fin 15, m.toNat.testBit x.val = true ∧
        1 ≤ (Classification.SupportGap.unshift b x).val ∧ (Classification.SupportGap.unshift b x).val ≤ 6 := by
  set m30 := m ||| (m <<< (15 : UInt32))
  have hne : ((m30 >>> b.val.toUInt32 &&& (0x7E : UInt32)) != (0 : UInt32)) =
      (((m30 >>> b.val.toUInt32).toNat &&& 0x7E) != 0) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ← UInt32.toNat_inj, UInt32.toNat_and]
    rfl
  rw [hne, and_0x7E_iff, UInt32.toNat_shiftRight]
  have hb : b.val.toUInt32.toNat % 32 = b.val := by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    have hbl := b.isLt; omega
  rw [hb]
  simp only [Nat.testBit_shiftRight, Bool.or_eq_true]
  rw [m30_testBit m hm (b.val + 1) (by omega),
      m30_testBit m hm (b.val + 2) (by omega),
      m30_testBit m hm (b.val + 3) (by omega),
      m30_testBit m hm (b.val + 4) (by omega),
      m30_testBit m hm (b.val + 5) (by omega),
      m30_testBit m hm (b.val + 6) (by omega)]
  constructor
  · intro h
    rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · refine ⟨⟨(b.val + 1) % 15, Nat.mod_lt _ (by decide)⟩, h1, ?_⟩
      simp only [Classification.SupportGap.unshift]; omega
    · refine ⟨⟨(b.val + 2) % 15, Nat.mod_lt _ (by decide)⟩, h2, ?_⟩
      simp only [Classification.SupportGap.unshift]; omega
    · refine ⟨⟨(b.val + 3) % 15, Nat.mod_lt _ (by decide)⟩, h3, ?_⟩
      simp only [Classification.SupportGap.unshift]; omega
    · refine ⟨⟨(b.val + 4) % 15, Nat.mod_lt _ (by decide)⟩, h4, ?_⟩
      simp only [Classification.SupportGap.unshift]; omega
    · refine ⟨⟨(b.val + 5) % 15, Nat.mod_lt _ (by decide)⟩, h5, ?_⟩
      simp only [Classification.SupportGap.unshift]; omega
    · refine ⟨⟨(b.val + 6) % 15, Nat.mod_lt _ (by decide)⟩, h6, ?_⟩
      simp only [Classification.SupportGap.unshift]; omega
  · rintro ⟨x, hx, hlo, hhi⟩
    simp only [Classification.SupportGap.unshift] at hlo hhi
    set d := (x.val + 15 - b.val) % 15
    have hxv : x.val = (b.val + d) % 15 := by omega
    rw [hxv] at hx
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 by omega) with
      h1 | h2 | h3 | h4 | h5 | h6
    · left; left; left; left; left; rwa [← h1]
    · left; left; left; left; right; rwa [← h2]
    · left; left; left; right; rwa [← h3]
    · left; left; right; rwa [← h4]
    · left; right; rwa [← h5]
    · right; rwa [← h6]

private theorem b15HitsEverySix_iff (m : UInt32) (hm : m.toNat < 32768) :
    DiskCovering.N27.Lower.NativeKernel.b15HitsEverySix m = true ↔
      ∀ b : Fin 15, ∃ x : Fin 15, m.toNat.testBit x.val = true ∧
        1 ≤ (Classification.SupportGap.unshift b x).val ∧ (Classification.SupportGap.unshift b x).val ≤ 6 := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15HitsEverySix
  simp only [Bool.and_eq_true]
  have h0 : ((m ||| (m <<< (15 : UInt32))) &&& (0x7E : UInt32)) =
      ((m ||| (m <<< (15 : UInt32))) >>> (0 : Nat).toUInt32 &&& (0x7E : UInt32)) := by
    have : (m ||| (m <<< (15 : UInt32))) >>> (0 : Nat).toUInt32 = m ||| (m <<< (15 : UInt32)) := by
      rw [← UInt32.toNat_inj, UInt32.toNat_shiftRight]
      rfl
    rw [this]
  rw [h0]
  have hs := fun b : Fin 15 => hitsSix_step m hm b
  constructor
  · intro h b
    fin_cases b
    · exact (hs 0).mp h.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    · exact (hs 1).mp h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact (hs 2).mp h.1.1.1.1.1.1.1.1.1.1.1.1.2
    · exact (hs 3).mp h.1.1.1.1.1.1.1.1.1.1.1.2
    · exact (hs 4).mp h.1.1.1.1.1.1.1.1.1.1.2
    · exact (hs 5).mp h.1.1.1.1.1.1.1.1.1.2
    · exact (hs 6).mp h.1.1.1.1.1.1.1.1.2
    · exact (hs 7).mp h.1.1.1.1.1.1.1.2
    · exact (hs 8).mp h.1.1.1.1.1.1.2
    · exact (hs 9).mp h.1.1.1.1.1.2
    · exact (hs 10).mp h.1.1.1.1.2
    · exact (hs 11).mp h.1.1.1.2
    · exact (hs 12).mp h.1.1.2
    · exact (hs 13).mp h.1.2
    · exact (hs 14).mp h.2
  · intro h
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(hs 0).mpr (h 0), (hs 1).mpr (h 1)⟩, (hs 2).mpr (h 2)⟩,
      (hs 3).mpr (h 3)⟩, (hs 4).mpr (h 4)⟩, (hs 5).mpr (h 5)⟩, (hs 6).mpr (h 6)⟩,
      (hs 7).mpr (h 7)⟩, (hs 8).mpr (h 8)⟩, (hs 9).mpr (h 9)⟩, (hs 10).mpr (h 10)⟩,
      (hs 11).mpr (h 11)⟩, (hs 12).mpr (h 12)⟩, (hs 13).mpr (h 13)⟩, (hs 14).mpr (h 14)⟩

/-! ### Adjacency bitmask bridge -/

private theorem array_set_get {α : Type} [Inhabited α] (arr : Array α) (idx k : Nat)
    (v : α) (hk : k < arr.size) :
    (arr.set! idx v)[k]! = if idx = k then v else arr[k]! := by
  rw [Array.set!_eq_setIfInBounds]
  have hk' : k < (arr.setIfInBounds idx v).size := by simp [hk]
  rw [getElem!_pos (arr.setIfInBounds idx v) k hk', getElem!_pos arr k hk,
    Array.getElem_setIfInBounds]

private theorem b15OwnerCycleBase_spec :
    ∀ a b : Fin 24,
      DiskCovering.N27.Lower.NativeKernel.b15HasBit32 (DiskCovering.N27.Lower.NativeKernel.b15OwnerCycleBase[a.val]!) b.val =
        decide (a = b ∨ ∃ i : Fin 15,
          (a = Classification.BoundaryGraph.ownerLabel (k := 9) i ∧
            b = Classification.BoundaryGraph.ownerLabel (k := 9) (finRotate 15 i)) ∨
          (a = Classification.BoundaryGraph.ownerLabel (k := 9) (finRotate 15 i) ∧
            b = Classification.BoundaryGraph.ownerLabel (k := 9) i)) := by
  native_decide

private theorem b15Bit32_testBit24 :
    ∀ a b : Fin 24, (DiskCovering.N27.Lower.NativeKernel.b15Bit32 a.val).toNat.testBit b.val = decide (a = b) := by
  native_decide

private theorem b15AddTri_spec (adj : Array UInt32) (hsz : adj.size = 24) (c0 c1 c2 : Fin 24) :
    (DiskCovering.N27.Lower.NativeKernel.b15AddTri adj c0.val c1.val c2.val).size = 24 ∧
    ∀ a b : Fin 24,
      DiskCovering.N27.Lower.NativeKernel.b15HasBit32 (DiskCovering.N27.Lower.NativeKernel.b15AddTri adj c0.val c1.val c2.val)[a.val]! b.val =
        (DiskCovering.N27.Lower.NativeKernel.b15HasBit32 adj[a.val]! b.val ||
          ((a == c0 || a == c1 || a == c2) && (b == c0 || b == c1 || b == c2))) := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15AddTri
  dsimp only
  set tri := DiskCovering.N27.Lower.NativeKernel.b15Bit32 c0.val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 c1.val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 c2.val
  set adj1 := adj.set! c0.val (adj[c0.val]! ||| tri)
  set adj2 := adj1.set! c1.val (adj1[c1.val]! ||| tri)
  have h1 : adj1.size = 24 := by simp [adj1, hsz]
  have h2 : adj2.size = 24 := by simp [adj2, h1]
  refine ⟨by simp [h2], fun a b => ?_⟩
  rw [b15HasBit32_eq_testBit, b15HasBit32_eq_testBit]
  have htri : tri.toNat.testBit b.val = (b == c0 || b == c1 || b == c2) := by
    rw [Bool.eq_iff_iff]
    simp only [tri, mask_or_testBit, b15Bit32_testBit24, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq]
    constructor <;> (rintro ((rfl | rfl) | rfl) <;> simp)
  rw [array_set_get adj2 c2.val a.val _ (by rw [h2]; exact a.isLt)]
  by_cases ha2 : c2.val = a.val
  · have h2e : a = c2 := Fin.ext ha2.symm
    subst h2e
    simp only [↓reduceIte, mask_or_testBit, htri, beq_self_eq_true, Bool.or_true, Bool.true_and]
    rw [array_set_get adj1 c1.val a.val _ (by rw [h1]; exact a.isLt)]
    by_cases ha1 : c1.val = a.val
    · simp only [ha1, ↓reduceIte, mask_or_testBit, htri]
      rw [array_set_get adj c0.val a.val _ (by rw [hsz]; exact a.isLt)]
      by_cases ha0 : c0.val = a.val
      · simp only [ha0, ↓reduceIte, mask_or_testBit, htri]
        cases adj[a.val]!.toNat.testBit b.val <;> cases (b == c0 || b == c1 || b == a) <;> rfl
      · simp only [ha0, ↓reduceIte]
        cases adj[a.val]!.toNat.testBit b.val <;> cases (b == c0 || b == c1 || b == a) <;> rfl
    · simp only [ha1, ↓reduceIte]
      rw [array_set_get adj c0.val a.val _ (by rw [hsz]; exact a.isLt)]
      by_cases ha0 : c0.val = a.val
      · simp only [ha0, ↓reduceIte, mask_or_testBit, htri]
        cases adj[a.val]!.toNat.testBit b.val <;> cases (b == c0 || b == c1 || b == a) <;> rfl
      · simp only [ha0, ↓reduceIte]
  · simp only [ha2, ↓reduceIte]
    rw [array_set_get adj1 c1.val a.val _ (by rw [h1]; exact a.isLt)]
    by_cases ha1 : c1.val = a.val
    · have h1e : a = c1 := Fin.ext ha1.symm
      subst h1e
      simp only [↓reduceIte, mask_or_testBit, htri, beq_self_eq_true, Bool.or_true, Bool.true_or,
        Bool.true_and]
      rw [array_set_get adj c0.val a.val _ (by rw [hsz]; exact a.isLt)]
      by_cases ha0 : c0.val = a.val
      · simp only [ha0, ↓reduceIte, mask_or_testBit, htri]
        cases adj[a.val]!.toNat.testBit b.val <;> cases (b == c0 || b == a || b == c2) <;> rfl
      · simp only [ha0, ↓reduceIte]
    · simp only [ha1, ↓reduceIte]
      rw [array_set_get adj c0.val a.val _ (by rw [hsz]; exact a.isLt)]
      by_cases ha0 : c0.val = a.val
      · have h0e : a = c0 := Fin.ext ha0.symm
        subst h0e
        simp only [↓reduceIte, mask_or_testBit, htri, beq_self_eq_true, Bool.true_or, Bool.true_and]
      · have hne0 : a ≠ c0 := fun h => ha0 (congrArg Fin.val h.symm)
        have hne1 : a ≠ c1 := fun h => ha1 (congrArg Fin.val h.symm)
        have hne2 : a ≠ c2 := fun h => ha2 (congrArg Fin.val h.symm)
        simp [ha0, hne0, hne1, hne2]

private theorem b15BuildAdj_spec (u : Support) (a b : Fin 24) :
    DiskCovering.N27.Lower.NativeKernel.b15HasBit32
      (DiskCovering.N27.Lower.NativeKernel.b15BuildAdj (u 0).val (u 1).val (u 2).val (u 3).val
        (u 4).val (u 5).val (u 6).val (u 7).val (u 8).val)[a.val]! b.val = true ↔
      (DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph u).Related a b := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15BuildAdj
  have hsz0 : DiskCovering.N27.Lower.NativeKernel.b15OwnerCycleBase.size = 24 := by decide
  have s0 := b15AddTri_spec DiskCovering.N27.Lower.NativeKernel.b15OwnerCycleBase hsz0 16 15 (Classification.BoundaryGraph.ownerLabel (k := 9) (u 0))
  have s1 := b15AddTri_spec _ s0.1 17 16 (Classification.BoundaryGraph.ownerLabel (k := 9) (u 1))
  have s2 := b15AddTri_spec _ s1.1 18 17 (Classification.BoundaryGraph.ownerLabel (k := 9) (u 2))
  have s3 := b15AddTri_spec _ s2.1 19 18 (Classification.BoundaryGraph.ownerLabel (k := 9) (u 3))
  have s4 := b15AddTri_spec _ s3.1 20 19 (Classification.BoundaryGraph.ownerLabel (k := 9) (u 4))
  have s5 := b15AddTri_spec _ s4.1 21 20 (Classification.BoundaryGraph.ownerLabel (k := 9) (u 5))
  have s6 := b15AddTri_spec _ s5.1 22 21 (Classification.BoundaryGraph.ownerLabel (k := 9) (u 6))
  have s7 := b15AddTri_spec _ s6.1 23 22 (Classification.BoundaryGraph.ownerLabel (k := 9) (u 7))
  have s8 := b15AddTri_spec _ s7.1 15 23 (Classification.BoundaryGraph.ownerLabel (k := 9) (u 8))
  change DiskCovering.N27.Lower.NativeKernel.b15HasBit32
    (DiskCovering.N27.Lower.NativeKernel.b15AddTri (DiskCovering.N27.Lower.NativeKernel.b15AddTri (DiskCovering.N27.Lower.NativeKernel.b15AddTri
      (DiskCovering.N27.Lower.NativeKernel.b15AddTri (DiskCovering.N27.Lower.NativeKernel.b15AddTri (DiskCovering.N27.Lower.NativeKernel.b15AddTri
        (DiskCovering.N27.Lower.NativeKernel.b15AddTri (DiskCovering.N27.Lower.NativeKernel.b15AddTri
          (DiskCovering.N27.Lower.NativeKernel.b15AddTri DiskCovering.N27.Lower.NativeKernel.b15OwnerCycleBase
            (16 : Fin 24).val (15 : Fin 24).val (Classification.BoundaryGraph.ownerLabel (k := 9) (u 0)).val)
          (17 : Fin 24).val (16 : Fin 24).val (Classification.BoundaryGraph.ownerLabel (k := 9) (u 1)).val)
        (18 : Fin 24).val (17 : Fin 24).val (Classification.BoundaryGraph.ownerLabel (k := 9) (u 2)).val)
      (19 : Fin 24).val (18 : Fin 24).val (Classification.BoundaryGraph.ownerLabel (k := 9) (u 3)).val)
    (20 : Fin 24).val (19 : Fin 24).val (Classification.BoundaryGraph.ownerLabel (k := 9) (u 4)).val)
    (21 : Fin 24).val (20 : Fin 24).val (Classification.BoundaryGraph.ownerLabel (k := 9) (u 5)).val)
    (22 : Fin 24).val (21 : Fin 24).val (Classification.BoundaryGraph.ownerLabel (k := 9) (u 6)).val)
    (23 : Fin 24).val (22 : Fin 24).val (Classification.BoundaryGraph.ownerLabel (k := 9) (u 7)).val)
    (15 : Fin 24).val (23 : Fin 24).val (Classification.BoundaryGraph.ownerLabel (k := 9) (u 8)).val)[a.val]! b.val = true ↔ _
  rw [s8.2 a b, s7.2 a b, s6.2 a b, s5.2 a b, s4.2 a b, s3.2 a b, s2.2 a b, s1.2 a b, s0.2 a b,
      b15OwnerCycleBase_spec a b]
  simp only [DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.Related, DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph, Classification.BoundaryGraph.edge_iff,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have htri (j : Fin 9) :
      (∃ s t : Fin 3, a = Classification.BoundaryGraph.corner u j s ∧ b = Classification.BoundaryGraph.corner u j t) ↔
      (a = Classification.BoundaryGraph.shellLabel (b := 15) (finRotate 9 j) ∨
        a = Classification.BoundaryGraph.shellLabel (b := 15) j ∨ a = Classification.BoundaryGraph.ownerLabel (k := 9) (u j)) ∧
      (b = Classification.BoundaryGraph.shellLabel (b := 15) (finRotate 9 j) ∨
        b = Classification.BoundaryGraph.shellLabel (b := 15) j ∨ b = Classification.BoundaryGraph.ownerLabel (k := 9) (u j)) := by
    constructor
    · rintro ⟨s, t, rfl, rfl⟩
      constructor <;> (fin_cases s <;> fin_cases t <;> simp [Classification.BoundaryGraph.corner])
    · rintro ⟨ha, hb⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact ⟨0, 0, rfl, rfl⟩
      · exact ⟨0, 1, rfl, rfl⟩
      · exact ⟨0, 2, rfl, rfl⟩
      · exact ⟨1, 0, rfl, rfl⟩
      · exact ⟨1, 1, rfl, rfl⟩
      · exact ⟨1, 2, rfl, rfl⟩
      · exact ⟨2, 0, rfl, rfl⟩
      · exact ⟨2, 1, rfl, rfl⟩
      · exact ⟨2, 2, rfl, rfl⟩
  have hsh :
      Classification.BoundaryGraph.shellLabel (b := 15) (finRotate 9 0) = (16 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (0 : Fin 9) = (15 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (finRotate 9 1) = (17 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (1 : Fin 9) = (16 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (finRotate 9 2) = (18 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (2 : Fin 9) = (17 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (finRotate 9 3) = (19 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (3 : Fin 9) = (18 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (finRotate 9 4) = (20 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (4 : Fin 9) = (19 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (finRotate 9 5) = (21 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (5 : Fin 9) = (20 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (finRotate 9 6) = (22 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (6 : Fin 9) = (21 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (finRotate 9 7) = (23 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (7 : Fin 9) = (22 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (finRotate 9 8) = (15 : Fin 24) ∧
      Classification.BoundaryGraph.shellLabel (b := 15) (8 : Fin 9) = (23 : Fin 24) := by
    decide
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, false_or, ne_eq, not_false_eq_true, true_and]
    constructor
    · intro h
      rcases h with (((((((((hown | h0) | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8)
      · exact Or.inl hown
      · exact Or.inr ⟨0, (htri 0).mpr (by simpa [hsh, or_assoc] using h0)⟩
      · exact Or.inr ⟨1, (htri 1).mpr (by simpa [hsh, or_assoc] using h1)⟩
      · exact Or.inr ⟨2, (htri 2).mpr (by simpa [hsh, or_assoc] using h2)⟩
      · exact Or.inr ⟨3, (htri 3).mpr (by simpa [hsh, or_assoc] using h3)⟩
      · exact Or.inr ⟨4, (htri 4).mpr (by simpa [hsh, or_assoc] using h4)⟩
      · exact Or.inr ⟨5, (htri 5).mpr (by simpa [hsh, or_assoc] using h5)⟩
      · exact Or.inr ⟨6, (htri 6).mpr (by simpa [hsh, or_assoc] using h6)⟩
      · exact Or.inr ⟨7, (htri 7).mpr (by simpa [hsh, or_assoc] using h7)⟩
      · exact Or.inr ⟨8, (htri 8).mpr (by simpa [hsh, or_assoc] using h8)⟩
    · rintro (hown | ⟨j, hj⟩)
      · left; left; left; left; left; left; left; left; left; exact hown
      · have hj' := (htri j).mp hj
        fin_cases j
        · left; left; left; left; left; left; left; left; right; simpa [hsh, or_assoc] using hj'
        · left; left; left; left; left; left; left; right; simpa [hsh, or_assoc] using hj'
        · left; left; left; left; left; left; right; simpa [hsh, or_assoc] using hj'
        · left; left; left; left; left; right; simpa [hsh, or_assoc] using hj'
        · left; left; left; left; right; simpa [hsh, or_assoc] using hj'
        · left; left; left; right; simpa [hsh, or_assoc] using hj'
        · left; left; right; simpa [hsh, or_assoc] using hj'
        · left; right; simpa [hsh, or_assoc] using hj'
        · right; simpa [hsh, or_assoc] using hj'

/-! ### Source and survivor checker bridges -/

private theorem b15SearchAux_eq (t : Table) (code : Nat) (fuel lo hi : Nat) :
    DiskCovering.N27.Lower.NativeKernel.b15SearchAux t.codes code fuel lo hi = t.search code fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ f ih =>
    unfold DiskCovering.N27.Lower.NativeKernel.b15SearchAux Table.search
    split
    · dsimp only; split <;> exact ih _ _
    · rfl

private theorem bool_bne_eq (a b : Bool) : (a != b) = decide (a ≠ b) := by
  cases a <;> cases b <;> decide

private theorem b15CheckAnchorsAux_iff (rods : Array (Nat × Nat))
    (r0 s : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (center : Fin 24 → Fin 24) (u : Support) (k : Nat) :
    DiskCovering.N27.Lower.NativeKernel.b15CheckAnchorsAux rods
      r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
      (r0.ownerReverse != s.ownerReverse) (DiskCovering.N27.Lower.NativeKernel.b15Owner r0.ownerReverse r0.ownerBase.val s.ownerBase.val)
      (Array.ofFn (fun i : Fin 24 => (center i).val)) k = true ↔
    ∀ (idx : Nat) (hidx : idx < rods.size), k ≤ idx →
      let (i, v) := rods[idx]
      ∃ j : Fin 15, i = j.val ∧
        let mapping := sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x)) (fun _ _ => 0)
        let g := (DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph u).reframe (frame (compose r0 s))
        mapping.center v = g.owner j 0 ∨ mapping.center v = g.owner j 1 := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15CheckAnchorsAux
  split
  · rename_i hk
    dsimp only
    rcases hr : rods[k] with ⟨i, v⟩
    have ih := b15CheckAnchorsAux_iff rods r0 s center u (k + 1)
    by_cases hi : i < 15
    · simp only [hi, ↓reduceIte]
      have hoRev : (r0.ownerReverse != s.ownerReverse) = (compose r0 s).ownerReverse :=
        bool_bne_eq r0.ownerReverse s.ownerReverse
      have hoBase : DiskCovering.N27.Lower.NativeKernel.b15Owner r0.ownerReverse r0.ownerBase.val s.ownerBase.val =
          (compose r0 s).ownerBase.val := rfl
      let jf : Fin 15 := ⟨i, hi⟩
      have ha0 : DiskCovering.N27.Lower.NativeKernel.b15Anchor (r0.ownerReverse != s.ownerReverse)
          (DiskCovering.N27.Lower.NativeKernel.b15Owner r0.ownerReverse r0.ownerBase.val s.ownerBase.val) i =
          (anchor (compose r0 s) jf).val := by
        rw [hoRev, hoBase]; exact b15Anchor_eq (compose r0 s) jf
      have ha1 : (if (anchor (compose r0 s) jf).val + 1 == 15 then 0
          else (anchor (compose r0 s) jf).val + 1) =
          (finRotate 15 (anchor (compose r0 s) jf)).val := by
        have hlt := (anchor (compose r0 s) jf).isLt
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
        by_cases h14 : (anchor (compose r0 s) jf).val + 1 = 15
        · simp [h14]
        · have hne14 : (anchor (compose r0 s) jf).val ≠ 14 := by omega
          simp only [beq_iff_eq, h14, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega)]
      have hcv : (if v < 24 then
          DiskCovering.N27.Lower.NativeKernel.b15Center r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
            ((Array.ofFn (fun x : Fin 24 => (center x).val))[v]!) else 0) =
          ((sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x)) (fun _ _ => 0)).center v).val := by
        by_cases hv : v < 24
        · simp only [hv, ↓reduceIte, sourceMap, ↓reduceDIte]
          rw [getElem!_pos (Array.ofFn (fun x : Fin 24 => (center x).val)) v (by simp [hv]),
            Array.getElem_ofFn]
          exact b15Center_eq r0 (center ⟨v, hv⟩)
        · simp [hv, sourceMap]
      rw [ha0, ha1, hcv]
      set stepB : Bool :=
        ((sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x)) (fun _ _ => 0)).center v).val ==
          (anchor (compose r0 s) jf).val ||
        ((sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x)) (fun _ _ => 0)).center v).val ==
          (finRotate 15 (anchor (compose r0 s) jf)).val
      have hstep : stepB = true ↔
          ∃ j : Fin 15, i = j.val ∧
            let mapping := sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x)) (fun _ _ => 0)
            let g := (DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph u).reframe (frame (compose r0 s))
            mapping.center v = g.owner j 0 ∨ mapping.center v = g.owner j 1 := by
        simp only [stepB, Bool.or_eq_true, beq_iff_eq]
        constructor
        · intro h
          refine ⟨jf, rfl, ?_⟩
          rcases h with h | h
          · left; apply Fin.ext; exact h
          · right; apply Fin.ext; exact h
        · rintro ⟨j, hj, h⟩
          have hje : j = jf := Fin.ext hj.symm
          subst hje
          rcases h with h | h
          · left; exact congrArg Fin.val h
          · right; exact congrArg Fin.val h
      cases hcond : stepB
      · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
        intro hall
        have hk0 := hall k hk le_rfl
        rw [hr] at hk0
        have ht := hstep.mpr hk0
        rw [hcond] at ht; cases ht
      · simp only [↓reduceIte, ih]
        have hcur := hstep.mp hcond
        constructor
        · intro hrest idx hidx hle
          rcases Nat.eq_or_lt_of_le hle with rfl | hgt
          · rw [hr]; exact hcur
          · exact hrest idx hidx hgt
        · intro hall idx hidx hgt
          exact hall idx hidx (by omega)
    · simp only [hi, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro hall
      have hk0 := hall k hk le_rfl
      rw [hr] at hk0
      rcases hk0 with ⟨j, rfl, _⟩
      exact hi j.isLt
  · rename_i hk
    simp only [true_iff]
    intro idx hidx hle; omega
termination_by rods.size - k

private theorem b15CheckFaceRodsAux_iff (rods : Array (Nat × Nat))
    (r0 : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (center : Fin 24 → Fin 24) (image : Fin 9 → Fin 3 → Fin 24)
    (k : Nat) :
    DiskCovering.N27.Lower.NativeKernel.b15CheckFaceRodsAux rods
      r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
      (Array.ofFn (fun i : Fin 24 => (center i).val)) (compileImages image) k = true ↔
    ∀ (idx : Nat) (hidx : idx < rods.size), k ≤ idx →
      let (f, v) := rods[idx]
      let mapping := sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x))
        (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (image f j))
      ∃ j : Fin 3, mapping.center v = mapping.image f j := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15CheckFaceRodsAux
  split
  · rename_i hk
    dsimp only
    rcases hr : rods[k] with ⟨f, v⟩
    have hcv : (if v < 24 then
        DiskCovering.N27.Lower.NativeKernel.b15Center r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
          ((Array.ofFn (fun x : Fin 24 => (center x).val))[v]!) else 0) =
        ((sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x))
          (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (image f j))).center v).val := by
      by_cases hv : v < 24
      · simp only [hv, ↓reduceIte, sourceMap, ↓reduceDIte]
        rw [getElem!_pos (Array.ofFn (fun x : Fin 24 => (center x).val)) v (by simp [hv]),
          Array.getElem_ofFn]
        exact b15Center_eq r0 (center ⟨v, hv⟩)
      · simp [hv, sourceMap]
    rw [hcv]
    set stepB : Bool :=
      if f < 9 then
        let im0 := DiskCovering.N27.Lower.NativeKernel.b15Center r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
          ((compileImages image)[f * 3]!)
        let im1 := DiskCovering.N27.Lower.NativeKernel.b15Center r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
          ((compileImages image)[f * 3 + 1]!)
        let im2 := DiskCovering.N27.Lower.NativeKernel.b15Center r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
          ((compileImages image)[f * 3 + 2]!)
        ((sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x))
          (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (image f j))).center v).val == im0 ||
        ((sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x))
          (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (image f j))).center v).val == im1 ||
        ((sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x))
          (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (image f j))).center v).val == im2
      else
        ((sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x))
          (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (image f j))).center v).val == 0
    have hstep : stepB = true ↔
        let mapping := sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x))
          (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (image f j))
        ∃ j : Fin 3, mapping.center v = mapping.image f j := by
      dsimp only [stepB]
      by_cases hf : f < 9
      · simp only [hf, ↓reduceIte]
        let ff : Fin 9 := ⟨f, hf⟩
        have h0 : (compileImages image)[f * 3]! = (image ff 0).val := by
          simpa using compileImages_get image ff 0
        have h1 : (compileImages image)[f * 3 + 1]! = (image ff 1).val :=
          compileImages_get image ff 1
        have h2 : (compileImages image)[f * 3 + 2]! = (image ff 2).val :=
          compileImages_get image ff 2
        rw [h0, h1, h2, b15Center_eq r0, b15Center_eq r0, b15Center_eq r0]
        simp only [Bool.or_eq_true, beq_iff_eq, sourceMap, hf, ↓reduceDIte]
        constructor
        · rintro ((h | h) | h)
          · exact ⟨0, Fin.ext h⟩
          · exact ⟨1, Fin.ext h⟩
          · exact ⟨2, Fin.ext h⟩
        · rintro ⟨j, hj⟩
          fin_cases j
          · left; left; exact congrArg Fin.val hj
          · left; right; exact congrArg Fin.val hj
          · right; exact congrArg Fin.val hj
      · simp only [hf, ↓reduceIte, beq_iff_eq, sourceMap, ↓reduceDIte]
        constructor
        · intro h; exact ⟨0, Fin.ext h⟩
        · rintro ⟨_, hj⟩; exact congrArg Fin.val hj
    have ih := b15CheckFaceRodsAux_iff rods r0 center image (k + 1)
    change (if stepB then DiskCovering.N27.Lower.NativeKernel.b15CheckFaceRodsAux rods r0.ownerReverse r0.ownerBase.val
      r0.shellReverse r0.shellBase.val (Array.ofFn (fun i : Fin 24 => (center i).val))
      (compileImages image) (k + 1) else false) = true ↔ _
    cases hcond : stepB
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      have hk0 := hall k hk le_rfl
      rw [hr] at hk0
      have ht := hstep.mpr hk0
      rw [hcond] at ht; cases ht
    · simp only [↓reduceIte, ih]
      have hcur := hstep.mp hcond
      constructor
      · intro hrest idx hidx hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · rw [hr]; exact hcur
        · exact hrest idx hidx hgt
      · intro hall idx hidx hgt
        exact hall idx hidx (by omega)
  · rename_i hk
    simp only [true_iff]
    intro idx hidx hle; omega
termination_by rods.size - k

private theorem graph_related_symm (u : Support) {a b : Fin 24}
    (h : (DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph u).Related a b) :
    (DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph u).Related b a := by
  rcases h with rfl | he
  · exact Or.inl rfl
  · right
    simp only [DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph, Classification.BoundaryGraph.edge_iff] at he ⊢
    refine ⟨he.1.symm, ?_⟩
    rcases he.2 with ⟨i, h1 | h2⟩ | ⟨j, s, t, ha, hb⟩
    · exact Or.inl ⟨i, Or.inr ⟨h1.2, h1.1⟩⟩
    · exact Or.inl ⟨i, Or.inl ⟨h2.2, h2.1⟩⟩
    · exact Or.inr ⟨j, t, s, hb, ha⟩

private theorem b15CheckActiveFacesAux_iff (faces : Array Nat) (u : Support)
    (r0 s : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (center : Fin 24 → Fin 24) (image : Fin 9 → Fin 3 → Fin 24)
    (k : Nat) :
    DiskCovering.N27.Lower.NativeKernel.b15CheckActiveFacesAux faces
      (DiskCovering.N27.Lower.NativeKernel.b15BuildAdj (u 0).val (u 1).val (u 2).val (u 3).val
        (u 4).val (u 5).val (u 6).val (u 7).val (u 8).val)
      r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
      (compileImages image) k = true ↔
    ∀ (idx : Nat) (hidx : idx < faces.size), k ≤ idx →
      let f := faces[idx]
      let mapping := sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x))
        (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (image f j))
      let g := (DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph u).reframe (frame (compose r0 s))
      ∀ i j : Fin 3, g.Related (mapping.image f i) (mapping.image f j) := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15CheckActiveFacesAux
  split
  · rename_i hk
    dsimp only
    set f := faces[k]
    set adj := DiskCovering.N27.Lower.NativeKernel.b15BuildAdj (u 0).val (u 1).val (u 2).val (u 3).val
      (u 4).val (u 5).val (u 6).val (u 7).val (u 8).val
    set stepB : Bool :=
      if f < 9 then
        let im0 := DiskCovering.N27.Lower.NativeKernel.b15Center r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
          ((compileImages image)[f * 3]!)
        let im1 := DiskCovering.N27.Lower.NativeKernel.b15Center r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
          ((compileImages image)[f * 3 + 1]!)
        let im2 := DiskCovering.N27.Lower.NativeKernel.b15Center r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
          ((compileImages image)[f * 3 + 2]!)
        DiskCovering.N27.Lower.NativeKernel.b15HasBit32 adj[im0]! im1 &&
        DiskCovering.N27.Lower.NativeKernel.b15HasBit32 adj[im0]! im2 &&
        DiskCovering.N27.Lower.NativeKernel.b15HasBit32 adj[im1]! im2
      else true
    have hstep : stepB = true ↔
        let mapping := sourceMap (fun x => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (center x))
          (fun f j => DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.center r0 (image f j))
        let g := (DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph u).reframe (frame (compose r0 s))
        ∀ i j : Fin 3, g.Related (mapping.image f i) (mapping.image f j) := by
      dsimp only [stepB]
      by_cases hf : f < 9
      · simp only [hf, ↓reduceIte]
        let ff : Fin 9 := ⟨f, hf⟩
        have h0 : (compileImages image)[f * 3]! = (image ff 0).val := by
          simpa using compileImages_get image ff 0
        have h1 : (compileImages image)[f * 3 + 1]! = (image ff 1).val :=
          compileImages_get image ff 1
        have h2 : (compileImages image)[f * 3 + 2]! = (image ff 2).val :=
          compileImages_get image ff 2
        rw [h0, h1, h2, b15Center_eq r0, b15Center_eq r0, b15Center_eq r0]
        simp only [Bool.and_eq_true, adj, b15BuildAdj_spec]
        constructor
        · rintro ⟨⟨h01, h02⟩, h12⟩ i j
          simp only [DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.Related, DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.reframe,
            sourceMap, hf, ↓reduceDIte]
          fin_cases i <;> fin_cases j
          · exact Or.inl rfl
          · exact h01
          · exact h02
          · exact graph_related_symm u h01
          · exact Or.inl rfl
          · exact h12
          · exact graph_related_symm u h02
          · exact graph_related_symm u h12
          · exact Or.inl rfl
        · intro hall
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simpa [DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.Related, DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.reframe, sourceMap, hf] using hall 0 1
          · simpa [DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.Related, DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.reframe, sourceMap, hf] using hall 0 2
          · simpa [DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.Related, DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.reframe, sourceMap, hf] using hall 1 2
      · simp only [hf, ↓reduceIte, true_iff]
        intro i j
        simp only [sourceMap, hf, ↓reduceDIte, DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph.Related]
        exact Or.inl trivial
    have ih := b15CheckActiveFacesAux_iff faces u r0 s center image (k + 1)
    change (if stepB then DiskCovering.N27.Lower.NativeKernel.b15CheckActiveFacesAux faces adj
      r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val (compileImages image) (k + 1)
      else false) = true ↔ _
    cases hcond : stepB
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      have ht := hstep.mpr (hall k hk le_rfl)
      rw [hcond] at ht; cases ht
    · simp only [↓reduceIte]
      dsimp only [adj]
      rw [ih]
      have hcur := hstep.mp hcond
      constructor
      · intro hrest idx hidx hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact hcur
        · exact hrest idx hidx hgt
      · intro hall idx hidx hgt
        exact hall idx hidx (by omega)
  · rename_i hk
    simp only [true_iff]
    intro idx hidx hle; omega
termination_by faces.size - k

private theorem b15CheckSource_iff (id : Fin 574) (r0 s : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data)
    (center : Fin 24 → Fin 24) (image : Fin 9 → Fin 3 → Fin 24) (u : Support) :
    DiskCovering.N27.Lower.NativeKernel.b15CheckSource (compileSource (Ordinary.Compact.Residual.B15Ordinary.Sources.data id))
      r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
      s.ownerReverse s.ownerBase.val
      (Array.ofFn (fun i : Fin 24 => (center i).val)) (compileImages image)
      (u 0).val (u 1).val (u 2).val (u 3).val (u 4).val (u 5).val (u 6).val (u 7).val (u 8).val = true ↔
    (rodBaseCompatible (Ordinary.Compact.Residual.B15Ordinary.Sources.data id) = true ∧
      ((Case.source id s center image).transport r0).check u = true) := by
  set d := Ordinary.Compact.Residual.B15Ordinary.Sources.data id
  unfold DiskCovering.N27.Lower.NativeKernel.b15CheckSource
  simp only [DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.transport, DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.check, DiskCovering.N27.Lower.Residual.SourceGraphMap.Map.check, Bool.and_eq_true,
    decide_eq_true_eq]
  cases hcomp : rodBaseCompatible d
  · simp [compileSource, hcomp]
  · cases hdc : d.check with
    | false =>
      simp [compileSource, hdc, hcomp]
    | true =>
      simp only [compileSource, hdc, hcomp, Bool.and_self, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, true_and]
      have hanc := b15CheckAnchorsAux_iff (compileSource d).anchorRods r0 s center u 0
      have hfac := b15CheckFaceRodsAux_iff (compileSource d).faceRods r0 center image 0
      have hact := b15CheckActiveFacesAux_iff (compileSource d).activeFaces u r0 s center image 0
      change (if !DiskCovering.N27.Lower.NativeKernel.b15CheckAnchorsAux (compileSource d).anchorRods _ _ _ _ _ _ _ 0 then false
        else if !DiskCovering.N27.Lower.NativeKernel.b15CheckFaceRodsAux (compileSource d).faceRods _ _ _ _ _ _ 0 then false
        else DiskCovering.N27.Lower.NativeKernel.b15CheckActiveFacesAux (compileSource d).activeFaces _ _ _ _ _ _ 0) = true ↔ _
      have hcomb :
          (if !DiskCovering.N27.Lower.NativeKernel.b15CheckAnchorsAux (compileSource d).anchorRods
              r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
              (r0.ownerReverse != s.ownerReverse)
              (DiskCovering.N27.Lower.NativeKernel.b15Owner r0.ownerReverse r0.ownerBase.val s.ownerBase.val)
              (Array.ofFn (fun i : Fin 24 => (center i).val)) 0 then false
           else if !DiskCovering.N27.Lower.NativeKernel.b15CheckFaceRodsAux (compileSource d).faceRods
              r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
              (Array.ofFn (fun i : Fin 24 => (center i).val)) (compileImages image) 0 then false
           else DiskCovering.N27.Lower.NativeKernel.b15CheckActiveFacesAux (compileSource d).activeFaces
              (DiskCovering.N27.Lower.NativeKernel.b15BuildAdj (u 0).val (u 1).val (u 2).val (u 3).val
                (u 4).val (u 5).val (u 6).val (u 7).val (u 8).val)
              r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
              (compileImages image) 0) = true ↔
          (DiskCovering.N27.Lower.NativeKernel.b15CheckAnchorsAux (compileSource d).anchorRods
              r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
              (r0.ownerReverse != s.ownerReverse)
              (DiskCovering.N27.Lower.NativeKernel.b15Owner r0.ownerReverse r0.ownerBase.val s.ownerBase.val)
              (Array.ofFn (fun i : Fin 24 => (center i).val)) 0 = true ∧
           DiskCovering.N27.Lower.NativeKernel.b15CheckFaceRodsAux (compileSource d).faceRods
              r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
              (Array.ofFn (fun i : Fin 24 => (center i).val)) (compileImages image) 0 = true ∧
           DiskCovering.N27.Lower.NativeKernel.b15CheckActiveFacesAux (compileSource d).activeFaces
              (DiskCovering.N27.Lower.NativeKernel.b15BuildAdj (u 0).val (u 1).val (u 2).val (u 3).val
                (u 4).val (u 5).val (u 6).val (u 7).val (u 8).val)
              r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
              (compileImages image) 0 = true) := by
        cases DiskCovering.N27.Lower.NativeKernel.b15CheckAnchorsAux _ _ _ _ _ _ _ _ 0 <;>
          cases DiskCovering.N27.Lower.NativeKernel.b15CheckFaceRodsAux _ _ _ _ _ _ _ 0 <;> simp
      rw [hcomb, hanc, hfac, hact]
      have hmem_anc (p : Nat × Nat) :
          (∃ (idx : Nat) (hidx : idx < (compileSource d).anchorRods.size), (compileSource d).anchorRods[idx] = p) ↔
          ∃ e : d.Rod, d.Required e ∧ d.geometry.rods.get e = (.anchor p.1, p.2) := by
        rw [← Array.mem_iff_getElem]
        simp only [compileSource, List.mem_toArray, List.mem_filterMap, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨e, he, hm⟩
          rcases hr : d.geometry.rods.get e with ⟨hub, v⟩
          rw [hr] at hm
          cases hub with
          | anchor i =>
            injection hm with hp
            subst hp
            exact ⟨e, he, hr⟩
          | face f => simp at hm
        · rintro ⟨e, he, hr⟩
          exact ⟨e, he, by rw [hr]⟩
      have hmem_fac (p : Nat × Nat) :
          (∃ (idx : Nat) (hidx : idx < (compileSource d).faceRods.size), (compileSource d).faceRods[idx] = p) ↔
          ∃ e : d.Rod, d.Required e ∧ d.geometry.rods.get e = (.face p.1, p.2) := by
        rw [← Array.mem_iff_getElem]
        simp only [compileSource, List.mem_toArray, List.mem_filterMap, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨e, he, hm⟩
          rcases hr : d.geometry.rods.get e with ⟨hub, v⟩
          rw [hr] at hm
          cases hub with
          | anchor i => simp at hm
          | face f =>
            injection hm with hp
            subst hp
            exact ⟨e, he, hr⟩
        · rintro ⟨e, he, hr⟩
          exact ⟨e, he, by rw [hr]⟩
      have hmem_act (f : Nat) :
          (∃ (idx : Nat) (hidx : idx < (compileSource d).activeFaces.size), (compileSource d).activeFaces[idx] = f) ↔
          ∃ e : d.Rod, d.Required e ∧ (d.geometry.rods.get e).1 = .face f := by
        rw [← Array.mem_iff_getElem]
        simp only [compileSource, List.mem_toArray, List.mem_eraseDups, List.mem_map]
        constructor
        · rintro ⟨p, hp, rfl⟩
          have hfp : p ∈ (compileSource d).faceRods := by simpa [compileSource] using hp
          obtain ⟨idx, hidx, hpe⟩ := Array.mem_iff_getElem.mp hfp
          obtain ⟨e, he, hr⟩ := (hmem_fac p).mp ⟨idx, hidx, hpe⟩
          exact ⟨e, he, by rw [hr]⟩
        · rintro ⟨e, he, hr⟩
          rcases hget : d.geometry.rods.get e with ⟨hub, v⟩
          rw [hget] at hr
          dsimp only at hr
          subst hr
          obtain ⟨idx, hidx, hpe⟩ := (hmem_fac (f, v)).mpr ⟨e, he, hget⟩
          have hmem : (f, v) ∈ (compileSource d).faceRods := Array.mem_iff_getElem.mpr ⟨idx, hidx, hpe⟩
          exact ⟨(f, v), by simpa [compileSource] using hmem, rfl⟩
      unfold DiskCovering.N27.Lower.Residual.SourceGraphMap.Map.Valid
      constructor
      · rintro ⟨hA, hF, hAct⟩ e he
        rcases hr : d.geometry.rods.get e with ⟨hub, v⟩
        cases hub with
        | anchor i =>
          obtain ⟨idx, hidx, hpe⟩ := (hmem_anc (i, v)).mpr ⟨e, he, hr⟩
          have h := hA idx hidx (Nat.zero_le _)
          rw [hpe] at h
          exact h
        | face f =>
          obtain ⟨idx, hidx, hpe⟩ := (hmem_fac (f, v)).mpr ⟨e, he, hr⟩
          have hf1 := hF idx hidx (Nat.zero_le _)
          rw [hpe] at hf1
          obtain ⟨idx2, hidx2, hfe2⟩ := (hmem_act f).mpr ⟨e, he, by rw [hr]⟩
          have hf2 := hAct idx2 hidx2 (Nat.zero_le _)
          rw [hfe2] at hf2
          exact ⟨hf1, hf2⟩
      · intro hval
        refine ⟨?_, ?_, ?_⟩
        · intro idx hidx _
          rcases hp : (compileSource d).anchorRods[idx] with ⟨i, v⟩
          obtain ⟨e, he, hr⟩ := (hmem_anc (i, v)).mp ⟨idx, hidx, hp⟩
          have h := hval e he
          rw [hr] at h
          exact h
        · intro idx hidx _
          rcases hp : (compileSource d).faceRods[idx] with ⟨f, v⟩
          obtain ⟨e, he, hr⟩ := (hmem_fac (f, v)).mp ⟨idx, hidx, hp⟩
          have h := hval e he
          rw [hr] at h
          exact h.1
        · intro idx hidx _
          set f := (compileSource d).activeFaces[idx]
          obtain ⟨e, he, hr⟩ := (hmem_act f).mp ⟨idx, hidx, rfl⟩
          rcases hget : d.geometry.rods.get e with ⟨hub, v⟩
          rw [hget] at hr
          dsimp only at hr
          subst hr
          have h := hval e he
          rw [hget] at h
          exact h.2

private theorem b15GetU_eq (u : Support) (j : Fin 9) :
    DiskCovering.N27.Lower.NativeKernel.b15GetU (u 0).val (u 1).val (u 2).val (u 3).val
      (u 4).val (u 5).val (u 6).val (u 7).val (u 8).val j.val = (u j).val := by
  fin_cases j <;> rfl

private theorem b15CheckSurvivorAux_iff (id : Fin 15) (rC : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (u : Support)
    (j : Nat) :
    DiskCovering.N27.Lower.NativeKernel.b15CheckSurvivorAux (compiledTargets[id.val]!)
      rC.ownerReverse rC.ownerBase.val rC.shellReverse rC.shellBase.val
      (u 0).val (u 1).val (u 2).val (u 3).val (u 4).val (u 5).val (u 6).val (u 7).val (u 8).val j = true ↔
    ∀ k : Fin 9, j ≤ k.val → u (edge rC k) = owner rC (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportTargets.support id k) := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15CheckSurvivorAux
  split
  · rename_i hj
    let jf : Fin 9 := ⟨j, hj⟩
    dsimp only
    rw [b15Edge_eq rC jf, b15GetU_eq u (edge rC jf), compiledTargets_get id jf,
        b15Owner_eq rC (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportTargets.support id jf)]
    have ih := b15CheckSurvivorAux_iff id rC u (j + 1)
    split
    · rename_i hcond
      have heq : u (edge rC jf) = owner rC (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportTargets.support id jf) :=
        Fin.ext (beq_iff_eq.mp hcond)
      rw [ih]
      constructor
      · intro hrest k hle
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact heq
        · exact hrest k hgt
      · intro hall k hgt
        exact hall k (by omega)
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (beq_iff_eq.mpr (congrArg Fin.val (hall jf le_rfl)))
  · rename_i hj
    simp only [true_iff]
    intro k hle; omega
termination_by 9 - j

private theorem b15CheckSurvivor_iff (id : Fin 15) (r0 s : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (u : Support) :
    DiskCovering.N27.Lower.NativeKernel.b15CheckSurvivor compiledTargets id.val
      r0.ownerReverse r0.ownerBase.val r0.shellReverse r0.shellBase.val
      s.ownerReverse s.ownerBase.val s.shellReverse s.shellBase.val
      (u 0).val (u 1).val (u 2).val (u 3).val (u 4).val (u 5).val (u 6).val (u 7).val (u 8).val = true ↔
    ((Case.survivor id s).transport r0).check u = true := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15CheckSurvivor
  simp only [DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.transport, DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.check, decide_eq_true_eq]
  have hoRev : (r0.ownerReverse != s.ownerReverse) = (compose r0 s).ownerReverse :=
    bool_bne_eq r0.ownerReverse s.ownerReverse
  have hsRev : (r0.shellReverse != s.shellReverse) = (compose r0 s).shellReverse :=
    bool_bne_eq r0.shellReverse s.shellReverse
  have hoBase : DiskCovering.N27.Lower.NativeKernel.b15Owner r0.ownerReverse r0.ownerBase.val s.ownerBase.val =
      (compose r0 s).ownerBase.val := rfl
  have hsBase : DiskCovering.N27.Lower.NativeKernel.b15Shell r0.shellReverse r0.shellBase.val s.shellBase.val =
      (compose r0 s).shellBase.val := rfl
  rw [hoRev, hsRev, hoBase, hsBase, b15CheckSurvivorAux_iff id (compose r0 s) u 0]
  unfold Relabels
  constructor
  · intro h k; exact h k (Nat.zero_le _)
  · intro h k _; exact h k

/-! ### Full code and block checker bridge -/

private theorem supportMask_props (u : Support) :
    let mask : UInt32 :=
      DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 0).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 1).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 2).val |||
      DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 3).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 4).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 5).val |||
      DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 6).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 7).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 8).val
    DiskCovering.N27.Lower.NativeKernel.b15Popcount15 mask = (Classification.SupportAccounting.used u).card ∧
    (DiskCovering.N27.Lower.NativeKernel.b15HitsEverySix mask = true ↔ Classification.SupportGap.HitsEverySix u) := by
  set mask : UInt32 :=
    DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 0).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 1).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 2).val |||
    DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 3).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 4).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 5).val |||
    DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 6).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 7).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 8).val
  have hmask_lt : mask.toNat < 32768 := by
    apply or_lt_32768 _ (bit32_lt_32768 (u 8))
    apply or_lt_32768 _ (bit32_lt_32768 (u 7))
    apply or_lt_32768 _ (bit32_lt_32768 (u 6))
    apply or_lt_32768 _ (bit32_lt_32768 (u 5))
    apply or_lt_32768 _ (bit32_lt_32768 (u 4))
    apply or_lt_32768 _ (bit32_lt_32768 (u 3))
    apply or_lt_32768 _ (bit32_lt_32768 (u 2))
    exact or_lt_32768 (bit32_lt_32768 (u 0)) (bit32_lt_32768 (u 1))
  have hmask_tb (x : Fin 15) : mask.toNat.testBit x.val = true ↔ x ∈ Classification.SupportAccounting.used u := by
    simp only [mask, mask_or_testBit, bit32_testBit, Bool.or_eq_true, decide_eq_true_eq,
      Classification.SupportAccounting.used, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
      · exact ⟨5, h⟩
      · exact ⟨6, h⟩
      · exact ⟨7, h⟩
      · exact ⟨8, h⟩
    · rintro ⟨j, rfl⟩
      fin_cases j
      · left; left; left; left; left; left; left; left; rfl
      · left; left; left; left; left; left; left; right; rfl
      · left; left; left; left; left; left; right; rfl
      · left; left; left; left; left; right; rfl
      · left; left; left; left; right; rfl
      · left; left; left; right; rfl
      · left; left; right; rfl
      · left; right; rfl
      · right; rfl
  constructor
  · rw [b15Popcount15_eq]
    apply congrArg Finset.card
    ext x
    simp [hmask_tb x]
  · rw [b15HitsEverySix_iff mask hmask_lt]
    unfold Classification.SupportGap.HitsEverySix
    apply forall_congr'; intro b
    constructor
    · rintro ⟨x, hx, hlo, hhi⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ((hmask_tb x).mp hx)
      exact ⟨j, hlo, hhi⟩
    · rintro ⟨j, hlo, hhi⟩
      exact ⟨u j, (hmask_tb (u j)).mpr (Finset.mem_image_of_mem u (Finset.mem_univ j)), hlo, hhi⟩

private theorem b15CheckCode_iff (t : Table) (code : Code) :
    DiskCovering.N27.Lower.NativeKernel.b15CheckCode (compileTable t) compiledSources compiledTargets code.val = true ↔
    (Valid (supportCode 0 code) →
      Classification.SupportGap.HitsEverySix (supportCode 0 code) →
      ∀ base : Fin 15, (t.entry code base).check (supportCode base code) = true) := by
  set u : Support := supportCode 0 code
  have hu0 : (u 0).val = 0 := by simp [u, supportCode, support_zero]
  have hstep_val (i : Fin 8) :
      (u i.succ).val = DiskCovering.N27.Lower.NativeKernel.b15AddMod15 (u i.castSucc).val
        (DiskCovering.N27.Lower.NativeKernel.b15StepVal ((code.val / 7 ^ i.val) % 7)) := by
    have hs : u i.succ = stepNext (u i.castSucc) (decode code i) := support_succ 0 (decode code) i
    rw [hs]
    have hst : DiskCovering.N27.Lower.NativeKernel.b15StepVal ((code.val / 7 ^ i.val) % 7) = stepValue (decode code i) :=
      b15StepVal_eq (decode code i)
    rw [hst]
    simp only [stepNext]
    rw [b15AddMod15_eq (u i.castSucc).val (stepValue (decode code i)) (u i.castSucc).isLt (stepValue_lt _)]
  have hdiv1 : code.val / 7 = code.val / 7 ^ 1 := rfl
  have hdiv2 : code.val / 7 / 7 = code.val / 7 ^ 2 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hdiv3 : code.val / 7 / 7 / 7 = code.val / 7 ^ 3 := by rw [hdiv2, Nat.div_div_eq_div_mul]; rfl
  have hdiv4 : code.val / 7 / 7 / 7 / 7 = code.val / 7 ^ 4 := by rw [hdiv3, Nat.div_div_eq_div_mul]; rfl
  have hdiv5 : code.val / 7 / 7 / 7 / 7 / 7 = code.val / 7 ^ 5 := by rw [hdiv4, Nat.div_div_eq_div_mul]; rfl
  have hdiv6 : code.val / 7 / 7 / 7 / 7 / 7 / 7 = code.val / 7 ^ 6 := by rw [hdiv5, Nat.div_div_eq_div_mul]; rfl
  have hdiv7 : code.val / 7 / 7 / 7 / 7 / 7 / 7 / 7 = code.val / 7 ^ 7 := by rw [hdiv6, Nat.div_div_eq_div_mul]; rfl
  have e0 : 0 = (u 0).val := hu0.symm
  have e1 : DiskCovering.N27.Lower.NativeKernel.b15AddMod15 (u 0).val (DiskCovering.N27.Lower.NativeKernel.b15StepVal (code.val % 7)) = (u 1).val := by
    simpa using (hstep_val 0).symm
  have e2 : DiskCovering.N27.Lower.NativeKernel.b15AddMod15 (u 1).val (DiskCovering.N27.Lower.NativeKernel.b15StepVal (code.val / 7 % 7)) = (u 2).val := by
    simpa [hdiv1] using (hstep_val 1).symm
  have e3 : DiskCovering.N27.Lower.NativeKernel.b15AddMod15 (u 2).val (DiskCovering.N27.Lower.NativeKernel.b15StepVal (code.val / 7 / 7 % 7)) = (u 3).val := by
    simpa [hdiv2] using (hstep_val 2).symm
  have e4 : DiskCovering.N27.Lower.NativeKernel.b15AddMod15 (u 3).val (DiskCovering.N27.Lower.NativeKernel.b15StepVal (code.val / 7 / 7 / 7 % 7)) = (u 4).val := by
    simpa [hdiv3] using (hstep_val 3).symm
  have e5 : DiskCovering.N27.Lower.NativeKernel.b15AddMod15 (u 4).val (DiskCovering.N27.Lower.NativeKernel.b15StepVal (code.val / 7 / 7 / 7 / 7 % 7)) = (u 5).val := by
    simpa [hdiv4] using (hstep_val 4).symm
  have e6 : DiskCovering.N27.Lower.NativeKernel.b15AddMod15 (u 5).val (DiskCovering.N27.Lower.NativeKernel.b15StepVal (code.val / 7 / 7 / 7 / 7 / 7 % 7)) = (u 6).val := by
    simpa [hdiv5] using (hstep_val 5).symm
  have e7 : DiskCovering.N27.Lower.NativeKernel.b15AddMod15 (u 6).val (DiskCovering.N27.Lower.NativeKernel.b15StepVal (code.val / 7 / 7 / 7 / 7 / 7 / 7 % 7)) = (u 7).val := by
    simpa [hdiv6] using (hstep_val 6).symm
  have e8 : DiskCovering.N27.Lower.NativeKernel.b15AddMod15 (u 7).val (DiskCovering.N27.Lower.NativeKernel.b15StepVal (code.val / 7 / 7 / 7 / 7 / 7 / 7 / 7 % 7)) = (u 8).val := by
    simpa [hdiv7] using (hstep_val 7).symm
  unfold DiskCovering.N27.Lower.NativeKernel.b15CheckCode
  dsimp only
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
  set mask : UInt32 :=
    DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 0).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 1).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 2).val |||
    DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 3).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 4).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 5).val |||
    DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 6).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 7).val ||| DiskCovering.N27.Lower.NativeKernel.b15Bit32 (u 8).val
  have hmp := supportMask_props u
  have hpop : DiskCovering.N27.Lower.NativeKernel.b15Popcount15 mask = (Classification.SupportAccounting.used u).card := hmp.1
  have hhits : DiskCovering.N27.Lower.NativeKernel.b15HitsEverySix mask = true ↔ Classification.SupportGap.HitsEverySix u := hmp.2
  have hspan1 : (decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 8).val (u 0).val ≤ 3)) = true ↔
      ∀ j : Fin 9, cyclicSpan (u j) (u (nextShell j)) ≤ 3 := by
    rw [decide_eq_true_eq, b15Span15_eq]
    have hns8 : nextShell (8 : Fin 9) = 0 := by decide
    constructor
    · intro h8 j
      rcases j with ⟨k, hk⟩
      by_cases hlt : k < 8
      · have hj : (⟨k, hk⟩ : Fin 9) = (⟨k, hlt⟩ : Fin 8).castSucc := rfl
        rw [hj, next_castSucc]
        have hs : u (⟨k, hlt⟩ : Fin 8).succ = stepNext (u (⟨k, hlt⟩ : Fin 8).castSucc) (decode code ⟨k, hlt⟩) :=
          support_succ 0 (decode code) ⟨k, hlt⟩
        rw [hs]
        exact stepNext_span _ _
      · have hk8 : k = 8 := by omega
        subst hk8
        rw [show (⟨8, hk⟩ : Fin 9) = 8 from rfl, hns8]
        exact h8
    · intro hall
      have h8 := hall 8
      rwa [hns8] at h8
  have hspan2 :
      (decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 0).val (u 2).val ≤ 5) &&
       decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 1).val (u 3).val ≤ 5) &&
       decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 2).val (u 4).val ≤ 5) &&
       decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 3).val (u 5).val ≤ 5) &&
       decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 4).val (u 6).val ≤ 5) &&
       decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 5).val (u 7).val ≤ 5) &&
       decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 6).val (u 8).val ≤ 5) &&
       decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 7).val (u 0).val ≤ 5) &&
       decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 8).val (u 1).val ≤ 5)) = true ↔
      ∀ j : Fin 9, cyclicSpan (u j) (u (nextShell (nextShell j))) ≤ 5 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, b15Span15_eq]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
    · intro h
      exact ⟨⟨⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩, h 7⟩, h 8⟩
  by_cases hs1 : ∀ j : Fin 9, cyclicSpan (u j) (u (nextShell j)) ≤ 3
  · have hb1 : decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 8).val (u 0).val ≤ 3) = true := hspan1.mpr hs1
    simp only [hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hcard : 8 ≤ (Classification.SupportAccounting.used u).card
    · have hpop_f : ¬(DiskCovering.N27.Lower.NativeKernel.b15Popcount15 mask < 8) := by omega
      simp only [hpop_f, ↓reduceIte]
      by_cases hs2 : ∀ j : Fin 9, cyclicSpan (u j) (u (nextShell (nextShell j))) ≤ 5
      · have hb2 := hspan2.mpr hs2
        simp only [hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hhit : Classification.SupportGap.HitsEverySix u
        · have hb3 := hhits.mpr hhit
          simp only [hb3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hval : Valid u := ⟨hcard, hs1, hs2⟩
          rw [show (Valid u → Classification.SupportGap.HitsEverySix u →
              ∀ base : Fin 15, (t.entry code base).check (supportCode base code) = true) ↔
              ∀ base : Fin 15, (t.entry code base).check (supportCode base code) = true from
            ⟨fun h => h hval hhit, fun h _ _ => h⟩]
          have hsrch : DiskCovering.N27.Lower.NativeKernel.b15SearchAux (compileTable t).codes code.val 20 (u 0).val
              (compileTable t).codes.size = t.search code.val 20 0 t.codes.size := by
            rw [hu0]; exact b15SearchAux_eq t code.val 20 0 t.codes.size
          set row0 := DiskCovering.N27.Lower.NativeKernel.b15SearchAux (compileTable t).codes code.val 20 (u 0).val
            (compileTable t).codes.size
          by_cases hrow : row0 < (compileTable t).orbits.size
          · rw [dite_eq_left hrow]
            have hrow' : t.search code.val 20 0 t.codes.size < t.orbits.size := by
              simpa [compileTable, hsrch] using hrow
            have hpack_eq : (compileTable t).orbits[row0]'hrow =
                t.orbits[t.search code.val 20 0 t.codes.size]'hrow' := by
              simp only [compileTable, hsrch]
            set packed := t.orbits[t.search code.val 20 0 t.codes.size]'hrow'
            rw [hpack_eq]
            by_cases hp : packed < 1979 * 540
            · simp only [hp, ↓reduceIte]
              let r0 : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data := {
                ownerReverse := decide ((packed / 270) % 2 = 1)
                ownerBase := ⟨(packed / 18) % 15, Nat.mod_lt _ (by decide)⟩
                shellReverse := decide ((packed / 9) % 2 = 1)
                shellBase := ⟨packed % 9, Nat.mod_lt _ (by decide)⟩ }
              have hentry (base : Fin 15) :
                  t.entry code base = (t.cases[packed / 540]!).transport (rebase r0 base) := by
                unfold Table.entry
                dsimp only
                rw [dite_eq_left hrow']
                simp only [packed, hp, ↓reduceDIte]
                rfl
              simp_rw [hentry]
              have hcase_eq : (compileTable t).cases[packed / 540]! =
                  compileCase (t.cases[packed / 540]!) := by
                simp only [compileTable]
                by_cases hlt : packed / 540 < t.cases.size
                · rw [getElem!_pos (t.cases.map compileCase) (packed / 540) (by simp [hlt]),
                    getElem!_pos t.cases (packed / 540) hlt, Array.getElem_map]
                · rw [getElem!_neg (t.cases.map compileCase) (packed / 540) (by simp [hlt]),
                    getElem!_neg t.cases (packed / 540) hlt]; rfl
              rw [hcase_eq]
              cases hc : t.cases[packed / 540]! with
              | gap =>
                simp only [compileCase, DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.transport, DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.check, Bool.false_eq_true, false_iff]
                intro hall; exact hall 0
              | source id s center image =>
                dsimp only [compileCase]
                rw [compiledSources_get id]
                have hoRev : ((packed / 270) % 2 == 1) = r0.ownerReverse := rfl
                have hsRev : ((packed / 9) % 2 == 1) = r0.shellReverse := rfl
                rw [hoRev, hsRev, b15CheckSource_iff id r0 s center image u]
                exact (forall_base_source_iff id r0 s center image code).symm
              | survivor id s =>
                dsimp only [compileCase]
                have hoRev : ((packed / 270) % 2 == 1) = r0.ownerReverse := rfl
                have hsRev : ((packed / 9) % 2 == 1) = r0.shellReverse := rfl
                rw [hoRev, hsRev, b15CheckSurvivor_iff id r0 s u]
                exact (forall_base_survivor_iff id r0 s code).symm
            · simp only [hp, ↓reduceIte, Bool.false_eq_true, false_iff]
              intro hall
              have h0 := hall 0
              unfold Table.entry at h0
              dsimp only at h0
              rw [dite_eq_left hrow'] at h0
              simp only [packed, hp, ↓reduceDIte, DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Case.check] at h0
              cases h0
          · rw [dite_eq_right hrow]
            have hrow' : ¬(t.search code.val 20 0 t.codes.size < t.orbits.size) := by
              simpa [compileTable, hsrch] using hrow
            simp only [Bool.false_eq_true, false_iff]
            intro hall
            have h0 := hall 0
            unfold Table.entry at h0
            dsimp only at h0
            rw [dite_eq_right hrow'] at h0
            cases h0
        · have hb3 : DiskCovering.N27.Lower.NativeKernel.b15HitsEverySix mask = false :=
            Bool.eq_false_iff.mpr (fun h => hhit (hhits.mp h))
          simp [hb3, hhit]
      · have hb2 : (decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 0).val (u 2).val ≤ 5) &&
            decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 1).val (u 3).val ≤ 5) &&
            decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 2).val (u 4).val ≤ 5) &&
            decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 3).val (u 5).val ≤ 5) &&
            decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 4).val (u 6).val ≤ 5) &&
            decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 5).val (u 7).val ≤ 5) &&
            decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 6).val (u 8).val ≤ 5) &&
            decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 7).val (u 0).val ≤ 5) &&
            decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 8).val (u 1).val ≤ 5)) = false :=
          Bool.eq_false_iff.mpr (fun h => hs2 (hspan2.mp h))
        simp [hb2, Valid, hs2]
    · have hpop_t : DiskCovering.N27.Lower.NativeKernel.b15Popcount15 mask < 8 := by omega
      simp [hpop_t, Valid, hcard]
  · have hb1 : decide (DiskCovering.N27.Lower.NativeKernel.b15Span15 (u 8).val (u 0).val ≤ 3) = false :=
      Bool.eq_false_iff.mpr (fun h => hs1 (hspan1.mp h))
    simp [hb1, Valid, hs1]

private theorem b15BlockLoop_iff (t : Table) (part : Fin 49) (offset : Nat) :
    DiskCovering.N27.Lower.NativeKernel.b15BlockLoop (compileTable t) compiledSources compiledTargets
      (part.val * 117649) offset = true ↔
    ∀ k : Fin 117649, offset ≤ k.val →
      Valid (supportCode 0 (join part k)) →
      Classification.SupportGap.HitsEverySix (supportCode 0 (join part k)) →
      ∀ base : Fin 15, (t.entry (join part k) base).check (supportCode base (join part k)) = true := by
  unfold DiskCovering.N27.Lower.NativeKernel.b15BlockLoop
  split
  · rename_i hoff
    let kf : Fin 117649 := ⟨offset, hoff⟩
    have hcode : part.val * 117649 + offset = (join part kf).val := rfl
    rw [hcode]
    have hcur := b15CheckCode_iff t (join part kf)
    have ih := b15BlockLoop_iff t part (offset + 1)
    split
    · rename_i hcond
      rw [ih]
      constructor
      · intro hrest k hle hv hh base
        rcases Nat.eq_or_lt_of_le hle with rfl | hgt
        · exact hcur.mp hcond hv hh base
        · exact hrest k hgt hv hh base
      · intro hall k hgt hv hh base
        exact hall k (by omega) hv hh base
    · rename_i hcond
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact hcond (hcur.mpr (hall kf le_rfl))
  · rename_i hoff
    simp only [true_iff]
    intro k hle; omega
termination_by 117649 - offset

@[no_expose, noinline] def blockCheckFast (t : Table) (part : Fin 49) : Bool :=
  DiskCovering.N27.Lower.NativeKernel.b15BlockCheck (compileTable t) compiledSources compiledTargets part.val

theorem blockCheckFast_eq (t : Table) (part : Fin 49) :
    t.blockCheckFast part = t.blockCheck part := by
  rw [Bool.eq_iff_iff]
  unfold blockCheckFast DiskCovering.N27.Lower.NativeKernel.b15BlockCheck blockCheck
  rw [@decide_eq_true_eq (BlockPass t part) (blockDecision t part), b15BlockLoop_iff]
  unfold BlockPass
  constructor
  · intro h offset hv hh base; exact h offset (Nat.zero_le _) hv hh base
  · intro h offset _ hv hh base; exact h offset hv hh base

@[csimp] theorem blockCheck_csimp : @blockCheck = @blockCheckFast := by
  funext t part
  exact (blockCheckFast_eq t part).symm

end Table

end DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus
