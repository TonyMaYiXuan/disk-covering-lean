module

public import DiskCovering.N29.Lower.Residual.Bridge.SignedCircle
public import DiskCovering.N29.Lower.Residual.Bridge.SignedPlacement
public import DiskCovering.N29.Lower.Residual.Twelve.AreaPlainAll
public import DiskCovering.N29.Lower.NativeKernel
public import DiskCovering.N29.Lower.Classification.NativeBridge

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
open Geometry.Basic (dot length)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form Twelve.Receiver.BridgeLeaf.Angles
open scoped Classical BigOperators
noncomputable section

def mass (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) := ∑ e : Tag,coins k e
def epsilon : ℚ := 1/10^10
def threshold (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) :=
  fee i k/mass k*Root.cap^2+17*epsilon+1/50000
def unitForm : Terms 72 := all fun j : Slot => atom (.scalar (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor j) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor j))
def boundaryForm (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) : Terms 72 := all fun i : Slot => all fun j : Slot =>
  weight ((w (i,j)).1/2) (atom (.sq (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor i) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor j)))++
    weight (w (i,j)).2 (atom (.determinant (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor i) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor j)))
def residual (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) :=
  weight (1/mass k) (weighted i k)++(weight (-1) (boundaryForm w)++weight epsilon unitForm)
def test (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (d : Kind) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) :=
  decide (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.address i=k.val ∧ 0<mass k ∧ 0≤fee i k ∧ (∀ e,0≤coins k e) ∧
    (∀ j,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.row ((DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)).get j)∈centers (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)) ∧
    (∀ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair,¬p.1<p.2 → w p=(0,0))) &&
    (pd (residual i k w) && decide (∀ t,threshold i k≤coefficient d w t))

private theorem boundary_eval (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) (z : N→Point) :
    value z (boundaryForm w)=terminalValue w (z∘DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor) := by
  simp only [boundaryForm,value_all,value_append,value_weight,value_one,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_div,Rat.cast_ofNat,
    terminalValue,Fintype.sum_prod_type,Function.comp_apply]

theorem impossible_when (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) (z : N→Point) {a : Slot→ℝ}
    (ord : OrderedAnchors (z∘DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor) a) (bill gap : ℚ) (positive : 0<mass k) (nonneg : 0≤bill) (strict : 0<gap)
    {r : ℝ} (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) (top : value z (weighted i k)≤(bill:ℝ)*r^2)
    (root : pd (residual i k w)=true)
    (floor : ((bill/mass k*Root.cap^2+17*epsilon+gap:ℚ):ℝ)≤terminalValue w (z∘DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor)) : False := by
  have psd := nonnegative root z
  have each (j : Slot) : Geometry.Basic.dot (z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor j)) (z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor j))=1 := by
    have u := ord.unit_length j
    change (z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor j)).1^2+(z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor j)).2^2=1 at u
    dsimp [Geometry.Basic.dot];linarith only [u]
  have unit : value z unitForm=17 := by simp [unitForm,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,each]
  simp only [residual,value_append,value_weight,Rat.cast_div,Rat.cast_one,Rat.cast_neg,boundary_eval,unit] at psd
  have pos : 0<(mass k:ℝ) := by exact_mod_cast positive
  have nn : 0≤(bill:ℝ) := by exact_mod_cast nonneg
  have up := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) nn
  have limit := mul_le_mul_of_nonneg_left (top.trans up) (by positivity : 0≤1/(mass k:ℝ))
  have normalize : 1/(mass k:ℝ)*((bill:ℝ)*(Root.cap:ℝ)^2)=(bill:ℝ)/(mass k:ℝ)*(Root.cap:ℝ)^2 := by ring
  rw [normalize] at limit
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] at floor
  have extra : (0:ℝ)<gap := by exact_mod_cast strict
  linarith only [psd,floor,limit,extra]


theorem excludes (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (degree : Kind) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ)
    (check : test i k degree w=true) {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ} (R : Physical D x g)
    (T : Remaining D Q hb x) (f : Bool) (same : sourceFor g f=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i) (ok : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (port : ∀ h : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.H,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.cost h (fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.inside R f j)))≤r^2) : False := by
  obtain ⟨conditions,enabled⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨root,angles⟩ := Bool.and_eq_true_iff.mp enabled
  obtain ⟨_,positive,nonneg,coins0,rows,tri⟩ := of_decide_eq_true conditions
  obtain ⟨z,a,ord,actual⟩ := placed R T f i same ok A M W hu hn P hs port rows
  have top := weighted_upper i k z coins0 actual
  have floor := price degree w (threshold i k) tri (of_decide_eq_true angles) ord
  exact impossible_when i k w z ord (fee i k) (1/50000) positive nonneg (by norm_num)
    M.covering.1 hu top root floor

end

private def upperPairsList : List DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair :=
  (List.finRange 17).flatMap fun i =>
    ((List.finRange 17).filter fun j => i < j).map (i, ·)

private theorem upperPairsList_nodup : upperPairsList.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · exact ((List.nodup_finRange 17).filter _).map fun _ _ h => (Prod.ext_iff.mp h).2
  · refine (List.nodup_finRange 17).imp ?_
    intro i1 i2 hne x h1 h2
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, heq⟩
    exact hne (Prod.ext_iff.mp heq).1.symm

private theorem mem_upperPairsList (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair) : p ∈ upperPairsList ↔ p.1 < p.2 := by
  rcases p with ⟨i, j⟩
  simp only [upperPairsList, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
  · intro hij; exact ⟨i, j, hij, rfl, rfl⟩

private def quarticEntryQ (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ) (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair) :
    ℕ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  let (w1, w2) := w p
  let m := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mode p
  let c1 := channel .quartic true w1
  let c2 := channel .quartic false w2
  let a1 := |w1|
  let a2 := |w2|
  let b1 := Chords.base c1 + Chords.credit
  let b2 := Chords.base c2 + Chords.credit
  let f (h : ℕ) : ℚ := a1 * (b1 + Chords.entry c1 m h) + a2 * (b2 + Chords.entry c2 m h)
  (p.1.val, p.2.val, f 0, f 1, f 2, f 3, f 4)

private theorem quarticEntryQ_eq (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ) (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair) (h : ℕ) :
    let (w1, w2) := w p
    let m := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mode p
    let c1 := channel .quartic true w1
    let c2 := channel .quartic false w2
    |w1| * ((Chords.base c1 + Chords.credit) + Chords.entry c1 m h) +
      |w2| * ((Chords.base c2 + Chords.credit) + Chords.entry c2 m h) =
      combination .quartic w p h := by
  simp only [combination, term, Chords.price]
  ring

private def pickQ (c : ℕ) (r : ℕ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ) : ℚ :=
  if c == 0 then r.2.2.1
  else if c == 1 then r.2.2.2.1
  else if c == 2 then r.2.2.2.2.1
  else if c == 3 then r.2.2.2.2.2.1
  else r.2.2.2.2.2.2

private theorem pickQ_quarticEntryQ (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ) (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair) (c : ℕ) (hc : c ≤ 4) :
    pickQ c (quarticEntryQ w p) = combination .quartic w p c := by
  unfold pickQ quarticEntryQ
  interval_cases c <;> exact quarticEntryQ_eq w p _

private def rowDen (r : ℕ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ) : ℕ :=
  let (_, _, q0, q1, q2, q3, q4) := r
  Nat.lcm q0.den (Nat.lcm q1.den (Nat.lcm q2.den (Nat.lcm q3.den q4.den)))

private theorem rowDen_pos (r : ℕ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ) : 0 < rowDen r := by
  rcases r with ⟨_, _, q0, q1, q2, q3, q4⟩
  exact Nat.lcm_pos q0.den_pos
    (Nat.lcm_pos q1.den_pos (Nat.lcm_pos q2.den_pos (Nat.lcm_pos q3.den_pos q4.den_pos)))

private theorem pickQ_den_dvd_rowDen (c : ℕ) (r : ℕ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ) :
    (pickQ c r).den ∣ rowDen r := by
  rcases r with ⟨i, j, q0, q1, q2, q3, q4⟩
  dsimp only [pickQ, rowDen]
  split_ifs
  · exact Nat.dvd_lcm_left _ _
  · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  · exact dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_right _ _)
  · exact dvd_trans (dvd_trans (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_right _ _)
  · exact dvd_trans (dvd_trans (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_right _ _)

private def listDen (rows : List (ℕ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ)) : ℕ :=
  rows.foldr (fun r d => Nat.lcm (rowDen r) d) 1

private theorem listDen_pos (rows : List (ℕ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ)) : 0 < listDen rows := by
  induction rows with
  | nil => decide
  | cons r rs ih => exact Nat.lcm_pos (rowDen_pos r) ih

private theorem dvd_listDen {rows : List (ℕ × ℕ × ℚ × ℚ × ℚ × ℚ × ℚ)} {r} (hr : r ∈ rows) :
    rowDen r ∣ listDen rows := by
  induction rows with
  | nil => cases hr
  | cons x xs ih =>
    rcases List.mem_cons.mp hr with rfl | hxs
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih hxs) (Nat.dvd_lcm_right _ _)

private def scaleQ (den : ℕ) (q : ℚ) : ℤ := q.num * ((den / q.den : ℕ) : ℤ)

private theorem scaleQ_eq (den : ℕ) (q : ℚ) (h : q.den ∣ den) :
    ((scaleQ den q : ℤ) : ℚ) = (den : ℚ) * q := by
  unfold scaleQ
  conv_rhs => rw [← Rat.num_div_den q]
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div h hd]
  ring

/-- Fast integer-scaled simplex check for quartic angular channel lower bounds. -/
@[no_expose] def quarticCheckFast (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ) (lim : ℚ) : Bool :=
  let rows := upperPairsList.map (quarticEntryQ w)
  let den := listDen rows
  let entries := (rows.map fun (i, j, q0, q1, q2, q3, q4) =>
    (i, j, scaleQ den q0, scaleQ den q1, scaleQ den q2, scaleQ den q3, scaleQ den q4)).toArray
  Lower.NativeKernel.Simplex.checkSymInt4 17 entries (Int.ceil (lim * (den : ℚ)))

private theorem foldl_add_int {α : Type*} (f : α → ℤ) (l : List α) (init : ℤ) :
    l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih => simp [ih, add_assoc]

private theorem combination_zero_of_eq (k : Kind) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ) (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair)
    (hw : w p = (0, 0)) (b : ℕ) : combination k w p b = 0 := by
  simp [combination, term, hw]

private theorem toNat_decide_and_eq (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair) (u : Anchor) :
    (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mask p u).toNat = if (decide (p.1.val ≤ u.val) && decide (u.val < p.2.val)) = true then 1 else 0 := by
  by_cases h1 : p.1.val ≤ u.val <;> by_cases h2 : u.val < p.2.val <;>
    simp [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mask, Fin.le_def, Fin.lt_def, h1, h2]

theorem quarticCheckFast_sound (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ)
    (tri : ∀ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair, ¬p.1 < p.2 → w p = (0, 0)) (lim : ℚ)
    (h : quarticCheckFast w lim = true) :
    ∀ t : _root_.Sym Anchor (Twelve.Receiver.BridgeLeaf.Angles.degree .quartic), lim ≤ coefficient .quartic w t := by
  unfold quarticCheckFast at h
  dsimp only at h
  set rows := upperPairsList.map (quarticEntryQ w)
  set den := listDen rows
  set entries := (rows.map fun (i, j, q0, q1, q2, q3, q4) =>
    (i, j, scaleQ den q0, scaleQ den q1, scaleQ den q2, scaleQ den q3, scaleQ den q4)).toArray
  have hSym := (Lower.Classification.NativeBridge.checkSymInt4_iff 17 entries
    (Int.ceil (lim * (den : ℚ)))).mp h
  intro t
  obtain ⟨l, hl⟩ := Quotient.exists_rep t.val
  have hl4 : l.length = 4 := by
    have ht4 : Multiset.card (l : Multiset Anchor) = 4 := by
      have : (l : Multiset Anchor) = t.val := hl
      rw [this]
      exact t.prop
    simpa using ht4
  rcases l with _ | ⟨u, _ | ⟨v, _ | ⟨y, _ | ⟨z, _ | rest⟩⟩⟩⟩ <;> simp at hl4
  have h1 := hSym u v y z
  rw [← Array.foldl_toList] at h1
  have hent : entries.toList = rows.map fun (i, j, q0, q1, q2, q3, q4) =>
      (i, j, scaleQ den q0, scaleQ den q1, scaleQ den q2, scaleQ den q3, scaleQ den q4) := by
    simp [entries]
  rw [hent] at h1
  let pick (c : ℕ) (v0 v1 v2 v3 v4 : ℤ) : ℤ :=
    if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2 else if c == 3 then v3 else v4
  let cnt (i j : ℕ) : ℕ :=
    (if i ≤ u.val && u.val < j then 1 else 0) +
    (if i ≤ v.val && v.val < j then 1 else 0) +
    (if i ≤ y.val && y.val < j then 1 else 0) +
    (if i ≤ z.val && z.val < j then 1 else 0)
  let fn : ℕ × ℕ × ℤ × ℤ × ℤ × ℤ × ℤ → ℤ := fun (i, j, v0, v1, v2, v3, v4) =>
    pick (cnt i j) v0 v1 v2 v3 v4
  change Int.ceil (lim * (den : ℚ)) ≤ List.foldl (fun (s : ℤ) x => s + fn x) 0 _ at h1
  rw [foldl_add_int fn, zero_add] at h1
  have hfold : ((rows.map fun (i, j, q0, q1, q2, q3, q4) =>
      (i, j, scaleQ den q0, scaleQ den q1, scaleQ den q2, scaleQ den q3, scaleQ den q4)).map fn).sum =
      (upperPairsList.map fun p =>
        scaleQ den (pickQ (cnt p.1.val p.2.val) (quarticEntryQ w p))).sum := by
    rw [List.map_map, show rows = upperPairsList.map (quarticEntryQ w) from rfl, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    have h1eq : (quarticEntryQ w p).1 = p.1.val := rfl
    have h2eq : (quarticEntryQ w p).2.1 = p.2.val := rfl
    dsimp only [Function.comp_def, fn, pick, pickQ]
    rw [h1eq, h2eq]
    split_ifs <;> rfl
  rw [hfold] at h1
  have hleQ : (Int.ceil (lim * (den : ℚ)) : ℚ) ≤
      ((upperPairsList.map fun p =>
        scaleQ den (pickQ (cnt p.1.val p.2.val) (quarticEntryQ w p))).sum : ℚ) := by
    exact_mod_cast h1
  have hsumQ : ((upperPairsList.map fun p =>
      scaleQ den (pickQ (cnt p.1.val p.2.val) (quarticEntryQ w p))).sum : ℚ) =
      (den : ℚ) * coefficient .quartic w t := by
    rw [Int.cast_list_sum, List.map_map]
    have hmap : List.map ((↑) ∘ fun p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair =>
        scaleQ den (pickQ (cnt p.1.val p.2.val) (quarticEntryQ w p))) upperPairsList =
        upperPairsList.map fun p => (den : ℚ) * combination .quartic w p (cnt p.1.val p.2.val) := by
      refine List.map_congr_left fun p hp => ?_
      have hdvdRow : rowDen (quarticEntryQ w p) ∣ den := dvd_listDen (List.mem_map_of_mem hp)
      have hcntle : cnt p.1.val p.2.val ≤ 4 := by dsimp only [cnt]; split_ifs <;> omega
      have hdvdC := dvd_trans (pickQ_den_dvd_rowDen (cnt p.1.val p.2.val) (quarticEntryQ w p)) hdvdRow
      dsimp only [Function.comp_def]
      rw [scaleQ_eq den _ hdvdC, pickQ_quarticEntryQ w p _ hcntle]
    rw [hmap, List.sum_map_mul_left]
    refine congrArg ((den : ℚ) * ·) ?_
    have hcoeff : coefficient .quartic w t =
        ∑ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair, combination .quartic w p (cnt p.1.val p.2.val) := by
      unfold coefficient
      refine Finset.sum_congr rfl fun p _ => ?_
      refine congrArg (combination .quartic w p) ?_
      have htm : t.val = ([u, v, y, z] : Multiset Anchor) := hl.symm
      rw [htm]
      simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.sum_coe,
        List.sum_cons, List.sum_nil, add_zero, toNat_decide_and_eq, cnt, add_assoc]
    rw [hcoeff]
    have hfilt : (∑ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair, combination .quartic w p (cnt p.1.val p.2.val)) =
        ∑ p ∈ Finset.univ.filter (fun p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair => p.1 < p.2),
          combination .quartic w p (cnt p.1.val p.2.val) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact combination_zero_of_eq .quartic w p (tri p hp) _
    rw [hfilt, ← List.sum_toFinset _ upperPairsList_nodup]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp [List.mem_toFinset, mem_upperPairsList]
  have hdenPos : (0 : ℚ) < (den : ℚ) := Nat.cast_pos.mpr (listDen_pos rows)
  rw [hsumQ] at hleQ
  have hdiv : lim ≤ ((den : ℚ) * coefficient .quartic w t) / (den : ℚ) :=
    (le_div_iff₀ hdenPos).mpr (le_trans (Int.le_ceil _) hleQ)
  rwa [mul_div_cancel_left₀ _ hdenPos.ne'] at hdiv

/-- Fast certified verifier equivalent in soundness to `test` for `.quartic`. -/
@[no_expose] def testQuarticFast (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ) : Bool :=
  decide (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.address i=k.val ∧ 0<mass k ∧ 0≤fee i k ∧ (∀ e,0≤coins k e) ∧
    (∀ j,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.row ((DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)).get j)∈centers (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)) ∧
    (∀ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair,¬p.1<p.2 → w p=(0,0))) &&
  (Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pdFastN 72 (residual i k w) &&
    quarticCheckFast w (threshold i k))

private theorem testCond_tri (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ)
    (hcond : decide (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.address i=k.val ∧ 0<mass k ∧ 0≤fee i k ∧ (∀ e,0≤coins k e) ∧
      (∀ j,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.row ((DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)).get j)∈centers (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)) ∧
      (∀ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair,¬p.1<p.2 → w p=(0,0))) = true) :
    ∀ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair, ¬p.1 < p.2 → w p = (0, 0) :=
  (of_decide_eq_true hcond).2.2.2.2.2

/-- Soundness bridge from `testQuarticFast` to `test ... .quartic ...`. -/
theorem testQuarticFast_sound (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ)
    (h : testQuarticFast i k w = true) : test i k .quartic w = true := by
  unfold testQuarticFast at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hcond, hpd, hcoef⟩
  have htriP := testCond_tri i k w hcond
  have hpdT : pd (residual i k w) = true :=
    Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pdFastN_sound (residual i k w) hpd
  have hq := quarticCheckFast_sound w htriP (threshold i k) hcoef
  unfold test
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨hcond, hpdT, ?_⟩
  rw [decide_eq_true_eq]
  exact hq

end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
