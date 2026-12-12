module

public import DiskCovering.N29.Lower.Residual.Nine.EarPaths
public import DiskCovering.Exact.Root.IntegerDifferenceClosure
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Residual.Nine.EarPaths
meta import DiskCovering.Exact.Root.IntegerDifferenceClosure
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action)
open Bridge.Receiver.BridgeLeaf (Slot finish liftDiff lifted_step_bound steps)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17 DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17
open Exact.Root.IntegerDifferenceClosure
open Fin.NatCast
open scoped BigOperators Classical
noncomputable section

abbrev Layer := Vector (Option ℕ) 26
abbrev Neighbors := Vector (List Site) 26
def neighbors (w : Slot→ℕ) : Neighbors :=
  let faces := annulus w
  Vector.ofFn fun y => (List.finRange 26).filter (fun x => decide (∃ f∈faces,x∈f ∧ y∈f))

def seed (i : Slot) : Layer := Vector.ofFn (fun x => if touches i x then some x.val else none)
def extend (G : Neighbors) (k : ℕ) (p : Layer) : Layer := Vector.ofFn fun y => do
  let raw ← (G.get y).findSome? (fun x => p.get x)
  return raw+y.val*26^(k+1)
def layers (G : Neighbors) (i : Slot) : Vector Layer 4 :=
  let a := seed i
  let b := extend G 0 a
  let c := extend G 1 b
  #v[a,b,c,extend G 2 c]

def pathCode (p : Layer) (j : Slot) (h : Fin 4) : Option ℕ := do
  let raw ← (p.get (O j)).or (p.get (O (j+1)))
  return 2+h.val*26^4+raw

def den : ℤ := 1000000000
def boundInt (h : Fin 4) : ℤ := ![71150021,146300000,231569790,346987971] h
def wall (i j : Slot) : ℤ := if j.val< i.val then den else 0
def costInt (i j : Slot) (c : ℕ) : ℤ :=
  if c=0 then 71150021-wall i j else if c=1 then wall j i else boundInt (depth (c-2))-wall i j

private theorem costs (i j : Slot) (c : ℕ) : (costInt i j c:ℚ)=(den:ℚ)*price i j c := by
  have base (h : Fin 4) : (boundInt h:ℚ)=(den:ℚ)*bound h := by
    fin_cases h <;> norm_num [boundInt,den,bound,Matrix.cons_val]
  have cap : ((71150021:ℤ):ℚ)=(den:ℚ)*arcTurnCap := by norm_num [den,arcTurnCap]
  have wr (p q : Slot) : (wall p q:ℚ)=(den:ℚ)*Bridge.Receiver.BridgeLeaf.Window.wrap p q := by unfold wall Bridge.Receiver.BridgeLeaf.Window.wrap;split_ifs <;> simp
  by_cases z : c=0
  · simp only [costInt,price,ite_eq_left z,Int.cast_sub,wr,←cap,mul_sub]
  by_cases o : c=1
  · simp only [costInt,price,ite_eq_right z,ite_eq_left o,wr]
  · simp only [costInt,price,ite_eq_right z,ite_eq_right o,Int.cast_sub,base,wr,mul_sub]

def cheapest (w : Slot→ℕ) (i j : Slot) (L : List ℕ) : ℤ :=
  L.foldl (fun best c => if lawful w i j c then min best (costInt i j c) else best) (if i=j then 0 else 2*den)

def matrix (w : Slot→ℕ) : Array (Array ℤ) :=
  let G := neighbors w
  Array.ofFn fun i : Slot =>
    let p := layers G i
    Array.ofFn fun j : Slot => cheapest w i j
      (0::1::(List.finRange 4).filterMap (fun h => pathCode (p.get h) j h))

def closed (w : Slot→ℕ) := closeFrom 17 (2*den) (matrix w)
def check (w : Slot→ℕ) : Bool :=
  let c:=closed w
  decide (∀ i : Slot,0≤matrixGet (2*den) c i i)

def checkNative (w : Slot→ℕ) : Bool :=
  DiskCovering.N29.Lower.NativeKernel.Ear.screenCheck
    (Array.ofFn fun i : Slot => w i)

private theorem allRangeFrom_iff (p : ℕ → Bool) (lo len : ℕ) :
    DiskCovering.N29.Lower.NativeKernel.Simplex.allRangeFrom lo len p = true ↔
      ∀ i, lo ≤ i → i < lo + len → p i = true := by
  induction len generalizing lo with
  | zero =>
    simp only [DiskCovering.N29.Lower.NativeKernel.Simplex.allRangeFrom, add_zero, true_iff]
    intro i h1 h2; omega
  | succ k ih =>
    simp only [DiskCovering.N29.Lower.NativeKernel.Simplex.allRangeFrom,
      Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hlo hhi
      by_cases heq : i = lo
      · simpa [heq] using h0
      · exact hrest i (by omega) (by omega)
    · intro h
      exact ⟨h lo (by omega) (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

private theorem cursorArrAux_spec (w : Slot → ℕ) :
    ∀ n s acc, acc.size + n = 18 → 1 ≤ acc.size → s = cursor w (acc.size - 1) →
      (∀ k < acc.size, acc.getD k 0 = cursor w k) →
      let res := DiskCovering.N29.Lower.NativeKernel.Ear.cursorArrAux
        (Array.ofFn fun i : Slot => w i) n s acc
      res.size = 18 ∧ ∀ k < 18, res.getD k 0 = cursor w k
  | 0, s, acc, hsz, _, _, hacc => by
    have h18 : acc.size = 18 := by omega
    exact ⟨h18, fun k hk => hacc k (by omega)⟩
  | n + 1, s, acc, hsz, hge, hs, hacc => by
    dsimp only [DiskCovering.N29.Lower.NativeKernel.Ear.cursorArrAux]
    set i := acc.size - 1
    have hi : i < 17 := by omega
    have hwi : (Array.ofFn fun j : Slot => w j).getD i 0 = w ⟨i, hi⟩ := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some]
    have hcast : ((i : ℕ) : Slot) = ⟨i, hi⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hi])
    have hs' : s + ((Array.ofFn fun j : Slot => w j).getD i 0 - 1) = cursor w (i + 1) := by
      rw [hs, hwi, ← hcast, cursor, cursor, Finset.sum_range_succ]
    apply cursorArrAux_spec w n _ (acc.push _)
    · simp; omega
    · simp
    · simp only [Array.size_push]; change _ = cursor w (acc.size)
      have : i + 1 = acc.size := by omega
      rw [← this]; exact hs'
    · intro k hk
      rw [Array.size_push] at hk
      by_cases hlt : k < acc.size
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hlt]
        have := hacc k hlt
        rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] at this
      · have hk_eq : k = acc.size := by omega
        subst hk_eq
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
        have : i + 1 = acc.size := by omega
        rw [← this]; exact hs'

private theorem cursorArr_spec (w : Slot → ℕ) :
    let cur := DiskCovering.N29.Lower.NativeKernel.Ear.cursorArr
      (Array.ofFn fun i : Slot => w i)
    cur.size = 18 ∧ ∀ k < 18, cur.getD k 0 = cursor w k := by
  apply cursorArrAux_spec w 17 0 #[0]
  · simp
  · simp
  · simp [cursor]
  · intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [cursor]

private theorem testBit_one_shiftLeft (k x : ℕ) : (1 <<< k).testBit x = (x == k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : x = k
  · subst h; simp
  · have h' : k ≠ x := Ne.symm h
    simp [h, h']

private theorem set_getD_26 (arr : Array ℕ) (hsz : arr.size = 26) (idx : ℕ) (hidx : idx < 26)
    (val y : ℕ) :
    (arr.set! idx val).size = 26 ∧
      (arr.set! idx val).getD y 0 = if y = idx then val else arr.getD y 0 := by
  constructor
  · simp [Array.set!, hsz]
  · rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds]
    by_cases hy : y = idx
    · subst hy
      rw [ite_eq_left rfl, ite_eq_left (by omega), Option.getD_some, ite_eq_left rfl]
    · have hne : idx ≠ y := Ne.symm hy
      rw [ite_eq_right hne, ite_eq_right hy]

private theorem addTri26_spec (adj : Array ℕ) (hsz : adj.size = 26)
    (a b c : ℕ) (ha : a < 26) (hb : b < 26) (hc : c < 26) :
    (DiskCovering.N29.Lower.NativeKernel.Ear.addTri26 adj a b c).size = 26 ∧
      ∀ x y, x < 26 → y < 26 →
        ((DiskCovering.N29.Lower.NativeKernel.Ear.addTri26 adj a b c).getD y 0).testBit x =
          ((adj.getD y 0).testBit x || ((y == a || y == b || y == c) && (x == a || x == b || x == c))) := by
  unfold DiskCovering.N29.Lower.NativeKernel.Ear.addTri26
  dsimp only
  set m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
  have hm : ∀ x, m.testBit x = (x == a || x == b || x == c) := by
    intro x
    simp only [m, Nat.testBit_or, testBit_one_shiftLeft]
  set adj1 := adj.set! a (adj.getD a 0 ||| m)
  have h1 : adj1.size = 26 ∧ ∀ y, adj1.getD y 0 = if y = a then adj.getD a 0 ||| m else adj.getD y 0 :=
    ⟨(set_getD_26 adj hsz a ha _ 0).1, fun y => (set_getD_26 adj hsz a ha _ y).2⟩
  set adj2 := adj1.set! b (adj1.getD b 0 ||| m)
  have h2 : adj2.size = 26 ∧ ∀ y, adj2.getD y 0 = if y = b then adj1.getD b 0 ||| m else adj1.getD y 0 :=
    ⟨(set_getD_26 adj1 h1.1 b hb _ 0).1, fun y => (set_getD_26 adj1 h1.1 b hb _ y).2⟩
  set adj3 := adj2.set! c (adj2.getD c 0 ||| m)
  have h3 : adj3.size = 26 ∧ ∀ y, adj3.getD y 0 = if y = c then adj2.getD c 0 ||| m else adj2.getD y 0 :=
    ⟨(set_getD_26 adj2 h2.1 c hc _ 0).1, fun y => (set_getD_26 adj2 h2.1 c hc _ y).2⟩
  refine ⟨h3.1, fun x y _ _ => ?_⟩
  rw [h3.2 y]
  by_cases hyc : y = c
  · subst hyc
    rw [ite_eq_left rfl, h2.2 y]
    by_cases hyb : y = b
    · subst hyb
      rw [ite_eq_left rfl, h1.2 y]
      by_cases hya : y = a
      · subst hya; simp [Nat.testBit_or, hm]
      · rw [ite_eq_right hya]; simp [Nat.testBit_or, hm]
    · rw [ite_eq_right hyb, h1.2 y]
      by_cases hya : y = a
      · subst hya; simp [Nat.testBit_or, hm]
      · rw [ite_eq_right hya]; simp [Nat.testBit_or, hm]
  · rw [ite_eq_right hyc, h2.2 y]
    by_cases hyb : y = b
    · subst hyb
      rw [ite_eq_left rfl, h1.2 y]
      by_cases hya : y = a
      · subst hya; simp [Nat.testBit_or, hm]
      · rw [ite_eq_right hya]; simp [Nat.testBit_or, hm]
    · rw [ite_eq_right hyb, h1.2 y]
      by_cases hya : y = a
      · subst hya; simp [Nat.testBit_or, hm]
      · rw [ite_eq_right hya]; simp [hya, hyb, hyc]

private theorem addInnerLoop_spec (w : Slot → ℕ) (i : Slot) :
    ∀ h adj, adj.size = 26 →
      let res := DiskCovering.N29.Lower.NativeKernel.Ear.addInnerLoop
        (cursor w i.val) i.val h adj
      res.size = 26 ∧ ∀ x y : Site,
        (res.getD y.val 0).testBit x.val = true ↔
          ((adj.getD y.val 0).testBit x.val = true ∨ ∃ j < h, x ∈ innerRow w i j ∧ y ∈ innerRow w i j)
  | 0, adj, hsz => ⟨hsz, fun _ _ => by simp [DiskCovering.N29.Lower.NativeKernel.Ear.addInnerLoop]⟩
  | h + 1, adj, hsz => by
    dsimp only [DiskCovering.N29.Lower.NativeKernel.Ear.addInnerLoop]
    have ih := addInnerLoop_spec w i h adj hsz
    set adj' := DiskCovering.N29.Lower.NativeKernel.Ear.addInnerLoop
      (cursor w i.val) i.val h adj
    set k := (cursor w i.val + h) % 9
    have ha : 17 + (k + 1) % 9 < 26 := by omega
    have hb : 17 + k < 26 := by omega
    have hc : i.val < 26 := by omega
    have htri := addTri26_spec adj' ih.1 (17 + (k + 1) % 9) (17 + k) i.val ha hb hc
    refine ⟨htri.1, fun x y => ?_⟩
    rw [htri.2 x.val y.val x.isLt y.isLt, Bool.or_eq_true, ih.2 x y]
    have hmem (z : Site) :
        (z.val == 17 + (k + 1) % 9 || z.val == 17 + k || z.val == i.val) = true ↔ z ∈ innerRow w i h := by
      simp only [innerRow, Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, beq_iff_eq,
        Fin.ext_iff, V, O]
      have hk1 : ((cursor w i.val + h : Fin 9)).val = k := by
        simp [k, Fin.val_add, Nat.add_mod]
      have hk2 : (((cursor w i.val + h : Fin 9) + 1 : Fin 9)).val = (k + 1) % 9 := by
        simp [Fin.val_add, hk1]
      rw [hk1, hk2, or_assoc]
    rw [Bool.and_eq_true, hmem y, hmem x]
    constructor
    · rintro ((h0 | ⟨j, hj, hxy⟩) | ⟨hy, hx⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨j, by omega, hxy⟩
      · exact Or.inr ⟨h, by omega, hx, hy⟩
    · rintro (h0 | ⟨j, hj, hx, hy⟩)
      · exact Or.inl (Or.inl h0)
      · by_cases hje : j = h
        · subst hje; exact Or.inr ⟨hy, hx⟩
        · exact Or.inl (Or.inr ⟨j, by omega, hx, hy⟩)

private theorem slot_pred_val : ∀ i : Slot, (i - 1).val = (i.val + 16) % 17 := by decide
private theorem slot_succ_val : ∀ i : Slot, (i + 1).val = (i.val + 1) % 17 := by decide
private theorem slot_succ2_val : ∀ i : Slot, (i + 2).val = (i.val + 2) % 17 := by decide

private theorem buildAdjLoop_spec (w : Slot → ℕ) :
    ∀ n (_hn : n ≤ 17),
      let wa := Array.ofFn fun i : Slot => w i
      let res := DiskCovering.N29.Lower.NativeKernel.Ear.buildAdjLoop
        wa (DiskCovering.N29.Lower.NativeKernel.Ear.cursorArr wa) n
        (Array.replicate 26 0)
      res.size = 26 ∧ ∀ x y : Site,
        (res.getD y.val 0).testBit x.val = true ↔
          ∃ i : Slot, i.val < n ∧
            ((x ∈ outerRow w i ∧ y ∈ outerRow w i) ∨
              ∃ j < w i - 1, x ∈ innerRow w i j ∧ y ∈ innerRow w i j)
  | 0, _ => by
    refine ⟨by simp [DiskCovering.N29.Lower.NativeKernel.Ear.buildAdjLoop], fun x y => ?_⟩
    simp [DiskCovering.N29.Lower.NativeKernel.Ear.buildAdjLoop, y.isLt]
  | n + 1, hn => by
    dsimp only [DiskCovering.N29.Lower.NativeKernel.Ear.buildAdjLoop]
    set wa := Array.ofFn fun j : Slot => w j
    set cur := DiskCovering.N29.Lower.NativeKernel.Ear.cursorArr wa
    have ih := buildAdjLoop_spec w n (by omega)
    set adj' := DiskCovering.N29.Lower.NativeKernel.Ear.buildAdjLoop
      wa cur n (Array.replicate 26 0)
    set i : Slot := ⟨n, by omega⟩
    have hwi : wa.getD n 0 = w i := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
    have hcur := cursorArr_spec w
    by_cases hw0 : w i = 0
    · have hcond : (wa.getD n 0 == 0) = true := by simp [hwi, hw0]
      rw [ite_eq_left hcond]
      have ha : (n + 16) % 17 < 26 := by omega
      have hb : n < 26 := by omega
      have hc : (n + 1) % 17 < 26 := by omega
      have htri := addTri26_spec adj' ih.1 ((n + 16) % 17) n ((n + 1) % 17) ha hb hc
      refine ⟨htri.1, fun x y => ?_⟩
      rw [htri.2 x.val y.val x.isLt y.isLt, Bool.or_eq_true, Bool.and_eq_true, ih.2 x y]
      have hmem (z : Site) :
          (z.val == (n + 16) % 17 || z.val == n || z.val == (n + 1) % 17) = true ↔
            z ∈ outerRow w i := by
        simp only [outerRow, hw0, ite_true, Finset.mem_insert, Finset.mem_singleton,
          Bool.or_eq_true, beq_iff_eq, Fin.ext_iff, O, slot_pred_val, slot_succ_val, i, or_assoc]
      rw [hmem y, hmem x]
      constructor
      · rintro (⟨i0, hi0, hxy⟩ | ⟨hy, hx⟩)
        · exact ⟨i0, by omega, hxy⟩
        · exact ⟨i, by simp [i], Or.inl ⟨hx, hy⟩⟩
      · rintro ⟨i0, hi0, hxy⟩
        by_cases heq : i0.val = n
        · have hi0' : i0 = i := Fin.ext heq
          subst hi0'
          rcases hxy with ⟨hx, hy⟩ | ⟨j, hj, _⟩
          · exact Or.inr ⟨hy, hx⟩
          · omega
        · exact Or.inl ⟨i0, by omega, hxy⟩
    · have hcond : (wa.getD n 0 == 0) = false := by simp [hwi, hw0]
      rw [ite_eq_right (by rw [hcond]; decide)]
      have hcur_i : cur.getD n 0 = cursor w i.val := hcur.2 n (by omega)
      have hcur_i1 : cur.getD (n + 1) 0 = cursor w (i.val + 1) := hcur.2 (n + 1) (by omega)
      set v := 17 + cur.getD (n + 1) 0 % 9
      set nxt := (n + 1) % 17
      set fin := if (wa.getD nxt 0 == 0) = true then (n + 2) % 17 else nxt
      have hv_lt : v < 26 := by omega
      have hn_lt : n < 26 := by omega
      have hfin_lt : fin < 26 := by dsimp [fin, nxt]; split_ifs <;> omega
      have htri := addTri26_spec adj' ih.1 v n fin hv_lt hn_lt hfin_lt
      have hinn := addInnerLoop_spec w i (w i - 1)
        (DiskCovering.N29.Lower.NativeKernel.Ear.addTri26 adj' v n fin) htri.1
      rw [hcur_i, hwi]
      refine ⟨hinn.1, fun x y => ?_⟩
      rw [hinn.2 x y, htri.2 x.val y.val x.isLt y.isLt, Bool.or_eq_true, Bool.and_eq_true, ih.2 x y]
      have hwnxt : wa.getD nxt 0 = w (i + 1) := by
        have hlt : nxt < 17 := by omega
        have heq : (⟨nxt, hlt⟩ : Slot) = i + 1 := Fin.ext (by simp [nxt, slot_succ_val, i])
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hlt, Option.getD_some, heq]
      have hfin_eq : fin = (finish i (decide (w (i + 1) = 0))).val := by
        dsimp only [fin, finish]
        rw [hwnxt]
        by_cases hz : w (i + 1) = 0
        · simp [hz, slot_succ2_val, i]
        · simp [hz, nxt, slot_succ_val, i]
      have hv_eq : v = (V (cursor w (i.val + 1) : Fin 9)).val := by
        simp [v, hcur_i1, V]
      have hmem (z : Site) :
          (z.val == v || z.val == n || z.val == fin) = true ↔ z ∈ outerRow w i := by
        simp only [outerRow, hw0, ite_false, Finset.mem_insert, Finset.mem_singleton,
          Bool.or_eq_true, beq_iff_eq, Fin.ext_iff, hv_eq, hfin_eq, O, i, or_assoc]
      rw [hmem y, hmem x]
      constructor
      · rintro ((⟨i0, hi0, hxy⟩ | ⟨hy, hx⟩) | ⟨j, hj, hx, hy⟩)
        · exact ⟨i0, by omega, hxy⟩
        · exact ⟨i, by simp [i], Or.inl ⟨hx, hy⟩⟩
        · exact ⟨i, by simp [i], Or.inr ⟨j, hj, hx, hy⟩⟩
      · rintro ⟨i0, hi0, hxy⟩
        by_cases heq : i0.val = n
        · have hi0' : i0 = i := Fin.ext heq
          subst hi0'
          rcases hxy with ⟨hx, hy⟩ | ⟨j, hj, hx, hy⟩
          · exact Or.inl (Or.inr ⟨hy, hx⟩)
          · exact Or.inr ⟨j, hj, hx, hy⟩
        · exact Or.inl (Or.inl ⟨i0, by omega, hxy⟩)

private theorem buildAdj_spec (w : Slot → ℕ) (x y : Site) :
    ((DiskCovering.N29.Lower.NativeKernel.Ear.buildAdj
      (Array.ofFn fun i : Slot => w i)).getD y.val 0).testBit x.val = true ↔ links w x y := by
  unfold DiskCovering.N29.Lower.NativeKernel.Ear.buildAdj
  rw [(buildAdjLoop_spec w 17 le_rfl).2 x y]
  simp only [links, annulus, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, Finset.mem_range, true_and]
  constructor
  · rintro ⟨i, _, ⟨hx, hy⟩ | ⟨j, hj, hx, hy⟩⟩
    · exact ⟨outerRow w i, Or.inl ⟨i, rfl⟩, hx, hy⟩
    · exact ⟨innerRow w i j, Or.inr ⟨i, j, hj, rfl⟩, hx, hy⟩
  · rintro ⟨f, ⟨i, rfl⟩ | ⟨i, j, hj, rfl⟩, hx, hy⟩
    · exact ⟨i, i.isLt, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨i, i.isLt, Or.inr ⟨j, hj, hx, hy⟩⟩

private theorem pathLinks_eq (w : Slot → ℕ) (g : ℕ) :
    ∀ h : ℕ,
      DiskCovering.N29.Lower.NativeKernel.Ear.pathLinks
        (DiskCovering.N29.Lower.NativeKernel.Ear.buildAdj
          (Array.ofFn fun i : Slot => w i)) g h =
      decide (∀ k : Fin h, links w (point g k.val) (point g (k.val + 1)))
  | 0 => by
    simp [DiskCovering.N29.Lower.NativeKernel.Ear.pathLinks]
  | h + 1 => by
    rw [DiskCovering.N29.Lower.NativeKernel.Ear.pathLinks, pathLinks_eq w g h]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hlink :
        ((DiskCovering.N29.Lower.NativeKernel.Ear.buildAdj
          (Array.ofFn fun i : Slot => w i)).getD ((g / 26 ^ h) % 26) 0).testBit
          ((g / 26 ^ (h + 1)) % 26) = true ↔ links w (point g h) (point g (h + 1)) := by
      have h1 : (point g h).val = (g / 26 ^ h) % 26 := by simp [point]
      have h2 : (point g (h + 1)).val = (g / 26 ^ (h + 1)) % 26 := by simp [point]
      rw [← h1, ← h2, buildAdj_spec w (point g (h + 1)) (point g h)]
      constructor <;> rintro ⟨f, hf, h1', h2'⟩ <;> exact ⟨f, hf, h2', h1'⟩
    rw [hlink]
    constructor
    · rintro ⟨hall, hlast⟩ ⟨k, hk⟩
      by_cases hlt : k < h
      · exact hall ⟨k, hlt⟩
      · have hk_eq : k = h := by omega
        subst hk_eq; exact hlast
    · intro hall
      exact ⟨fun ⟨k, hk⟩ => hall ⟨k, by omega⟩, hall ⟨h, by omega⟩⟩

private theorem ear_boundInt_eq (h : Fin 4) :
    DiskCovering.N29.Lower.NativeKernel.Ear.boundInt h.val = boundInt h := by
  fin_cases h <;> rfl

private theorem lawfulFast_eq (w : Slot → ℕ) (i j : Slot) (c : ℕ) :
    DiskCovering.N29.Lower.NativeKernel.Ear.lawfulFast
      (DiskCovering.N29.Lower.NativeKernel.Ear.buildAdj
        (Array.ofFn fun k : Slot => w k)) i.val j.val c =
    decide (lawful w i j c) := by
  unfold DiskCovering.N29.Lower.NativeKernel.Ear.lawfulFast
  by_cases hc0 : c = 0
  · subst hc0
    simp only [beq_self_eq_true, ite_true, lawful, Fin.ext_iff, slot_succ_val]
    by_cases h : j.val = (i.val + 1) % 17 <;> simp [h]
  · by_cases hc1 : c = 1
    · subst hc1
      simp only [show (1 == 0) = false by rfl, beq_self_eq_true, ite_true, ite_false,
        lawful, show ¬(1 : ℕ) = 0 by omega, Fin.ext_iff, slot_succ_val]
      by_cases h : i.val = (j.val + 1) % 17 <;> simp [h]
    · have hb0 : (c == 0) = false := beq_false_of_ne hc0
      have hb1 : (c == 1) = false := beq_false_of_ne hc1
      simp only [hb0, hb1, Bool.false_eq_true, ite_false, lawful, hc0, hc1]
      set g := c - 2
      have hd : (depth g).val = (g / 456976) % 4 := by
        simp [depth]
      have hp0 : (point g 0).val = g % 26 := by simp [point]
      have hph : (point g (depth g).val).val = (g / 26 ^ (depth g).val) % 26 := by simp [point]
      have ht1 : ((g % 26 == i.val) || (g % 26 == (i.val + 1) % 17)) = true ↔
          touches i (point g 0) := by
        simp [touches, Fin.ext_iff, O, slot_succ_val, hp0]
      have ht2 : (((g / 26 ^ ((g / 456976) % 4)) % 26 == j.val) ||
          ((g / 26 ^ ((g / 456976) % 4)) % 26 == (j.val + 1) % 17)) = true ↔
          touches j (point g (depth g).val) := by
        rw [← hd, ← hph]; simp [touches, Fin.ext_iff, O, slot_succ_val]
      have hst : ((((j.val + 17 - i.val) % 17 : ℕ) : ℤ) * 71150021 <
          DiskCovering.N29.Lower.NativeKernel.Ear.den -
          DiskCovering.N29.Lower.NativeKernel.Ear.boundInt ((g / 456976) % 4)) ↔
          (steps i j : ℚ) * arcTurnCap < 1 - bound (depth g) := by
        rw [← hd, ear_boundInt_eq (depth g)]
        have hstep : ((j.val + 17 - i.val) % 17) = steps i j := rfl
        rw [hstep]
        have hcap : (71150021 : ℚ) = (den : ℚ) * arcTurnCap := by norm_num [den, arcTurnCap]
        have hbd_all : ∀ d : Fin 4, (boundInt d : ℚ) = (den : ℚ) * bound d := by
          intro d; fin_cases d <;> norm_num [boundInt, den, bound, Matrix.cons_val]
        have hbd := hbd_all (depth g)
        have hden_pos : (0 : ℚ) < (den : ℚ) := by norm_num [den]
        have hden_eq : DiskCovering.N29.Lower.NativeKernel.Ear.den = den := rfl
        rw [hden_eq, ← Int.cast_lt (R := ℚ)]
        push_cast
        rw [hcap, hbd]
        constructor <;> intro h <;> nlinarith
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, path]
      rw [ht1, ht2, ← hd, pathLinks_eq, decide_eq_true_eq, hd, hst]
      tauto

private theorem ear_costInt_eq (i j : Slot) (c : ℕ) :
    DiskCovering.N29.Lower.NativeKernel.Ear.costInt i.val j.val c =
      costInt i j c := by
  unfold DiskCovering.N29.Lower.NativeKernel.Ear.costInt
    DiskCovering.N29.Lower.NativeKernel.Ear.wallInt costInt wall
  have hden : DiskCovering.N29.Lower.NativeKernel.Ear.den = den := rfl
  by_cases hc0 : c = 0
  · subst hc0; simp [hden]
  · by_cases hc1 : c = 1
    · subst hc1; simp [hden]
    · have hb0 : (c == 0) = false := beq_false_of_ne hc0
      have hb1 : (c == 1) = false := beq_false_of_ne hc1
      have hd : (depth (c - 2)).val = ((c - 2) / 456976) % 4 := by simp [depth]
      simp only [hb0, hb1, Bool.false_eq_true, ite_false, hc0, hc1, hden, ← hd, ear_boundInt_eq]

private theorem cheapestStep_eq (w : Slot → ℕ) (i j : Slot) (best : ℤ) (c : ℕ) :
    DiskCovering.N29.Lower.NativeKernel.Ear.cheapestStep
      (DiskCovering.N29.Lower.NativeKernel.Ear.buildAdj
        (Array.ofFn fun k : Slot => w k)) i.val j.val best c =
    if lawful w i j c then min best (costInt i j c) else best := by
  unfold DiskCovering.N29.Lower.NativeKernel.Ear.cheapestStep
  rw [lawfulFast_eq, ear_costInt_eq]
  by_cases h : lawful w i j c
  · simp only [decide_eq_true h, ite_true]
    split_ifs <;> omega
  · simp [h]

private theorem vector_get_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

private theorem foldl_filterMap_eq {α β γ : Type*} (F : γ → β → γ) (g : α → Option β) :
    ∀ (l : List α) (b : γ), (l.filterMap g).foldl F b =
      l.foldl (fun b x => match g x with | none => b | some c => F b c) b
  | [], _ => rfl
  | x :: xs, b => by
    cases hx : g x with
    | none => simp only [List.filterMap_cons, hx, List.foldl_cons, foldl_filterMap_eq F g xs]
    | some c => simp only [List.filterMap_cons, hx, List.foldl_cons, foldl_filterMap_eq F g xs]

private theorem buildMatrix_eq (w : Slot → ℕ) (i j : Slot) :
    matrixGet (2 * den)
      (DiskCovering.N29.Lower.NativeKernel.Ear.buildMatrix
        (DiskCovering.N29.Lower.NativeKernel.Ear.buildAdj
          (Array.ofFn fun k : Slot => w k))) i j =
    matrixGet (2 * den) (matrix w) i j := by
  set adj := DiskCovering.N29.Lower.NativeKernel.Ear.buildAdj
    (Array.ofFn fun k : Slot => w k)
  unfold DiskCovering.N29.Lower.NativeKernel.Ear.buildMatrix matrix
  simp only [matrixGet, Array.getElem?_ofFn, i.isLt, j.isLt, dite_true, Option.getD_some]
  set nbrs : Array (List ℕ) := Array.ofFn fun y : Fin 26 =>
    (List.range 26).filter fun x => (adj.getD y.val 0).testBit x
  have hnbrs (y : Site) : nbrs.getD y.val [] = ((neighbors w).get y).map Fin.val := by
    rw [Array.getD_eq_getD_getElem?]
    simp only [nbrs, neighbors, Array.getElem?_ofFn, y.isLt,
      dite_true, Option.getD_some, vector_get_ofFn]
    have hfr : List.range 26 = (List.finRange 26).map Fin.val := by decide
    have hpred : (fun x => (adj.getD y.val 0).testBit x) ∘ Fin.val =
        (fun x : Site => decide (∃ f ∈ annulus w, x ∈ f ∧ y ∈ f)) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [Function.comp_apply, buildAdj_spec w x y, decide_eq_true_eq]
      rfl
    rw [hfr, List.filter_map, hpred]
  have hp0 (x : Site) :
      ((Array.ofFn fun z : Fin 26 =>
          if (z.val == i.val || z.val == (i.val + 1) % 17) = true then some z.val else none).getD
        x.val none) = (seed i).get x := by
    simp only [seed, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, x.isLt, dite_true,
      Option.getD_some, vector_get_ofFn]
    have hiff : (x.val == i.val || x.val == (i.val + 1) % 17) = true ↔ touches i x := by
      simp [touches, Fin.ext_iff, O, slot_succ_val]
    by_cases h : touches i x
    · simp [h, hiff.mpr h]
    · have hf : (x.val == i.val || x.val == (i.val + 1) % 17) = false :=
        Bool.eq_false_iff.mpr (fun ht => h (hiff.mp ht))
      simp [h, hf]
  have hext (k : ℕ) (pA : Array (Option ℕ)) (pV : Layer)
      (hp : ∀ x : Site, pA.getD x.val none = pV.get x) (y : Site) :
      (DiskCovering.N29.Lower.NativeKernel.Ear.extendLayer nbrs (26 ^ (k + 1)) pA).getD
        y.val none = (extend (neighbors w) k pV).get y := by
    unfold DiskCovering.N29.Lower.NativeKernel.Ear.extendLayer extend
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left y.isLt, Option.getD_some,
      vector_get_ofFn, hnbrs y, List.findSome?_map]
    have hfn : ((fun x => pA.getD x none) ∘ Fin.val) = (fun x : Site => pV.get x) := by
      funext x; exact hp x
    rw [hfn]
    generalize ((neighbors w).get y).findSome? (fun x => pV.get x) = opt
    cases opt <;> rfl
  set p0A := Array.ofFn fun x : Fin 26 =>
    if (x.val == i.val || x.val == (i.val + 1) % 17) = true then some x.val else none
  set p1A := DiskCovering.N29.Lower.NativeKernel.Ear.extendLayer nbrs 26 p0A
  set p2A := DiskCovering.N29.Lower.NativeKernel.Ear.extendLayer nbrs 676 p1A
  set p3A := DiskCovering.N29.Lower.NativeKernel.Ear.extendLayer nbrs 17576 p2A
  have hp1 : ∀ x : Site, p1A.getD x.val none = (extend (neighbors w) 0 (seed i)).get x :=
    hext 0 p0A (seed i) hp0
  have hp2 : ∀ x : Site, p2A.getD x.val none =
      (extend (neighbors w) 1 (extend (neighbors w) 0 (seed i))).get x :=
    hext 1 p1A _ hp1
  have hp3 : ∀ x : Site, p3A.getD x.val none =
      (extend (neighbors w) 2 (extend (neighbors w) 1 (extend (neighbors w) 0 (seed i)))).get x :=
    hext 2 p2A _ hp2
  have hq (pA : Array (Option ℕ)) (pV : Layer)
      (hp : ∀ x : Site, pA.getD x.val none = pV.get x) :
      (pA.getD j.val none).or (pA.getD ((j.val + 1) % 17) none) =
        (pV.get (O j)).or (pV.get (O (j + 1))) := by
    have hj0 : pA.getD j.val none = pV.get (O j) := hp (O j)
    have hj1 : pA.getD ((j.val + 1) % 17) none = pV.get (O (j + 1)) := by
      have := hp (O (j + 1))
      simpa [O, slot_succ_val] using this
    rw [hj0, hj1]
  have hinit : (if (i.val == j.val) = true then (0 : ℤ) else
      DiskCovering.N29.Lower.NativeKernel.Ear.top) =
      if i = j then 0 else 2 * den := by
    have htop : DiskCovering.N29.Lower.NativeKernel.Ear.top = 2 * den := rfl
    rw [htop]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
      simp [h, hv]
  have hfr4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  have hl0 : (layers (neighbors w) i).get 0 = seed i := rfl
  have hl1 : (layers (neighbors w) i).get 1 = extend (neighbors w) 0 (seed i) := rfl
  have hl2 : (layers (neighbors w) i).get 2 =
      extend (neighbors w) 1 (extend (neighbors w) 0 (seed i)) := rfl
  have hl3 : (layers (neighbors w) i).get 3 =
      extend (neighbors w) 2 (extend (neighbors w) 1 (extend (neighbors w) 0 (seed i))) := rfl
  have hpcode (pV : Layer) (h : Fin 4) :
      pathCode pV j h = ((pV.get (O j)).or (pV.get (O (j + 1)))).map
        (fun raw => 2 + h.val * 456976 + raw) := by
    unfold pathCode
    cases (pV.get (O j)).or (pV.get (O (j + 1))) <;> rfl
  have hc0 : pathCode (seed i) j 0 = (((seed i).get (O j)).or ((seed i).get (O (j + 1)))).map
      (fun raw => 2 + 0 * 456976 + raw) := hpcode _ _
  have hc1 : pathCode (extend (neighbors w) 0 (seed i)) j 1 =
      (((extend (neighbors w) 0 (seed i)).get (O j)).or
        ((extend (neighbors w) 0 (seed i)).get (O (j + 1)))).map
      (fun raw => 2 + 1 * 456976 + raw) := hpcode _ _
  have hc2 : pathCode (extend (neighbors w) 1 (extend (neighbors w) 0 (seed i))) j 2 =
      (((extend (neighbors w) 1 (extend (neighbors w) 0 (seed i))).get (O j)).or
        ((extend (neighbors w) 1 (extend (neighbors w) 0 (seed i))).get (O (j + 1)))).map
      (fun raw => 2 + 2 * 456976 + raw) := hpcode _ _
  have hc3 : pathCode (extend (neighbors w) 2 (extend (neighbors w) 1
        (extend (neighbors w) 0 (seed i)))) j 3 =
      (((extend (neighbors w) 2 (extend (neighbors w) 1 (extend (neighbors w) 0 (seed i)))).get
        (O j)).or ((extend (neighbors w) 2 (extend (neighbors w) 1
          (extend (neighbors w) 0 (seed i)))).get (O (j + 1)))).map
      (fun raw => 2 + 3 * 456976 + raw) := hpcode _ _
  have hcs (best : ℤ) (c : ℕ) :
      DiskCovering.N29.Lower.NativeKernel.Ear.cheapestStep adj i.val j.val best c =
        if lawful w i j c then min best (costInt i j c) else best :=
    cheapestStep_eq w i j best c
  rw [hq p0A (seed i) hp0, hq p1A _ hp1, hq p2A _ hp2, hq p3A _ hp3]
  unfold cheapest
  rw [List.foldl_cons, List.foldl_cons, foldl_filterMap_eq, hfr4]
  simp only [List.foldl_cons, List.foldl_nil, hl0, hl1, hl2, hl3, hc0, hc1, hc2, hc3]
  generalize ((seed i).get (O j)).or ((seed i).get (O (j + 1))) = q0
  generalize ((extend (neighbors w) 0 (seed i)).get (O j)).or
    ((extend (neighbors w) 0 (seed i)).get (O (j + 1))) = q1
  generalize ((extend (neighbors w) 1 (extend (neighbors w) 0 (seed i))).get (O j)).or
    ((extend (neighbors w) 1 (extend (neighbors w) 0 (seed i))).get (O (j + 1))) = q2
  generalize ((extend (neighbors w) 2 (extend (neighbors w) 1 (extend (neighbors w) 0 (seed i)))).get
    (O j)).or ((extend (neighbors w) 2 (extend (neighbors w) 1
      (extend (neighbors w) 0 (seed i)))).get (O (j + 1))) = q3
  cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;>
    simp only [Option.map_none, Option.map_some, hcs, hinit, Fin.eta]

private theorem relaxStep_get (M : Array (Array ℤ)) (k i j : Slot) :
    matrixGet (2 * den) (DiskCovering.N29.Lower.NativeKernel.Ear.relaxStep M k.val) i j =
      matrixGet (2 * den) (relax (2 * den) M k) i j := by
  unfold DiskCovering.N29.Lower.NativeKernel.Ear.relaxStep
  rw [relax, matrixOfFn_get]
  simp only [matrixGet, Array.getElem?_ofFn, i.isLt, j.isLt, dite_true, Option.getD_some,
    Array.getD_eq_getD_getElem?]
  have htop : DiskCovering.N29.Lower.NativeKernel.Ear.top = 2 * den := rfl
  rw [htop]
  split_ifs <;> omega

private theorem relax_mono (top : ℤ) (M : Array (Array ℤ)) (k i j : Slot) :
    matrixGet top (relax top M k) i j ≤ matrixGet top M i j := by
  rw [relax, matrixOfFn_get]
  exact min_le_left _ _

private theorem foldl_relax_mono (top : ℤ) (ks : List Slot) (M : Array (Array ℤ)) (i j : Slot) :
    matrixGet top (ks.foldl (relax top) M) i j ≤ matrixGet top M i j := by
  induction ks generalizing M with
  | nil => exact le_rfl
  | cons k ks ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (relax top M k)) (relax_mono top M k i j)

private theorem foldl_relax_congr (top : ℤ) (ks : List Slot) (M₁ M₂ : Array (Array ℤ))
    (h : ∀ i j : Slot, matrixGet top M₁ i j = matrixGet top M₂ i j) :
    ∀ i j : Slot, matrixGet top (ks.foldl (relax top) M₁) i j =
      matrixGet top (ks.foldl (relax top) M₂) i j := by
  induction ks generalizing M₁ M₂ with
  | nil => exact h
  | cons k ks ih =>
    simp only [List.foldl_cons]
    apply ih
    intro i j
    rw [relax, relax, matrixOfFn_get, matrixOfFn_get, h i j, h i k, h k j]

private theorem finRange17_drop (k : ℕ) (hk : k < 17) :
    (List.finRange 17).drop k = ⟨k, hk⟩ :: (List.finRange 17).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

private theorem checkCloseAux_eq :
    ∀ (n k : ℕ), k ≤ 17 → 17 - k = n → ∀ (M : Array (Array ℤ)),
      DiskCovering.N29.Lower.NativeKernel.Ear.checkCloseAux M k =
        decide (∀ i : Slot,
          0 ≤ matrixGet (2 * den) (((List.finRange 17).drop k).foldl (relax (2 * den)) M) i i)
  | 0, k, hk, hn, M => by
    have hk17 : k = 17 := by omega
    subst hk17
    rw [DiskCovering.N29.Lower.NativeKernel.Ear.checkCloseAux]
    simp only [lt_self_iff_false, ite_false]
    have hdrop : (List.finRange 17).drop 17 = [] := by decide
    rw [hdrop, List.foldl_nil]
    apply Bool.eq_iff_iff.mpr
    rw [allRangeFrom_iff, decide_eq_true_eq]
    have htop : DiskCovering.N29.Lower.NativeKernel.Ear.top = 2 * den := rfl
    constructor
    · intro h i
      have hi := h i.val (Nat.zero_le _) (by omega)
      simp only [decide_eq_true_eq, Array.getD_eq_getD_getElem?, htop] at hi
      exact hi
    · intro h i _ hi
      simp only [decide_eq_true_eq, Array.getD_eq_getD_getElem?, htop]
      exact h ⟨i, by omega⟩
  | n + 1, k, hk, hn, M => by
    have hlt : k < 17 := by omega
    rw [DiskCovering.N29.Lower.NativeKernel.Ear.checkCloseAux]
    rw [ite_eq_left hlt]
    rw [finRange17_drop k hlt, List.foldl_cons]
    have htop : DiskCovering.N29.Lower.NativeKernel.Ear.top = 2 * den := rfl
    have hdiag : (M.getD k #[]).getD k DiskCovering.N29.Lower.NativeKernel.Ear.top =
        matrixGet (2 * den) M ⟨k, hlt⟩ ⟨k, hlt⟩ := by
      simp [matrixGet, Array.getD_eq_getD_getElem?, htop]
    rw [hdiag]
    by_cases hneg : matrixGet (2 * den) M ⟨k, hlt⟩ ⟨k, hlt⟩ < 0
    · rw [ite_eq_left hneg]
      symm
      apply decide_eq_false
      intro hall
      have hle := foldl_relax_mono (2 * den) ((List.finRange 17).drop (k + 1))
        (relax (2 * den) M ⟨k, hlt⟩) ⟨k, hlt⟩ ⟨k, hlt⟩
      have hle2 := relax_mono (2 * den) M ⟨k, hlt⟩ ⟨k, hlt⟩ ⟨k, hlt⟩
      have hge := hall ⟨k, hlt⟩
      omega
    · rw [ite_eq_right hneg]
      rw [checkCloseAux_eq n (k + 1) (by omega) (by omega)
        (DiskCovering.N29.Lower.NativeKernel.Ear.relaxStep M k)]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor <;> intro hall i
      · have heq := foldl_relax_congr (2 * den) ((List.finRange 17).drop (k + 1))
          (DiskCovering.N29.Lower.NativeKernel.Ear.relaxStep M k)
          (relax (2 * den) M ⟨k, hlt⟩) (fun a b => relaxStep_get M ⟨k, hlt⟩ a b) i i
        rw [← heq]; exact hall i
      · have heq := foldl_relax_congr (2 * den) ((List.finRange 17).drop (k + 1))
          (DiskCovering.N29.Lower.NativeKernel.Ear.relaxStep M k)
          (relax (2 * den) M ⟨k, hlt⟩) (fun a b => relaxStep_get M ⟨k, hlt⟩ a b) i i
        rw [heq]; exact hall i

theorem check_eq_native : @check = @checkNative := by
  funext w
  unfold check checkNative closed closeFrom
    DiskCovering.N29.Lower.NativeKernel.Ear.screenCheck
  rw [checkCloseAux_eq 17 0 (by omega) rfl]
  simp only [List.drop_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor <;> intro hall i
  · have heq := foldl_relax_congr (2 * den) (List.finRange 17)
      (DiskCovering.N29.Lower.NativeKernel.Ear.buildMatrix
        (DiskCovering.N29.Lower.NativeKernel.Ear.buildAdj
          (Array.ofFn fun k : Slot => w k)))
      (matrix w) (buildMatrix_eq w) i i
    rw [heq]; exact hall i
  · have heq := foldl_relax_congr (2 * den) (List.finRange 17)
      (DiskCovering.N29.Lower.NativeKernel.Ear.buildMatrix
        (DiskCovering.N29.Lower.NativeKernel.Ear.buildAdj
          (Array.ofFn fun k : Slot => w k)))
      (matrix w) (buildMatrix_eq w) i i
    rw [← heq]; exact hall i

def closedNative (w : Slot → ℕ) : Array (Array ℤ) :=
  DiskCovering.N29.Lower.NativeKernel.EarExt.screenClosed
    (Array.ofFn fun i : Slot => w i)

private theorem closeMatrixAux_spec :
    ∀ (n k : ℕ), k ≤ 17 → 17 - k = n → ∀ (M : Array (Array ℤ)),
      (M.size = 17 ∧ ∀ i < 17, (M.getD i #[]).size = 17) →
      let res := DiskCovering.N29.Lower.NativeKernel.EarExt.closeMatrixAux M k
      (res.size = 17 ∧ ∀ i < 17, (res.getD i #[]).size = 17) ∧
      ∀ i j : Slot, matrixGet (2 * den) res i j =
        matrixGet (2 * den) (((List.finRange 17).drop k).foldl (relax (2 * den)) M) i j
  | 0, k, hk, _, M, hsz => by
    have hk17 : k = 17 := by omega
    subst hk17
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.closeMatrixAux
    simp only [lt_self_iff_false, ite_false]
    have hdrop : (List.finRange 17).drop 17 = [] := by decide
    rw [hdrop, List.foldl_nil]
    exact ⟨hsz, fun _ _ => rfl⟩
  | n + 1, k, hk, hn, M, _ => by
    have hlt : k < 17 := by omega
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.closeMatrixAux
    rw [ite_eq_left hlt]
    have hstep_sz : (DiskCovering.N29.Lower.NativeKernel.Ear.relaxStep M k).size = 17 ∧
        ∀ i < 17, ((DiskCovering.N29.Lower.NativeKernel.Ear.relaxStep M k).getD i #[]).size = 17 := by
      unfold DiskCovering.N29.Lower.NativeKernel.Ear.relaxStep
      refine ⟨by simp, fun i hi => ?_⟩
      simp [Array.getD_eq_getD_getElem?, hi]
    have ih := closeMatrixAux_spec n (k + 1) (by omega) (by omega)
      (DiskCovering.N29.Lower.NativeKernel.Ear.relaxStep M k) hstep_sz
    refine ⟨ih.1, fun i j => ?_⟩
    rw [ih.2 i j, finRange17_drop k hlt, List.foldl_cons]
    exact foldl_relax_congr (2 * den) ((List.finRange 17).drop (k + 1)) _ _
      (fun a b => relaxStep_get M ⟨k, hlt⟩ a b) i j

private theorem foldl_relax_size (top : ℤ) (ks : List Slot) (M : Array (Array ℤ))
    (hsz : M.size = 17 ∧ ∀ i < 17, (M.getD i #[]).size = 17) :
    (ks.foldl (relax top) M).size = 17 ∧
      ∀ i < 17, ((ks.foldl (relax top) M).getD i #[]).size = 17 := by
  induction ks generalizing M with
  | nil => exact hsz
  | cons k ks ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold relax matrixOfFn
    refine ⟨by simp, fun i hi => ?_⟩
    simp [Array.getD_eq_getD_getElem?, hi]

@[csimp] theorem closed_eq_native : @closed = @closedNative := by
  funext w
  unfold closed closedNative closeFrom DiskCovering.N29.Lower.NativeKernel.EarExt.screenClosed
  set M1 := DiskCovering.N29.Lower.NativeKernel.Ear.buildMatrix
    (DiskCovering.N29.Lower.NativeKernel.Ear.buildAdj (Array.ofFn fun i : Slot => w i))
  set M2 := matrix w
  have hM1 : M1.size = 17 ∧ ∀ i < 17, (M1.getD i #[]).size = 17 := by
    unfold M1 DiskCovering.N29.Lower.NativeKernel.Ear.buildMatrix
    refine ⟨by simp, fun i hi => ?_⟩
    simp [Array.getD_eq_getD_getElem?, hi]
  have hM2 : M2.size = 17 ∧ ∀ i < 17, (M2.getD i #[]).size = 17 := by
    unfold M2 matrix
    refine ⟨by simp, fun i hi => ?_⟩
    simp [Array.getD_eq_getD_getElem?, hi]
  have hL := foldl_relax_size (2 * den) (List.finRange 17) M2 hM2
  have hR := closeMatrixAux_spec 17 0 (by omega) rfl M1 hM1
  apply Array.ext
  · rw [hL.1, hR.1.1]
  · intro i hi1 hi2
    have hi17 : i < 17 := by omega
    have hr1 : ((List.finRange 17).foldl (relax (2 * den)) M2)[i].size = 17 := by
      have := hL.2 i hi17
      rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1, Option.getD_some] at this
    have hr2 : (DiskCovering.N29.Lower.NativeKernel.EarExt.closeMatrixAux M1 0)[i].size = 17 := by
      have := hR.1.2 i hi17
      rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2, Option.getD_some] at this
    apply Array.ext
    · exact hr1.trans hr2.symm
    · intro j hj1 hj2
      have hj17 : j < 17 := by omega
      have hget := hR.2 ⟨i, hi17⟩ ⟨j, hj17⟩
      rw [List.drop_zero, foldl_relax_congr (2 * den) (List.finRange 17) M1 M2 (buildMatrix_eq w)] at hget
      simp only [matrixGet, Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2,
        Option.getD_some, Array.getElem?_eq_getElem hj1, Array.getElem?_eq_getElem hj2] at hget
      exact hget.symm

/-! ### Fast `UInt32` bitmask + `UInt64` flat-array Floyd-Warshall bridge -/

private def bitSet32 (u : UInt32) (x : Site) : Prop :=
  ((u &&& ((1 : UInt32) <<< x.val.toUInt32)) != 0) = true

private theorem uint32_ne_zero_iff (u : UInt32) : ((u != 0) = true) ↔ u.toNat ≠ 0 := by
  rw [bne_iff_ne, ne_eq, ne_eq]
  constructor
  · intro h h0; apply h
    have : u.toNat = (0 : UInt32).toNat := h0
    exact UInt32.toNat_inj.mp this
  · intro h h0; exact h (by rw [h0]; rfl)

private theorem nat_or_ne_zero (a b : ℕ) : (a ||| b) ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  constructor
  · intro h
    by_contra hnot
    have ha : a = 0 := by_contra fun ha' => hnot (Or.inl ha')
    have hb : b = 0 := by_contra fun hb' => hnot (Or.inr hb')
    rw [ha, hb] at h
    exact h rfl
  · rintro (ha | hb) h0
    · apply ha
      apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit k) h0
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
      rw [Nat.zero_testBit]; exact hk.1
    · apply hb
      apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit k) h0
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk
      rw [Nat.zero_testBit]; exact hk.2

private theorem bitSet32_zero (x : Site) : ¬ bitSet32 0 x := by
  simp [bitSet32]

private theorem bitSet32_unit (x y : Site) :
    bitSet32 ((1 : UInt32) <<< x.val.toUInt32) y ↔ y = x := by
  have h : ∀ a b : Site, ((((1 : UInt32) <<< a.val.toUInt32) &&& ((1 : UInt32) <<< b.val.toUInt32)) != 0) = (b == a) := by
    decide
  simp [bitSet32, h x y]

private theorem bitSet32_or (a b : UInt32) (x : Site) :
    bitSet32 (a ||| b) x ↔ bitSet32 a x ∨ bitSet32 b x := by
  unfold bitSet32
  set c : UInt32 := (1 : UInt32) <<< x.val.toUInt32
  rw [uint32_ne_zero_iff, uint32_ne_zero_iff, uint32_ne_zero_iff]
  have hnat : ((a ||| b) &&& c).toNat = (a &&& c).toNat ||| (b &&& c).toNat := by
    simp only [UInt32.toNat_and, UInt32.toNat_or]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases a.toNat.testBit k <;> cases b.toNat.testBit k <;> cases c.toNat.testBit k <;> rfl
  rw [hnat, nat_or_ne_zero]

private theorem bitSet32_ofNat (n : ℕ) (hn : n < 67108864) (x : Site) :
    bitSet32 n.toUInt32 x ↔ n.testBit x.val = true := by
  unfold bitSet32
  have hpow : ∀ z : Site, ((1 : UInt32) <<< z.val.toUInt32).toNat = 2 ^ z.val := by decide
  have hn32 : n.toUInt32.toNat = n := by
    simp only [Nat.toUInt32]
    exact Nat.mod_eq_of_lt (by omega)
  rw [uint32_ne_zero_iff, UInt32.toNat_and, hn32, hpow x]
  have hand : n &&& 2 ^ x.val = if n.testBit x.val then 2 ^ x.val else 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases htb : n.testBit x.val = true
    · simp only [htb, ite_true, Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hxk : x.val = k
      · subst hxk; simp [htb]
      · simp [hxk]
    · simp only [htb, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hxk : x.val = k
      · subst hxk; simp [htb]
      · simp [hxk]
  rw [hand]
  by_cases htb : n.testBit x.val = true
  · simp [htb]
  · simp [htb]

private theorem addTri26_lt_pow26 (adj : Array ℕ) (hsz : adj.size = 26)
    (hbound : ∀ y < 26, adj.getD y 0 < 2 ^ 26) (a b c : ℕ) (ha : a < 26) (hb : b < 26) (hc : c < 26) :
    ∀ y < 26, (DiskCovering.N29.Lower.NativeKernel.Ear.addTri26 adj a b c).getD y 0 < 2 ^ 26 := by
  unfold DiskCovering.N29.Lower.NativeKernel.Ear.addTri26
  have hsh : ∀ k < 26, (1 <<< k) < 2 ^ 26 := by
    intro k hk; rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) hk
  have hm : ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c)) < 2 ^ 26 :=
    Nat.or_lt_two_pow (Nat.or_lt_two_pow (hsh a ha) (hsh b hb)) (hsh c hc)
  have h1 := set_getD_26 adj hsz a ha (adj.getD a 0 ||| ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c)))
  set adj1 := adj.set! a (adj.getD a 0 ||| ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c)))
  have hb1 : ∀ y < 26, adj1.getD y 0 < 2 ^ 26 := by
    intro y hy; rw [(h1 y).2]; split_ifs
    · exact Nat.or_lt_two_pow (hbound a ha) hm
    · exact hbound y hy
  have h2 := set_getD_26 adj1 (h1 0).1 b hb (adj1.getD b 0 ||| ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c)))
  set adj2 := adj1.set! b (adj1.getD b 0 ||| ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c)))
  have hb2 : ∀ y < 26, adj2.getD y 0 < 2 ^ 26 := by
    intro y hy; rw [(h2 y).2]; split_ifs
    · exact Nat.or_lt_two_pow (hb1 b hb) hm
    · exact hb1 y hy
  have h3 := set_getD_26 adj2 (h2 0).1 c hc (adj2.getD c 0 ||| ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c)))
  intro y hy; rw [(h3 y).2]; split_ifs
  · exact Nat.or_lt_two_pow (hb2 c hc) hm
  · exact hb2 y hy

private theorem addInnerLoop_lt_pow26 (c0 i0 : ℕ) (hi0 : i0 < 26) :
    ∀ h adj, adj.size = 26 → (∀ y < 26, adj.getD y 0 < 2 ^ 26) →
      (DiskCovering.N29.Lower.NativeKernel.Ear.addInnerLoop c0 i0 h adj).size = 26 ∧
      ∀ y < 26, (DiskCovering.N29.Lower.NativeKernel.Ear.addInnerLoop c0 i0 h adj).getD y 0 < 2 ^ 26
  | 0, _, hsz, hb => ⟨hsz, hb⟩
  | h + 1, adj, hsz, hb => by
    unfold DiskCovering.N29.Lower.NativeKernel.Ear.addInnerLoop
    have ih := addInnerLoop_lt_pow26 c0 i0 hi0 h adj hsz hb
    set adj' := DiskCovering.N29.Lower.NativeKernel.Ear.addInnerLoop c0 i0 h adj
    exact ⟨(addTri26_spec adj' ih.1 _ _ i0 (by omega) (by omega) hi0).1,
      addTri26_lt_pow26 adj' ih.1 ih.2 _ _ i0 (by omega) (by omega) hi0⟩

private theorem buildAdjLoop_lt_pow26 (wa cur : Array ℕ) :
    ∀ n (_hn : n ≤ 17),
      (DiskCovering.N29.Lower.NativeKernel.Ear.buildAdjLoop wa cur n (Array.replicate 26 0)).size = 26 ∧
      ∀ y < 26, (DiskCovering.N29.Lower.NativeKernel.Ear.buildAdjLoop
        wa cur n (Array.replicate 26 0)).getD y 0 < 2 ^ 26
  | 0, _ => by
    refine ⟨by simp [DiskCovering.N29.Lower.NativeKernel.Ear.buildAdjLoop], fun y hy => ?_⟩
    simp [DiskCovering.N29.Lower.NativeKernel.Ear.buildAdjLoop, hy]
  | n + 1, hn => by
    unfold DiskCovering.N29.Lower.NativeKernel.Ear.buildAdjLoop
    have ih := buildAdjLoop_lt_pow26 wa cur n (by omega)
    set adj' := DiskCovering.N29.Lower.NativeKernel.Ear.buildAdjLoop wa cur n (Array.replicate 26 0)
    dsimp only
    by_cases h0 : (wa.getD n 0 == 0) = true
    · rw [ite_eq_left h0]
      exact ⟨(addTri26_spec adj' ih.1 ((n + 16) % 17) n ((n + 1) % 17) (by omega) (by omega) (by omega)).1,
        addTri26_lt_pow26 adj' ih.1 ih.2 ((n + 16) % 17) n ((n + 1) % 17) (by omega) (by omega) (by omega)⟩
    · rw [ite_eq_right h0]
      have hfin : (if (wa.getD ((n + 1) % 17) 0 == 0) = true then (n + 2) % 17 else (n + 1) % 17) < 26 := by
        split_ifs <;> omega
      have htri_sz := (addTri26_spec adj' ih.1 (17 + cur.getD (n + 1) 0 % 9) n _
        (by omega) (by omega) hfin).1
      have htri_lt := addTri26_lt_pow26 adj' ih.1 ih.2 (17 + cur.getD (n + 1) 0 % 9) n _
        (by omega) (by omega) hfin
      exact addInnerLoop_lt_pow26 (cur.getD n 0) n (by omega) (wa.getD n 0 - 1) _ htri_sz htri_lt

private theorem buildAdj32_spec (w : Slot → ℕ) (x y : Site) :
    bitSet32 ((DiskCovering.N29.Lower.NativeKernel.EarExt.buildAdj32
      (Array.ofFn fun i : Slot => w i)).getD x.val 0) y ↔ links w x y := by
  unfold DiskCovering.N29.Lower.NativeKernel.EarExt.buildAdj32
  set wa := Array.ofFn fun i : Slot => w i
  set adj := DiskCovering.N29.Lower.NativeKernel.Ear.buildAdj wa
  have hbd := buildAdjLoop_lt_pow26 wa (DiskCovering.N29.Lower.NativeKernel.Ear.cursorArr wa) 17 le_rfl
  have hsz : adj.size = 26 := hbd.1
  have hlt : x.val < adj.size := by omega
  have hget : (adj.map Nat.toUInt32).getD x.val 0 = (adj.getD x.val 0).toUInt32 := by
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, Option.getD_some]
  have hlt26 : adj.getD x.val 0 < 67108864 := hbd.2 x.val x.isLt
  rw [hget, bitSet32_ofNat _ hlt26 y, buildAdj_spec w y x]
  constructor <;> rintro ⟨f, hf, h1, h2⟩ <;> exact ⟨f, hf, h2, h1⟩

private theorem expandMask32Aux_spec (w : Slot → ℕ) (m : UInt32) :
    ∀ (k : ℕ) (_hk : k ≤ 26) (acc : UInt32) (y : Site),
      bitSet32 (DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32Aux
        (DiskCovering.N29.Lower.NativeKernel.EarExt.buildAdj32
          (Array.ofFn fun i : Slot => w i)) m k acc) y ↔
      bitSet32 acc y ∨ ∃ x : Site, x.val < k ∧ bitSet32 m x ∧ links w x y
  | 0, _, acc, y => by
    simp [DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32Aux]
  | k + 1, hk, acc, y => by
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32Aux
    rw [expandMask32Aux_spec w m k (by omega) _ y]
    set xk : Site := ⟨k, by omega⟩
    by_cases hm : bitSet32 m xk
    · have hcond : ((m &&& ((1 : UInt32) <<< k.toUInt32)) != 0) = true := hm
      rw [ite_eq_left hcond, bitSet32_or, buildAdj32_spec w xk y]
      constructor
      · rintro ((ha | hlk) | ⟨x, hx, hmx, hxy⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨xk, by simp [xk], hm, hlk⟩
        · exact Or.inr ⟨x, by omega, hmx, hxy⟩
      · rintro (ha | ⟨x, hx, hmx, hxy⟩)
        · exact Or.inl (Or.inl ha)
        · by_cases heq : x.val = k
          · have : x = xk := Fin.ext heq; subst this; exact Or.inl (Or.inr hxy)
          · exact Or.inr ⟨x, by omega, hmx, hxy⟩
    · have hcond : ¬(((m &&& ((1 : UInt32) <<< k.toUInt32)) != 0) = true) := hm
      rw [ite_eq_right hcond]
      constructor
      · rintro (ha | ⟨x, hx, hmx, hxy⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨x, by omega, hmx, hxy⟩
      · rintro (ha | ⟨x, hx, hmx, hxy⟩)
        · exact Or.inl ha
        · by_cases heq : x.val = k
          · have : x = xk := Fin.ext heq; subst this; exact (hm hmx).elim
          · exact Or.inr ⟨x, by omega, hmx, hxy⟩

private theorem expandMask32_spec (w : Slot → ℕ) (m : UInt32) (y : Site) :
    bitSet32 (DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32
      (DiskCovering.N29.Lower.NativeKernel.EarExt.buildAdj32
        (Array.ofFn fun i : Slot => w i)) m) y ↔
    ∃ x : Site, bitSet32 m x ∧ links w x y := by
  unfold DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32
  rw [expandMask32Aux_spec w m 26 le_rfl 0 y]
  constructor
  · rintro (h0 | ⟨x, _, hmx, hxy⟩)
    · exact (bitSet32_zero y h0).elim
    · exact ⟨x, hmx, hxy⟩
  · rintro ⟨x, hmx, hxy⟩
    exact Or.inr ⟨x, x.isLt, hmx, hxy⟩

private theorem point_add_pow (raw y : ℕ) (k : ℕ) (hraw : raw < 26 ^ (k + 1)) (hy : y < 26) :
    (∀ t ≤ k, point (raw + y * 26 ^ (k + 1)) t = point raw t) ∧
    point (raw + y * 26 ^ (k + 1)) (k + 1) = ⟨y, hy⟩ := by
  constructor
  · intro t ht
    apply Fin.ext
    simp only [point, Fin.val_natCast]
    have hpow : 26 ^ (k + 1) = 26 ^ t * 26 ^ (k + 1 - t) := by
      rw [← pow_add]; congr 1; omega
    have hmul : 26 ^ (k + 1 - t) = 26 * 26 ^ (k - t) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm y, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
    rw [hmul, show y * (26 * 26 ^ (k - t)) = (y * 26 ^ (k - t)) * 26 by ring, Nat.add_mul_mod_self_right]
  · apply Fin.ext
    simp only [point, Fin.val_natCast]
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hraw, zero_add, Nat.mod_eq_of_lt hy]

private theorem layer_extend_spec (w : Slot → ℕ) (i : Slot) (k : ℕ) (p : Layer) (m : UInt32)
    (his : ∀ x : Site, (p.get x).isSome = true ↔ bitSet32 m x)
    (hpath : ∀ x : Site, ∀ raw, p.get x = some raw →
      raw < 26 ^ (k + 1) ∧ touches i (point raw 0) ∧ point raw k = x ∧
      ∀ t : Fin k, links w (point raw t.val) (point raw (t.val + 1))) :
    let p' := extend (neighbors w) k p
    let m' := DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32
      (DiskCovering.N29.Lower.NativeKernel.EarExt.buildAdj32
        (Array.ofFn fun s : Slot => w s)) m
    (∀ y : Site, (p'.get y).isSome = true ↔ bitSet32 m' y) ∧
    (∀ y : Site, ∀ raw', p'.get y = some raw' →
      raw' < 26 ^ (k + 2) ∧ touches i (point raw' 0) ∧ point raw' (k + 1) = y ∧
      ∀ t : Fin (k + 1), links w (point raw' t.val) (point raw' (t.val + 1))) := by
  have hmem_nbr (x y : Site) : x ∈ (neighbors w).get y ↔ links w x y := by
    simp [neighbors, vector_get_ofFn, links]
  have hbind (y : Site) : (extend (neighbors w) k p).get y =
      (((neighbors w).get y).findSome? (fun x => p.get x)).map (fun raw => raw + y.val * 26 ^ (k + 1)) := by
    unfold extend; rw [vector_get_ofFn]
    cases ((neighbors w).get y).findSome? (fun x => p.get x) <;> rfl
  constructor
  · intro y
    rw [hbind y, Option.isSome_map, List.isSome_findSome?, List.any_eq_true, expandMask32_spec w m y]
    simp only [hmem_nbr, his]
    constructor
    · rintro ⟨x, hxy, hmx⟩; exact ⟨x, hmx, hxy⟩
    · rintro ⟨x, hmx, hxy⟩; exact ⟨x, hxy, hmx⟩
  · intro y raw' hsome
    rw [hbind y, Option.map_eq_some_iff] at hsome
    rcases hsome with ⟨raw, hfind, rfl⟩
    have hex := List.exists_of_findSome?_eq_some hfind
    rcases hex with ⟨x, hxy_mem, hpx⟩
    have hxy : links w x y := (hmem_nbr x y).mp hxy_mem
    obtain ⟨hlt, ht0, hpk, hlinks⟩ := hpath x raw hpx
    have hpt := point_add_pow raw y.val k hlt y.isLt
    have hlt' : raw + y.val * 26 ^ (k + 1) < 26 ^ (k + 2) := by
      have : 26 ^ (k + 2) = 26 * 26 ^ (k + 1) := by rw [pow_succ']
      have hy25 : y.val ≤ 25 := by omega
      nlinarith [Nat.two_pow_pos (k + 1)]
    refine ⟨hlt', by rwa [hpt.1 0 (Nat.zero_le _)], hpt.2, fun t => ?_⟩
    by_cases htk : t.val < k
    · rw [hpt.1 t.val (by omega), hpt.1 (t.val + 1) (by omega)]
      exact hlinks ⟨t.val, htk⟩
    · have hteq : t.val = k := by omega
      rw [hteq, hpt.1 k le_rfl, hpt.2, hpk]
      exact hxy

private theorem mask_inter_jMask_iff (m : UInt32) (j : Slot) :
    ((m &&& (((1 : UInt32) <<< j.val.toUInt32) ||| ((1 : UInt32) <<< ((j.val + 1) % 17).toUInt32))) != 0) = true ↔
      bitSet32 m (O j) ∨ bitSet32 m (O (j + 1)) := by
  unfold bitSet32
  have ho1 : (O (j + 1)).val = (j.val + 1) % 17 := by simp [O, slot_succ_val]
  have ho0 : (O j).val = j.val := rfl
  rw [ho0, ho1, uint32_ne_zero_iff, uint32_ne_zero_iff, uint32_ne_zero_iff]
  have hnat : (m &&& (((1 : UInt32) <<< j.val.toUInt32) ||| ((1 : UInt32) <<< ((j.val + 1) % 17).toUInt32))).toNat =
      (m &&& ((1 : UInt32) <<< j.val.toUInt32)).toNat |||
      (m &&& ((1 : UInt32) <<< ((j.val + 1) % 17).toUInt32)).toNat := by
    simp only [UInt32.toNat_and, UInt32.toNat_or]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_left]
  rw [hnat, nat_or_ne_zero]

private theorem step_threshold_iff :
    ∀ (i j : Slot) (h : Fin 4),
      ((steps i j : ℚ) * arcTurnCap < 1 - bound h) ↔
        (j.val + 17 - i.val) % 17 ≤ ![13, 11, 10, 9] h := by
  intro i j h
  have hs : steps i j = (j.val + 17 - i.val) % 17 := rfl
  rw [hs]
  set s := (j.val + 17 - i.val) % 17
  fin_cases h <;> norm_num [arcTurnCap, bound, Matrix.cons_val] <;>
    constructor <;> intro hh
  · have : (s : ℚ) < 14 := by linarith
    have : s < 14 := by exact_mod_cast this
    omega
  · have : (s : ℚ) ≤ 13 := by exact_mod_cast hh
    linarith
  · have : (s : ℚ) < 12 := by linarith
    have : s < 12 := by exact_mod_cast this
    omega
  · have : (s : ℚ) ≤ 11 := by exact_mod_cast hh
    linarith
  · have : (s : ℚ) < 11 := by linarith
    have : s < 11 := by exact_mod_cast this
    omega
  · have : (s : ℚ) ≤ 10 := by exact_mod_cast hh
    linarith
  · have : (s : ℚ) < 10 := by linarith
    have : s < 10 := by exact_mod_cast this
    omega
  · have : (s : ℚ) ≤ 9 := by exact_mod_cast hh
    linarith

private def biasInt64 : ℤ := 1000000000000000

private theorem entryIJ64_spec (w : Slot → ℕ) (i j : Slot) :
    let adj32 := DiskCovering.N29.Lower.NativeKernel.EarExt.buildAdj32 (Array.ofFn fun s : Slot => w s)
    let m0 : UInt32 := ((1 : UInt32) <<< i.val.toUInt32) ||| ((1 : UInt32) <<< ((i.val + 1) % 17).toUInt32)
    let m1 := DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32 adj32 m0
    let m2 := DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32 adj32 m1
    let m3 := DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32 adj32 m2
    let v := matrixGet (2 * den) (matrix w) i j;
    -den ≤ v ∧ v ≤ 2 * den ∧
    (DiskCovering.N29.Lower.NativeKernel.EarExt.entryIJ64 i.val j.val m0 m1 m2 m3).toNat =
      (v + biasInt64).toNat := by
  set adj32 := DiskCovering.N29.Lower.NativeKernel.EarExt.buildAdj32 (Array.ofFn fun s : Slot => w s)
  set m0 : UInt32 := ((1 : UInt32) <<< i.val.toUInt32) ||| ((1 : UInt32) <<< ((i.val + 1) % 17).toUInt32)
  set m1 := DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32 adj32 m0
  set m2 := DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32 adj32 m1
  set m3 := DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32 adj32 m2
  set p0 := seed i
  set p1 := extend (neighbors w) 0 p0
  set p2 := extend (neighbors w) 1 p1
  set p3 := extend (neighbors w) 2 p2
  have hp0_is : ∀ x : Site, (p0.get x).isSome = true ↔ bitSet32 m0 x := by
    intro x
    have ho0 : (O i).val = i.val := rfl
    have ho1 : (O (i + 1)).val = (i.val + 1) % 17 := by simp [O, slot_succ_val]
    have hm0 : m0 = ((1 : UInt32) <<< (O i).val.toUInt32) ||| ((1 : UInt32) <<< (O (i + 1)).val.toUInt32) := by
      simp only [m0, ho0, ho1]
    simp only [p0, seed, vector_get_ofFn, hm0, bitSet32_or, bitSet32_unit]
    have htouch : touches i x ↔ x = O i ∨ x = O (i + 1) := by simp [touches]
    by_cases ht : touches i x
    · simp only [ht, ite_true, Option.isSome_some, true_iff]
      exact htouch.mp ht
    · simp only [ht, ite_false, Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun h => ht (htouch.mpr h)
  have hp0_path : ∀ x : Site, ∀ raw, p0.get x = some raw →
      raw < 26 ^ 1 ∧ touches i (point raw 0) ∧ point raw 0 = x ∧
      ∀ t : Fin 0, links w (point raw t.val) (point raw (t.val + 1)) := by
    intro x raw hsome
    simp only [p0, seed, vector_get_ofFn] at hsome
    split_ifs at hsome with ht
    · injection hsome with hr; subst hr
      have hpt : point x.val 0 = x := Fin.ext (by simp [point])
      exact ⟨by omega, by rwa [hpt], hpt, fun t => Fin.elim0 t⟩
  have h1 := layer_extend_spec w i 0 p0 m0 hp0_is hp0_path
  have h2 := layer_extend_spec w i 1 p1 m1 h1.1 h1.2
  have h3 := layer_extend_spec w i 2 p2 m2 h2.1 h2.2
  have hcode (h : Fin 4) (pL : Layer) (mL : UInt32)
      (hpL : (layers (neighbors w) i).get h = pL)
      (his : ∀ x : Site, (pL.get x).isSome = true ↔ bitSet32 mL x)
      (hpath : ∀ x : Site, ∀ raw, pL.get x = some raw →
        raw < 26 ^ (h.val + 1) ∧ touches i (point raw 0) ∧ point raw h.val = x ∧
        ∀ t : Fin h.val, links w (point raw t.val) (point raw (t.val + 1)))
      (as : List (Fin 4)) (best : ℤ) :
      (( (h :: as).filterMap (fun k => pathCode ((layers (neighbors w) i).get k) j k) ).foldl
        (fun b c => if lawful w i j c then min b (costInt i j c) else b) best) =
      (( as.filterMap (fun k => pathCode ((layers (neighbors w) i).get k) j k) ).foldl
        (fun b c => if lawful w i j c then min b (costInt i j c) else b)
        (if (j.val + 17 - i.val) % 17 ≤ ![13, 11, 10, 9] h ∧
            ((mL &&& (((1 : UInt32) <<< j.val.toUInt32) ||| ((1 : UInt32) <<< ((j.val + 1) % 17).toUInt32))) != 0) = true
         then min best (boundInt h - wall i j) else best)) := by
    simp only [mask_inter_jMask_iff mL j, List.filterMap_cons, hpL]
    have hor : ((pL.get (O j)).or (pL.get (O (j + 1)))).isSome = true ↔
        bitSet32 mL (O j) ∨ bitSet32 mL (O (j + 1)) := by
      rw [← his (O j), ← his (O (j + 1))]
      cases pL.get (O j) <;> cases pL.get (O (j + 1)) <;> simp
    cases hopt : (pL.get (O j)).or (pL.get (O (j + 1))) with
    | none =>
      have hnot : ¬ (bitSet32 mL (O j) ∨ bitSet32 mL (O (j + 1))) := by
        rw [← hor, hopt]; simp
      have hpc : pathCode pL j h = none := by unfold pathCode; rw [hopt]; rfl
      rw [hpc, ite_eq_right (fun hc => hnot hc.2)]
    | some raw =>
      have hyes : bitSet32 mL (O j) ∨ bitSet32 mL (O (j + 1)) := hor.mp (by rw [hopt]; rfl)
      have hpc : pathCode pL j h = some (2 + h.val * 26 ^ 4 + raw) := by
        unfold pathCode; rw [hopt]; rfl
      rw [hpc]
      have hraw_info : raw < 26 ^ (h.val + 1) ∧ touches i (point raw 0) ∧ touches j (point raw h.val) ∧
          ∀ t : Fin h.val, links w (point raw t.val) (point raw (t.val + 1)) := by
        cases ho0 : pL.get (O j) with
        | some r0 =>
          rw [ho0] at hopt; injection hopt with hr; subst hr
          obtain ⟨a, b, c, d⟩ := hpath (O j) r0 ho0
          exact ⟨a, b, by rw [c]; simp [touches], d⟩
        | none =>
          rw [ho0, Option.none_or] at hopt
          obtain ⟨a, b, c, d⟩ := hpath (O (j + 1)) raw hopt
          exact ⟨a, b, by rw [c]; simp [touches], d⟩
      obtain ⟨hraw_lt, ht_i, ht_j, hlinks⟩ := hraw_info
      have hraw_lt4 : raw < 26 ^ 4 :=
        lt_of_lt_of_le hraw_lt (Nat.pow_le_pow_right (by decide) (by omega))
      set g := h.val * 26 ^ 4 + raw
      have hc_sub : 2 + h.val * 26 ^ 4 + raw - 2 = g := by omega
      have hdep : depth g = h := by
        apply Fin.ext
        simp only [depth, Fin.val_natCast, g]
        rw [Nat.mul_comm h.val, Nat.mul_add_div (by decide : 0 < 26 ^ 4), Nat.div_eq_of_lt hraw_lt4,
          add_zero, Nat.mod_eq_of_lt h.isLt]
      have hpt_eq : ∀ t ≤ 3, point g t = point raw t := by
        intro t ht
        apply Fin.ext; simp only [point, Fin.val_natCast, g]
        have hpow : 26 ^ 4 = 26 ^ t * 26 ^ (4 - t) := by rw [← pow_add]; congr 1; omega
        have hmul : 26 ^ (4 - t) = 26 * 26 ^ (3 - t) := by rw [← pow_succ']; congr 1; omega
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm h.val, Nat.mul_assoc, Nat.mul_add_div (by positivity)]
        rw [hmul, show h.val * (26 * 26 ^ (3 - t)) = (h.val * 26 ^ (3 - t)) * 26 by ring, Nat.mul_add_mod_self_right]
      have hdep_val : (depth g).val = h.val := congrArg Fin.val hdep
      have hlinks_g : ∀ t : Fin (depth g).val, links w (point g t.val) (point g (t.val + 1)) := by
        intro t
        have ht : t.val < h.val := by have := t.isLt; omega
        rw [hpt_eq t.val (by omega), hpt_eq (t.val + 1) (by omega)]
        exact hlinks ⟨t.val, ht⟩
      have hlaw : lawful w i j (2 + h.val * 26 ^ 4 + raw) ↔ (j.val + 17 - i.val) % 17 ≤ ![13, 11, 10, 9] h := by
        unfold lawful
        have hne0 : 2 + h.val * 26 ^ 4 + raw ≠ 0 := by omega
        have hne1 : 2 + h.val * 26 ^ 4 + raw ≠ 1 := by omega
        simp only [hne0, hne1, ite_false]
        rw [hc_sub]
        unfold path
        have hti : touches i (point g 0) := by rwa [hpt_eq 0 (by omega)]
        have htj : touches j (point g (depth g).val) := by rw [hdep_val, hpt_eq h.val (by omega)]; exact ht_j
        rw [show (touches i (point g 0) ∧ touches j (point g (depth g).val) ∧
              (∀ k : Fin (depth g).val, links w (point g k.val) (point g (k.val + 1))) ∧
              (steps i j : ℚ) * arcTurnCap < 1 - bound (depth g)) ↔
              (steps i j : ℚ) * arcTurnCap < 1 - bound (depth g) from
            ⟨fun x => x.2.2.2, fun x => ⟨hti, htj, hlinks_g, x⟩⟩, hdep]
        exact step_threshold_iff i j h
      have hcost : costInt i j (2 + h.val * 26 ^ 4 + raw) = boundInt h - wall i j := by
        unfold costInt
        have hne0 : 2 + h.val * 26 ^ 4 + raw ≠ 0 := by omega
        have hne1 : 2 + h.val * 26 ^ 4 + raw ≠ 1 := by omega
        simp only [hne0, hne1, ite_false, hc_sub, hdep]
      simp only [List.foldl_cons, hcost]
      by_cases hst : (j.val + 17 - i.val) % 17 ≤ ![13, 11, 10, 9] h
      · rw [ite_eq_left (hlaw.mpr hst), ite_eq_left ⟨hst, hyes⟩]
      · rw [ite_eq_right (fun hl => hst (hlaw.mp hl)), ite_eq_right (fun hc => hst hc.1)]
  have hmat : matrixGet (2 * den) (matrix w) i j =
      cheapest w i j (0 :: 1 :: (List.finRange 4).filterMap (fun h => pathCode ((layers (neighbors w) i).get h) j h)) := by
    simp [matrix, matrixGet, i.isLt, j.isLt]
  rw [hmat]
  unfold cheapest
  rw [List.foldl_cons, List.foldl_cons]
  have hfr4 : List.finRange 4 = [0, 1, 2, 3] := by decide
  rw [hfr4]
  have hl0 : (layers (neighbors w) i).get 0 = p0 := rfl
  have hl1 : (layers (neighbors w) i).get 1 = p1 := rfl
  have hl2 : (layers (neighbors w) i).get 2 = p2 := rfl
  have hl3 : (layers (neighbors w) i).get 3 = p3 := rfl
  rw [hcode 0 p0 m0 hl0 hp0_is hp0_path [1, 2, 3],
      hcode 1 p1 m1 hl1 h1.1 h1.2 [2, 3],
      hcode 2 p2 m2 hl2 h2.1 h2.2 [3],
      hcode 3 p3 m3 hl3 h3.1 h3.2 []]
  simp only [List.filterMap_nil, List.foldl_nil]
  have hlaw0 : lawful w i j 0 ↔ j.val = (i.val + 1) % 17 := by
    simp [lawful, Fin.ext_iff, slot_succ_val]
  have hlaw1 : lawful w i j 1 ↔ i.val = (j.val + 1) % 17 := by
    simp [lawful, Fin.ext_iff, slot_succ_val]
  have hcost0 : costInt i j 0 = 71150021 - wall i j := rfl
  have hcost1 : costInt i j 1 = wall j i := rfl
  rw [hcost0, hcost1]
  have hbd0 : boundInt 0 = 71150021 := rfl
  have hbd1 : boundInt 1 = 146300000 := rfl
  have hbd2 : boundInt 2 = 231569790 := rfl
  have hbd3 : boundInt 3 = 346987971 := rfl
  rw [hbd0, hbd1, hbd2, hbd3]
  have hstep_min : ∀ (b : UInt64) (v : ℤ) (c : ℤ) (cond : Bool) (P : Prop) [Decidable P],
      (-den ≤ v ∧ v ≤ 2 * den ∧ b.toNat = (v + biasInt64).toNat) →
      (-den ≤ c ∧ c ≤ 2 * den) →
      (cond = true ↔ P) →
      ∀ (u : UInt64), u.toNat = (c + biasInt64).toNat →
      let v' := if P then min v c else v
      let b' := if cond then min b u else b;
      -den ≤ v' ∧ v' ≤ 2 * den ∧ b'.toNat = (v' + biasInt64).toNat := by
    intro b v c cond P _ ⟨hv1, hv2, hbv⟩ ⟨hc1, hc2⟩ hcp u hu
    dsimp only
    by_cases hP : P
    · rw [ite_eq_left hP, ite_eq_left (hcp.mpr hP)]
      refine ⟨le_min hv1 hc1, le_trans (min_le_left _ _) hv2, ?_⟩
      change (if b ≤ u then b else u).toNat = (min v c + biasInt64).toNat
      have hle : b ≤ u ↔ v ≤ c := by
        rw [UInt64.le_iff_toNat_le, hbv, hu]
        unfold den biasInt64 at *; omega
      by_cases hvc : v ≤ c
      · rw [ite_eq_left (hle.mpr hvc), min_eq_left hvc, hbv]
      · rw [ite_eq_right (fun h => hvc (hle.mp h)), min_eq_right (le_of_not_ge hvc), hu]
    · have hcf : cond = false := Bool.eq_false_iff.mpr (fun hc => hP (hcp.mp hc))
      rw [ite_eq_right hP, hcf]; simp only [Bool.false_eq_true, ite_false]
      exact ⟨hv1, hv2, hbv⟩
  unfold DiskCovering.N29.Lower.NativeKernel.EarExt.entryIJ64
  dsimp only
  set wIJ : UInt64 := if j.val < i.val then 1000000000 else 0
  set wJI : UInt64 := if i.val < j.val then 1000000000 else 0
  have hwIJ : (wall i j = if j.val < i.val then 1000000000 else 0) := rfl
  have hwJI : (wall j i = if i.val < j.val then 1000000000 else 0) := rfl
  have hU_sub (a : UInt64) (aZ : ℤ) (ha : a.toNat = aZ.toNat) (haB : 0 ≤ aZ ∧ aZ ≤ 1000000000) :
      (DiskCovering.N29.Lower.NativeKernel.EarExt.bias64 + a - wIJ).toNat = (aZ - wall i j + biasInt64).toNat := by
    rw [hwIJ]; dsimp only [wIJ, DiskCovering.N29.Lower.NativeKernel.EarExt.bias64, biasInt64]
    split_ifs <;> simp [UInt64.toNat_sub, UInt64.toNat_add, ha] <;> omega
  have hU_add :
      (DiskCovering.N29.Lower.NativeKernel.EarExt.bias64 + wJI).toNat = (wall j i + biasInt64).toNat := by
    rw [hwJI]; dsimp only [wJI, DiskCovering.N29.Lower.NativeKernel.EarExt.bias64, biasInt64]
    split_ifs <;> simp
  have hinit :
      let v0 : ℤ := if i = j then 0 else 2 * den
      let b0 : UInt64 := if (i.val == j.val) = true then DiskCovering.N29.Lower.NativeKernel.EarExt.bias64
        else DiskCovering.N29.Lower.NativeKernel.EarExt.top64;
      -den ≤ v0 ∧ v0 ≤ 2 * den ∧ b0.toNat = (v0 + biasInt64).toNat := by
    by_cases hij : i = j
    · subst hij
      simp [den, biasInt64, DiskCovering.N29.Lower.NativeKernel.EarExt.bias64]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hbf : (i.val == j.val) = false := beq_false_of_ne hne
      simp [hij, hbf, den, biasInt64, DiskCovering.N29.Lower.NativeKernel.EarExt.top64]
  have hwall_bd : ∀ a b : Slot, 0 ≤ wall a b ∧ wall a b ≤ den := by
    intro a b; unfold wall den; split_ifs <;> omega
  have hs0 := hstep_min _ _ (71150021 - wall i j) (j.val == (i.val + 1) % 17) (lawful w i j 0)
    hinit ⟨by have := hwall_bd i j; unfold den at *; omega, by have := hwall_bd i j; unfold den at *; omega⟩
    (by simp [hlaw0]) _ (hU_sub 71150021 71150021 rfl (by omega))
  have hs1 := hstep_min _ _ (wall j i) (i.val == (j.val + 1) % 17) (lawful w i j 1)
    hs0 ⟨by have := hwall_bd j i; unfold den at *; omega, by have := hwall_bd j i; unfold den at *; omega⟩
    (by simp [hlaw1]) _ hU_add
  set jMask : UInt32 := ((1 : UInt32) <<< j.val.toUInt32) ||| ((1 : UInt32) <<< ((j.val + 1) % 17).toUInt32)
  set st : ℕ := (j.val + 17 - i.val) % 17
  have hs2 := hstep_min _ _ (71150021 - wall i j) (decide (st ≤ 13) && ((m0 &&& jMask) != 0))
    (st ≤ ![13, 11, 10, 9] 0 ∧ ((m0 &&& jMask) != 0) = true)
    hs1 ⟨by have := hwall_bd i j; unfold den at *; omega, by have := hwall_bd i j; unfold den at *; omega⟩
    (by simp [show ![13, 11, 10, 9] 0 = 13 from rfl, Bool.and_eq_true, decide_eq_true_eq])
    _ (hU_sub 71150021 71150021 rfl (by omega))
  have hs3 := hstep_min _ _ (146300000 - wall i j) (decide (st ≤ 11) && ((m1 &&& jMask) != 0))
    (st ≤ ![13, 11, 10, 9] 1 ∧ ((m1 &&& jMask) != 0) = true)
    hs2 ⟨by have := hwall_bd i j; unfold den at *; omega, by have := hwall_bd i j; unfold den at *; omega⟩
    (by simp [show ![13, 11, 10, 9] 1 = 11 from rfl, Bool.and_eq_true, decide_eq_true_eq])
    _ (hU_sub 146300000 146300000 rfl (by omega))
  have hs4 := hstep_min _ _ (231569790 - wall i j) (decide (st ≤ 10) && ((m2 &&& jMask) != 0))
    (st ≤ ![13, 11, 10, 9] 2 ∧ ((m2 &&& jMask) != 0) = true)
    hs3 ⟨by have := hwall_bd i j; unfold den at *; omega, by have := hwall_bd i j; unfold den at *; omega⟩
    (by simp [show ![13, 11, 10, 9] 2 = 10 from rfl, Bool.and_eq_true, decide_eq_true_eq])
    _ (hU_sub 231569790 231569790 rfl (by omega))
  have hs5 := hstep_min _ _ (346987971 - wall i j) (decide (st ≤ 9) && ((m3 &&& jMask) != 0))
    (st ≤ ![13, 11, 10, 9] 3 ∧ ((m3 &&& jMask) != 0) = true)
    hs4 ⟨by have := hwall_bd i j; unfold den at *; omega, by have := hwall_bd i j; unfold den at *; omega⟩
    (by simp [show ![13, 11, 10, 9] 3 = 9 from rfl, Bool.and_eq_true, decide_eq_true_eq])
    _ (hU_sub 346987971 346987971 rfl (by omega))
  exact hs5

private def FlatRel (k : ℕ) (M64 : Array UInt64) (M : Array (Array ℤ)) : Prop :=
  M64.size = 289 ∧ ∀ i j : Slot,
    let v := matrixGet (2 * den) M i j;
    -(2 ^ k : ℤ) * den ≤ v ∧ v ≤ 2 * den ∧
    (M64.getD (i.val * 17 + j.val) DiskCovering.N29.Lower.NativeKernel.EarExt.top64).toNat =
      (v + biasInt64).toNat

private theorem set_getD_289 (M : Array UInt64) (hsz : M.size = 289) (idx : ℕ) (hidx : idx < 289)
    (val : UInt64) (y : ℕ) :
    (M.set! idx val).size = 289 ∧
      (M.set! idx val).getD y DiskCovering.N29.Lower.NativeKernel.EarExt.top64 =
        if y = idx then val else M.getD y DiskCovering.N29.Lower.NativeKernel.EarExt.top64 := by
  constructor
  · simp [Array.set!, hsz]
  · rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds]
    by_cases hy : y = idx
    · subst hy
      rw [ite_eq_left rfl, ite_eq_left (by omega), Option.getD_some, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm hy), ite_eq_right hy]

private theorem buildFlatRow64_spec (i : Slot) (m0 m1 m2 m3 : UInt32) :
    ∀ (n j : ℕ), j ≤ 17 → 17 - j = n → ∀ (M : Array UInt64), M.size = 289 →
      let res := DiskCovering.N29.Lower.NativeKernel.EarExt.buildFlatRow64 i.val m0 m1 m2 m3 j M
      res.size = 289 ∧ ∀ p q : Slot,
        res.getD (p.val * 17 + q.val) DiskCovering.N29.Lower.NativeKernel.EarExt.top64 =
          if p = i ∧ j ≤ q.val then DiskCovering.N29.Lower.NativeKernel.EarExt.entryIJ64 i.val q.val m0 m1 m2 m3
          else M.getD (p.val * 17 + q.val) DiskCovering.N29.Lower.NativeKernel.EarExt.top64
  | 0, j, hj, _, M, hsz => by
    have hj17 : j = 17 := by omega
    subst hj17
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.buildFlatRow64
    simp only [lt_self_iff_false, ite_false]
    refine ⟨hsz, fun p q => ?_⟩
    rw [ite_eq_right (fun h => by omega)]
  | n + 1, j, hj, hn, M, hsz => by
    have hlt : j < 17 := by omega
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.buildFlatRow64
    rw [ite_eq_left hlt]
    have hset := set_getD_289 M hsz (i.val * 17 + j) (by omega)
      (DiskCovering.N29.Lower.NativeKernel.EarExt.entryIJ64 i.val j m0 m1 m2 m3)
    have ih := buildFlatRow64_spec i m0 m1 m2 m3 n (j + 1) (by omega) (by omega) _ (hset 0).1
    refine ⟨ih.1, fun p q => ?_⟩
    rw [ih.2 p q, (hset (p.val * 17 + q.val)).2]
    by_cases hp : p = i
    · subst hp
      by_cases hq : j + 1 ≤ q.val
      · rw [ite_eq_left ⟨rfl, hq⟩, ite_eq_left ⟨rfl, by omega⟩]
      · rw [ite_eq_right (fun h => hq h.2)]
        by_cases hqj : q.val = j
        · rw [hqj, ite_eq_left rfl, ite_eq_left ⟨rfl, le_rfl⟩]
        · have hne : p.val * 17 + q.val ≠ p.val * 17 + j := by omega
          rw [ite_eq_right hne, ite_eq_right (fun h => by omega)]
    · have hne : p.val * 17 + q.val ≠ i.val * 17 + j := by
        intro heq
        have : p.val = i.val := by omega
        exact hp (Fin.ext this)
      rw [ite_eq_right (fun h => hp h.1), ite_eq_right hne, ite_eq_right (fun h => hp h.1)]

private theorem buildFlatMatrix64_spec (w : Slot → ℕ) :
    FlatRel 0 (DiskCovering.N29.Lower.NativeKernel.EarExt.buildFlatMatrix64
      (DiskCovering.N29.Lower.NativeKernel.EarExt.buildAdj32 (Array.ofFn fun i : Slot => w i)))
      (matrix w) := by
  set adj32 := DiskCovering.N29.Lower.NativeKernel.EarExt.buildAdj32 (Array.ofFn fun i : Slot => w i)
  suffices h : ∀ (n i : ℕ), i ≤ 17 → 17 - i = n → ∀ (M : Array UInt64), M.size = 289 →
      (∀ p q : Slot, p.val < i →
        let v := matrixGet (2 * den) (matrix w) p q;
        -den ≤ v ∧ v ≤ 2 * den ∧
        (M.getD (p.val * 17 + q.val) DiskCovering.N29.Lower.NativeKernel.EarExt.top64).toNat =
          (v + biasInt64).toNat) →
      FlatRel 0 (DiskCovering.N29.Lower.NativeKernel.EarExt.buildFlatMatrix64Aux adj32 i M) (matrix w) by
    exact h 17 0 (Nat.zero_le _) rfl _ (by simp) (fun p _ hp => by omega)
  intro n
  induction n with
  | zero =>
    intro i hi _ M hsz hprev
    have hi17 : i = 17 := by omega
    subst hi17
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.buildFlatMatrix64Aux
    simp only [lt_self_iff_false, ite_false]
    exact ⟨hsz, fun p q => by simpa using hprev p q p.isLt⟩
  | succ n ih =>
    intro i hi hn M hsz hprev
    have hlt : i < 17 := by omega
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.buildFlatMatrix64Aux
    rw [ite_eq_left hlt]
    set islot : Slot := ⟨i, hlt⟩
    set m0 : UInt32 := ((1 : UInt32) <<< i.toUInt32) ||| ((1 : UInt32) <<< ((i + 1) % 17).toUInt32)
    set m1 := DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32 adj32 m0
    set m2 := DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32 adj32 m1
    set m3 := DiskCovering.N29.Lower.NativeKernel.EarExt.expandMask32 adj32 m2
    have hrow := buildFlatRow64_spec islot m0 m1 m2 m3 17 0 (Nat.zero_le _) rfl M hsz
    apply ih (i + 1) (by omega) (by omega) _ hrow.1
    intro p q hp
    rw [hrow.2 p q]
    by_cases hpi : p = islot
    · subst hpi
      rw [ite_eq_left ⟨rfl, Nat.zero_le _⟩]
      exact entryIJ64_spec w islot q
    · rw [ite_eq_right (fun hc => hpi hc.1)]
      have hlt' : p.val < i := by
        have hne : p.val ≠ i := fun h => hpi (Fin.ext h)
        omega
      exact hprev p q hlt'

private theorem relax_mem_le (top : ℤ) (ks : List Slot) (k : Slot) (hk : k ∈ ks)
    (M : Array (Array ℤ)) (i j : Slot) :
    matrixGet top (ks.foldl (relax top) M) i j ≤ matrixGet top M i k + matrixGet top M k j := by
  induction ks generalizing M with
  | nil => cases hk
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hk with rfl | hmem
    · have h1 := foldl_relax_mono top as (relax top M k) i j
      have h2 : matrixGet top (relax top M k) i j ≤ matrixGet top M i k + matrixGet top M k j := by
        rw [relax, matrixOfFn_get]; exact min_le_right _ _
      exact le_trans h1 h2
    · exact le_trans (ih hmem (relax top M a))
        (add_le_add (relax_mono top M a i k) (relax_mono top M a k j))

private theorem relaxFlatOuter64_spec (k : ℕ) (hk17 : k < 17) (M : Array (Array ℤ))
    (hkk : 0 ≤ matrixGet (2 * den) M ⟨k, hk17⟩ ⟨k, hk17⟩) :
    ∀ (n i : ℕ), i ≤ 17 → 17 - i = n → ∀ (M64 : Array UInt64),
      M64.size = 289 →
      (∀ p q : Slot,
        let v := if p.val < i then matrixGet (2 * den) (relax (2 * den) M ⟨k, hk17⟩) p q
                 else matrixGet (2 * den) M p q;
        -(2 ^ (k + 1) : ℤ) * den ≤ v ∧ v ≤ 2 * den ∧
        (M64.getD (p.val * 17 + q.val) DiskCovering.N29.Lower.NativeKernel.EarExt.top64).toNat =
          (v + biasInt64).toNat) →
      (∀ p q : Slot,
        let v := matrixGet (2 * den) M p q;
        -(2 ^ k : ℤ) * den ≤ v ∧ v ≤ 2 * den) →
      match DiskCovering.N29.Lower.NativeKernel.EarExt.relaxFlatOuter64 M64 k (k * 17) i (i * 17) with
      | none => ∃ p : Slot, matrixGet (2 * den) (relax (2 * den) M ⟨k, hk17⟩) p p < 0
      | some M64' => FlatRel (k + 1) M64' (relax (2 * den) M ⟨k, hk17⟩)
  | 0, i, hi, _, M64, hsz, hinv, _ => by
    have hi17 : i = 17 := by omega
    subst hi17
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.relaxFlatOuter64
    simp only [lt_self_iff_false, ite_false]
    exact ⟨hsz, fun p q => by simpa [p.isLt] using hinv p q⟩
  | n + 1, i, hi, hn, M64, hsz, hinv, hbdM => by
    have hlt : i < 17 := by omega
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.relaxFlatOuter64
    rw [ite_eq_left hlt]
    set kslot : Slot := ⟨k, hk17⟩
    set islot : Slot := ⟨i, hlt⟩
    have hrow_k : ∀ q : Slot, matrixGet (2 * den) (relax (2 * den) M kslot) kslot q = matrixGet (2 * den) M kslot q := by
      intro q; rw [relax, matrixOfFn_get]; exact min_eq_left (by omega)
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left (by simp)]
      have hinv' : ∀ p q : Slot,
          let v := if p.val < i + 1 then matrixGet (2 * den) (relax (2 * den) M kslot) p q
                   else matrixGet (2 * den) M p q;
          -(2 ^ (i + 1) : ℤ) * den ≤ v ∧ v ≤ 2 * den ∧
          (M64.getD (p.val * 17 + q.val) DiskCovering.N29.Lower.NativeKernel.EarExt.top64).toNat =
            (v + biasInt64).toNat := by
        intro p q
        by_cases hpi : p.val = i
        · have hp_eq : p = kslot := Fin.ext hpi
          subst hp_eq
          have := hinv kslot q
          have hki_not : ¬ kslot.val < i := by show ¬ i < i; omega
          rw [ite_eq_right hki_not] at this
          simpa [hrow_k q] using this
        · have hlt_iff : p.val < i + 1 ↔ p.val < i := by omega
          simpa [hlt_iff] using hinv p q
      simpa only [show i * 17 + 17 = (i + 1) * 17 by omega] using
        relaxFlatOuter64_spec i hk17 M hkk n (i + 1) (by omega) (by omega) M64 hsz hinv' hbdM
    · have hne : (i == k) = false := beq_false_of_ne hik
      rw [ite_eq_right (by rw [hne]; decide)]
      set mik := M64.getD (i * 17 + k) DiskCovering.N29.Lower.NativeKernel.EarExt.top64
      set mki := M64.getD (k * 17 + i) DiskCovering.N29.Lower.NativeKernel.EarExt.top64
      have hmik_inv := hinv islot kslot
      have hi_not : ¬ islot.val < i := by show ¬ i < i; omega
      rw [ite_eq_right hi_not] at hmik_inv
      have hmik_nat : mik.toNat = (matrixGet (2 * den) M islot kslot + biasInt64).toNat := hmik_inv.2.2
      have hmki_inv := hinv kslot islot
      have hmki_nat : mki.toNat = (matrixGet (2 * den) M kslot islot + biasInt64).toNat := by
        by_cases hki : k < i
        · have hki' : kslot.val < i := hki
          rw [ite_eq_left hki', hrow_k islot] at hmki_inv
          exact hmki_inv.2.2
        · have hki' : ¬ kslot.val < i := hki
          rw [ite_eq_right hki'] at hmki_inv
          exact hmki_inv.2.2
      have h2k : (2 ^ k : ℤ) * den ≤ 131072000000000 := by
        have : (2 ^ k : ℤ) ≤ 2 ^ 17 := pow_le_pow_right₀ (by decide) (by omega)
        unfold den; nlinarith
      have hbd_ik := hbdM islot kslot
      have hbd_ki := hbdM kslot islot
      have h2cyc : mik + mki < DiskCovering.N29.Lower.NativeKernel.EarExt.twoBias64 ↔
          matrixGet (2 * den) M islot kslot + matrixGet (2 * den) M kslot islot < 0 := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, hmik_nat, hmki_nat]
        dsimp only [DiskCovering.N29.Lower.NativeKernel.EarExt.twoBias64, biasInt64, den] at *
        simp only [UInt64.toNat_ofNat]
        have hpow2 : (2 ^ 64 : ℕ) = 18446744073709551616 := by decide
        rw [hpow2]; omega
      by_cases hneg : mik + mki < DiskCovering.N29.Lower.NativeKernel.EarExt.twoBias64
      · rw [ite_eq_left hneg]
        refine ⟨islot, ?_⟩
        rw [relax, matrixOfFn_get]
        exact lt_of_le_of_lt (min_le_right _ _) (h2cyc.mp hneg)
      · rw [ite_eq_right hneg]
        have hinner :
            let res := DiskCovering.N29.Lower.NativeKernel.EarExt.relaxFlatInner64 M64 (k * 17) (i * 17) mik 0
            res.size = 289 ∧ ∀ p q : Slot,
              let v := if p.val < i + 1 then matrixGet (2 * den) (relax (2 * den) M kslot) p q
                       else matrixGet (2 * den) M p q;
              -(2 ^ (k + 1) : ℤ) * den ≤ v ∧ v ≤ 2 * den ∧
              (res.getD (p.val * 17 + q.val) DiskCovering.N29.Lower.NativeKernel.EarExt.top64).toNat =
                (v + biasInt64).toNat := by
          suffices hloop : ∀ (m j : ℕ), j ≤ 17 → 17 - j = m → ∀ (A : Array UInt64),
              A.size = 289 →
              (∀ p q : Slot,
                let v := if p.val < i ∨ (p = islot ∧ q.val < j)
                         then matrixGet (2 * den) (relax (2 * den) M kslot) p q
                         else matrixGet (2 * den) M p q;
                -(2 ^ (k + 1) : ℤ) * den ≤ v ∧ v ≤ 2 * den ∧
                (A.getD (p.val * 17 + q.val) DiskCovering.N29.Lower.NativeKernel.EarExt.top64).toNat =
                  (v + biasInt64).toNat) →
              let res := DiskCovering.N29.Lower.NativeKernel.EarExt.relaxFlatInner64 A (k * 17) (i * 17) mik j
              res.size = 289 ∧ ∀ p q : Slot,
                let v := if p.val < i + 1 then matrixGet (2 * den) (relax (2 * den) M kslot) p q
                         else matrixGet (2 * den) M p q;
                -(2 ^ (k + 1) : ℤ) * den ≤ v ∧ v ≤ 2 * den ∧
                (res.getD (p.val * 17 + q.val) DiskCovering.N29.Lower.NativeKernel.EarExt.top64).toNat =
                  (v + biasInt64).toNat by
            exact hloop 17 0 (Nat.zero_le _) rfl M64 hsz (fun p q => by simpa using hinv p q)
          intro m
          induction m with
          | zero =>
            intro j hj _ A hAsz hAinv
            have hj17 : j = 17 := by omega
            subst hj17
            unfold DiskCovering.N29.Lower.NativeKernel.EarExt.relaxFlatInner64
            simp only [lt_self_iff_false, ite_false]
            refine ⟨hAsz, fun p q => ?_⟩
            have hcond : (p.val < i ∨ (p = islot ∧ q.val < 17)) ↔ p.val < i + 1 := by
              simp only [q.isLt, and_true, Fin.ext_iff, islot]; omega
            simpa only [hcond] using hAinv p q
          | succ m ihm =>
            intro j hj hm A hAsz hAinv
            have hjlt : j < 17 := by omega
            unfold DiskCovering.N29.Lower.NativeKernel.EarExt.relaxFlatInner64
            rw [ite_eq_left hjlt]
            set jslot : Slot := ⟨j, hjlt⟩
            have hkjA := hAinv kslot jslot
            have hkj_nat : (A.getD (k * 17 + j) DiskCovering.N29.Lower.NativeKernel.EarExt.top64).toNat =
                (matrixGet (2 * den) M kslot jslot + biasInt64).toNat := by
              by_cases hc : kslot.val < i ∨ (kslot = islot ∧ jslot.val < j)
              · rw [ite_eq_left hc, hrow_k jslot] at hkjA
                exact hkjA.2.2
              · rw [ite_eq_right hc] at hkjA
                exact hkjA.2.2
            have hijA := hAinv islot jslot
            have hij_not : ¬ (islot.val < i ∨ (islot = islot ∧ jslot.val < j)) := by
              show ¬ (i < i ∨ (islot = islot ∧ j < j)); omega
            rw [ite_eq_right hij_not] at hijA
            have hij_nat : (A.getD (i * 17 + j) DiskCovering.N29.Lower.NativeKernel.EarExt.top64).toNat =
                (matrixGet (2 * den) M islot jslot + biasInt64).toNat := hijA.2.2
            have hbd_kj := hbdM kslot jslot
            have hbd_ij := hbdM islot jslot
            set sum64 := mik + A.getD (k * 17 + j) DiskCovering.N29.Lower.NativeKernel.EarExt.top64 -
              DiskCovering.N29.Lower.NativeKernel.EarExt.bias64
            set cur64 := A.getD (i * 17 + j) DiskCovering.N29.Lower.NativeKernel.EarExt.top64
            have hsum_nat : sum64.toNat =
                (matrixGet (2 * den) M islot kslot + matrixGet (2 * den) M kslot jslot + biasInt64).toNat := by
              dsimp only [sum64, DiskCovering.N29.Lower.NativeKernel.EarExt.bias64, biasInt64, den] at *
              rw [UInt64.toNat_sub, UInt64.toNat_add, hmik_nat, hkj_nat]
              simp only [UInt64.toNat_ofNat]
              have hpow2 : (2 ^ 64 : ℕ) = 18446744073709551616 := by decide
              rw [hpow2]; omega
            have hlt_iff : sum64 < cur64 ↔
                matrixGet (2 * den) M islot kslot + matrixGet (2 * den) M kslot jslot <
                  matrixGet (2 * den) M islot jslot := by
              rw [UInt64.lt_iff_toNat_lt, hsum_nat, hij_nat]
              unfold biasInt64 den at *; omega
            set A' := if sum64 < cur64 then A.set! (i * 17 + j) sum64 else A
            have hA'sz : A'.size = 289 := by
              dsimp only [A']; split_ifs
              · exact (set_getD_289 A hAsz (i * 17 + j) (by omega) sum64 0).1
              · exact hAsz
            have hA'get : ∀ idx : ℕ, A'.getD idx DiskCovering.N29.Lower.NativeKernel.EarExt.top64 =
                if idx = i * 17 + j ∧ sum64 < cur64 then sum64
                else A.getD idx DiskCovering.N29.Lower.NativeKernel.EarExt.top64 := by
              intro idx; dsimp only [A']
              by_cases hltS : sum64 < cur64
              · rw [ite_eq_left hltS, (set_getD_289 A hAsz (i * 17 + j) (by omega) sum64 idx).2]
                by_cases hidx : idx = i * 17 + j <;> simp [hidx, hltS]
              · rw [ite_eq_right hltS, ite_eq_right (fun h => hltS h.2)]
            apply ihm (j + 1) (by omega) (by omega) A' hA'sz
            intro p q
            by_cases hpq : p = islot ∧ q = jslot
            · rcases hpq with ⟨rfl, rfl⟩
              have hcond : (islot.val < i ∨ (islot = islot ∧ jslot.val < j + 1)) := Or.inr ⟨rfl, by simp [jslot]⟩
              rw [ite_eq_left hcond, hA'get, relax, matrixOfFn_get]
              refine ⟨by have hpow2 : -(2 ^ (k + 1) : ℤ) * den = -(2 * ((2 ^ k : ℤ) * den)) := by ring
                         have hnonneg : (0 : ℤ) ≤ (2 ^ k : ℤ) * den := by unfold den; positivity
                         have := hbd_ij.1; have := hbd_ik.1; have := hbd_kj.1
                         exact le_min (by linarith) (by linarith),
                      le_trans (min_le_left _ _) hbd_ij.2, ?_⟩
              by_cases hltS : sum64 < cur64
              · rw [ite_eq_left ⟨rfl, hltS⟩, min_eq_right (le_of_lt (hlt_iff.mp hltS)), hsum_nat]
              · rw [ite_eq_right (fun h => hltS h.2), min_eq_left (Int.not_lt.mp (mt hlt_iff.mpr hltS))]
                exact hij_nat
            · have hne_idx : p.val * 17 + q.val ≠ i * 17 + j := by
                intro heq; apply hpq
                exact ⟨Fin.ext (by simp [islot]; omega), Fin.ext (by simp [jslot]; omega)⟩
              have hiff : (p.val < i ∨ (p = islot ∧ q.val < j + 1)) ↔ (p.val < i ∨ (p = islot ∧ q.val < j)) := by
                constructor
                · rintro (h1 | ⟨rfl, h2⟩)
                  · exact Or.inl h1
                  · right; refine ⟨rfl, ?_⟩
                    have : q.val ≠ j := fun heq => hpq ⟨rfl, Fin.ext heq⟩
                    omega
                · rintro (h1 | ⟨rfl, h2⟩)
                  · exact Or.inl h1
                  · exact Or.inr ⟨rfl, by omega⟩
              by_cases hc : p.val < i ∨ (p = islot ∧ q.val < j)
              · rw [ite_eq_left (hiff.mpr hc), hA'get, ite_eq_right (fun h => hne_idx h.1)]
                simpa [hc] using hAinv p q
              · rw [ite_eq_right (fun h => hc (hiff.mp h)), hA'get, ite_eq_right (fun h => hne_idx h.1)]
                simpa [hc] using hAinv p q
        simpa only [show i * 17 + 17 = (i + 1) * 17 by omega] using
          relaxFlatOuter64_spec k hk17 M hkk n (i + 1) (by omega) (by omega) _ hinner.1 hinner.2 hbdM

private theorem checkCloseFlat64_eq :
    ∀ (n k : ℕ), k ≤ 17 → 17 - k = n → ∀ (M64 : Array UInt64) (M : Array (Array ℤ)),
      FlatRel k M64 M →
      DiskCovering.N29.Lower.NativeKernel.EarExt.checkCloseFlat64 M64 k (k * 17) =
        decide (∀ i : Slot,
          0 ≤ matrixGet (2 * den) (((List.finRange 17).drop k).foldl (relax (2 * den)) M) i i)
  | 0, k, hk, _, M64, M, hrel => by
    have hk17 : k = 17 := by omega
    subst hk17
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.checkCloseFlat64
    simp only [lt_self_iff_false, ite_false]
    have hdrop : (List.finRange 17).drop 17 = [] := by decide
    rw [hdrop, List.foldl_nil]
    apply Bool.eq_iff_iff.mpr
    rw [allRangeFrom_iff, decide_eq_true_eq]
    have hle_iff (i : Slot) :
        (DiskCovering.N29.Lower.NativeKernel.EarExt.bias64 ≤
          M64.getD (i.val * 17 + i.val) DiskCovering.N29.Lower.NativeKernel.EarExt.top64) ↔
        0 ≤ matrixGet (2 * den) M i i := by
      have hi := hrel.2 i i
      rw [UInt64.le_iff_toNat_le, hi.2.2]
      dsimp only [DiskCovering.N29.Lower.NativeKernel.EarExt.bias64, biasInt64, den] at *
      simp only [UInt64.toNat_ofNat]; omega
    constructor
    · intro h i
      exact (hle_iff i).mp (of_decide_eq_true (h i.val (Nat.zero_le _) (by omega)))
    · intro h i _ hi
      exact decide_eq_true ((hle_iff ⟨i, by omega⟩).mpr (h ⟨i, by omega⟩))
  | n + 1, k, hk, hn, M64, M, hrel => by
    have hk17 : k < 17 := by omega
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.checkCloseFlat64
    rw [ite_eq_left hk17, finRange17_drop k hk17, List.foldl_cons]
    set kslot : Slot := ⟨k, hk17⟩
    have hkk_rel := hrel.2 kslot kslot
    have h2k : (2 ^ k : ℤ) * den ≤ 131072000000000 := by
      have : (2 ^ k : ℤ) ≤ 2 ^ 17 := pow_le_pow_right₀ (by decide) (by omega)
      unfold den; nlinarith
    have hneg_iff :
        M64.getD (k * 17 + k) DiskCovering.N29.Lower.NativeKernel.EarExt.top64 <
          DiskCovering.N29.Lower.NativeKernel.EarExt.bias64 ↔
        matrixGet (2 * den) M kslot kslot < 0 := by
      rw [UInt64.lt_iff_toNat_lt, hkk_rel.2.2]
      dsimp only [DiskCovering.N29.Lower.NativeKernel.EarExt.bias64, biasInt64, den] at *
      simp only [UInt64.toNat_ofNat]; omega
    by_cases hneg : M64.getD (k * 17 + k) DiskCovering.N29.Lower.NativeKernel.EarExt.top64 <
        DiskCovering.N29.Lower.NativeKernel.EarExt.bias64
    · rw [ite_eq_left hneg]
      symm; apply decide_eq_false; intro hall
      have h1 := foldl_relax_mono (2 * den) ((List.finRange 17).drop (k + 1)) (relax (2 * den) M kslot) kslot kslot
      have h2 := relax_mono (2 * den) M kslot kslot kslot
      have h3 := hall kslot
      have h4 := hneg_iff.mp hneg
      omega
    · rw [ite_eq_right hneg]
      have hkk : 0 ≤ matrixGet (2 * den) M kslot kslot := Int.not_lt.mp (mt hneg_iff.mpr hneg)
      have hbdM : ∀ p q : Slot, -(2 ^ k : ℤ) * den ≤ matrixGet (2 * den) M p q ∧
          matrixGet (2 * den) M p q ≤ 2 * den := fun p q => ⟨(hrel.2 p q).1, (hrel.2 p q).2.1⟩
      have hinv0 : ∀ p q : Slot,
          let v := if p.val < 0 then matrixGet (2 * den) (relax (2 * den) M kslot) p q
                   else matrixGet (2 * den) M p q;
          -(2 ^ (k + 1) : ℤ) * den ≤ v ∧ v ≤ 2 * den ∧
          (M64.getD (p.val * 17 + q.val) DiskCovering.N29.Lower.NativeKernel.EarExt.top64).toNat =
            (v + biasInt64).toNat := by
        intro p q
        simp only [Nat.not_lt_zero, ite_false]
        have hpq := hrel.2 p q
        have hpow2 : -(2 ^ (k + 1) : ℤ) * den = -(2 * ((2 ^ k : ℤ) * den)) := by ring
        have hnonneg : (0 : ℤ) ≤ (2 ^ k : ℤ) * den := by unfold den; positivity
        refine ⟨by have := hpq.1; linarith, hpq.2.1, hpq.2.2⟩
      have houter := relaxFlatOuter64_spec k hk17 M hkk 17 0 (Nat.zero_le _) rfl M64 hrel.1 hinv0 hbdM
      cases hres : DiskCovering.N29.Lower.NativeKernel.EarExt.relaxFlatOuter64 M64 k (k * 17) 0 0 with
      | none =>
        rw [hres] at houter
        rcases houter with ⟨p, hp⟩
        symm; apply decide_eq_false; intro hall
        have h1 := foldl_relax_mono (2 * den) ((List.finRange 17).drop (k + 1)) (relax (2 * den) M kslot) p p
        have h2 := hall p
        have hp' : matrixGet (2 * den) (relax (2 * den) M kslot) p p < 0 := hp
        omega
      | some M64' =>
        rw [hres] at houter
        simpa only [show k * 17 + 17 = (k + 1) * 17 by omega] using
          checkCloseFlat64_eq n (k + 1) (by omega) (by omega) M64' (relax (2 * den) M kslot) houter

def checkFast (w : Slot → ℕ) : Bool :=
  DiskCovering.N29.Lower.NativeKernel.EarExt.screenCheckFast
    (Array.ofFn fun i : Slot => w i)

theorem screenCheckFast_eq (w : Slot → ℕ) :
    DiskCovering.N29.Lower.NativeKernel.EarExt.screenCheckFast
      (Array.ofFn fun i : Slot => w i) = check w := by
  unfold DiskCovering.N29.Lower.NativeKernel.EarExt.screenCheckFast check closed closeFrom
  set M64 := DiskCovering.N29.Lower.NativeKernel.EarExt.buildFlatMatrix64
    (DiskCovering.N29.Lower.NativeKernel.EarExt.buildAdj32 (Array.ofFn fun i : Slot => w i))
  have hrel := buildFlatMatrix64_spec w
  by_cases h2c : DiskCovering.N29.Lower.NativeKernel.EarExt.checkTwoCycles64 M64 = true
  · simp only [h2c, Bool.not_true, Bool.false_eq_true, ite_false]
    have hclose := checkCloseFlat64_eq 17 0 (Nat.zero_le _) rfl M64 (matrix w) hrel
    simpa only [Nat.zero_mul, List.drop_zero] using hclose
  · have h2cf : DiskCovering.N29.Lower.NativeKernel.EarExt.checkTwoCycles64 M64 = false :=
      Bool.eq_false_iff.mpr h2c
    simp only [h2cf, Bool.not_false, ite_true]
    symm; apply decide_eq_false; intro hall
    apply h2c
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.checkTwoCycles64
    rw [allRangeFrom_iff]; intro i _ hi
    rw [allRangeFrom_iff]; intro j hj1 hj2
    set islot : Slot := ⟨i, by omega⟩
    set jslot : Slot := ⟨j, by omega⟩
    have hle := relax_mem_le (2 * den) (List.finRange 17) jslot (List.mem_finRange jslot) (matrix w) islot islot
    have hge := hall islot
    have hsum : 0 ≤ matrixGet (2 * den) (matrix w) islot jslot + matrixGet (2 * den) (matrix w) jslot islot := by
      omega
    have hij := hrel.2 islot jslot
    have hji := hrel.2 jslot islot
    apply decide_eq_true
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, hij.2.2, hji.2.2]
    dsimp only [DiskCovering.N29.Lower.NativeKernel.EarExt.twoBias64, biasInt64, den] at *
    simp only [UInt64.toNat_ofNat]
    have hpow2 : (2 ^ 64 : ℕ) = 18446744073709551616 := by decide
    rw [hpow2]; omega

@[csimp] theorem check_eq_fast : @check = @checkFast := by
  funext w; exact (screenCheckFast_eq w).symm

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {B : Placed A Q hb P hs}

private theorem coarse (K : Canonical B) (i j : Slot) : turns K j-turns K i≤2 := by
  let f:=K.action.1
  let s:=K.action.2
  have arc : DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc (turns K) i j=
      liftDiff A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s i j)) (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s i j)) := by
    rw [Bridge.Receiver.BridgeLeaf.Window.delta];exact DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.lift_arc _ _ _ _ _
  have up := lifted_step_bound A.arcs
    (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s i j)) (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s i j))
  rw [←arc,Bridge.Receiver.BridgeLeaf.Window.castStep,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.step_count] at up
  have bound : ∀ i j : Slot,(steps i j:ℚ)*arcTurnCap≤2 := by native_decide
  have cap : (steps i j:ℝ)*(arcTurnCap:ℝ)≤2 := by exact_mod_cast bound i j
  have wrap : 0≤(Bridge.Receiver.BridgeLeaf.Window.wrap i j:ℝ) := by unfold Bridge.Receiver.BridgeLeaf.Window.wrap;split_ifs <;> norm_num
  unfold DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc at up;linarith only [up,cap,wrap]

/-- Every emitted code is rechecked on the actual 26 faces. In particular an ear
jump is charged precisely when the corresponding OOO centers are a genuine edge. -/
theorem distance_bounds (K : Canonical B) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∀ i j : Slot,(den:ℝ)*turns K j-(den:ℝ)*turns K i≤(matrixGet (2*den) (closed K.w) i j:ℝ) := by
  let u := fun i : ℕ => (den:ℝ)*turns K (i:Slot)
  have raw (i j : Slot) : u j.val-u i.val≤((if i=j then 0 else 2*den:ℤ):ℝ) := by
    by_cases same : i=j
    · simp [same]
    · simp only [ite_eq_right same,Int.cast_mul,Int.cast_ofNat]
      dsimp only [u];simp only [Fin.cast_val_eq_self]
      have h := coarse K i j
      norm_num [den] at h ⊢;linarith only [h]
  have price (i j : Slot) (c : ℕ) (ok : lawful K.w i j c) : u j.val-u i.val≤(costInt i j c:ℝ) := by
    have h := K.path_bounds hc hu i j c ok
    have hcost : (costInt i j c:ℝ)=(den:ℝ)*(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.price i j c:ℝ) := by exact_mod_cast costs i j c
    dsimp only [u];simp only [Fin.cast_val_eq_self];rw [hcost]
    have p : (0:ℝ)≤den := by norm_num [den]
    simpa only [mul_sub] using mul_le_mul_of_nonneg_left h p
  have step (i j : Slot) (L : List ℕ) (v : ℤ) (hv : u j.val-u i.val≤(v:ℝ)) :
      u j.val-u i.val≤(L.foldl (fun best c => if lawful K.w i j c then min best (costInt i j c) else best) v:ℤ) := by
    induction L generalizing v with
    | nil => exact hv
    | cons c cs ih =>
      simp only [List.foldl_cons];apply ih;split_ifs with ok
      · exact_mod_cast (le_min hv (price i j c ok))
      · exact hv
  have init (i j : Slot) : u j.val-u i.val≤(matrixGet (2*den) (matrix K.w) i j:ℝ) := by
    simp only [matrix,matrixGet,Array.getElem?_ofFn,i.isLt,j.isLt,dite_eq_left,Option.getD_some]
    exact step i j _ _ (raw i j)
  have pos := closeFrom_sound (2*den) (matrix K.w) u init
  intro i j;simpa only [closed,u,Fin.cast_val_eq_self] using pos i j

theorem necessary (K : Canonical B) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : check K.w=true := by
  apply decide_eq_true
  intro i;have hi := distance_bounds K hc hu i i
  simp only [sub_self] at hi;exact_mod_cast hi

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen
