module

public import DiskCovering.N29.Lower.B15.Bridge.JointCircle
public import DiskCovering.N29.Lower.B15.Bridge.JointPlacement
meta import DiskCovering.N29.Lower.B15.Bridge.JointCircle
meta import DiskCovering.N29.Lower.B15.Bridge.JointPlacement
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Joint
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (dot length)
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped Classical BigOperators
noncomputable section

def margin : ℚ := 1/1000000
def epsilon : ℚ := 1/10^10
def threshold : ℚ := Root.cap^2+15*epsilon+margin
def family (k : Key) := if kindCode k=2 then Kind.gram else Kind.cubic
def unitForm : Terms 68 := all fun j : Slot => atom (.scalar (Plain.Net.anchor j) (Plain.Net.anchor j))
def boundaryForm (w : Plain.Net.Pair→ℚ×ℚ) : Terms 68 := all fun i : Slot => all fun j : Slot =>
  weight ((w (i,j)).1/2) (atom (.sq (Plain.Net.anchor i) (Plain.Net.anchor j)))++
    weight (w (i,j)).2 (atom (.determinant (Plain.Net.anchor i) (Plain.Net.anchor j)))
def residual (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) (k : Key) (w : Plain.Net.Pair→ℚ×ℚ) :=
  weight (1/mass k) (weighted i k)++(weight (-1) (boundaryForm w)++weight epsilon unitForm)
private theorem boundary_eval (w : Plain.Net.Pair→ℚ×ℚ) (z : N→Point) :
    value z (boundaryForm w)=terminalValue w (z∘Plain.Net.anchor) := by
  simp only [boundaryForm,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_div,Rat.cast_ofNat,
    terminalValue,Fintype.sum_prod_type,Function.comp_apply]

theorem impossible_when (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) (k : Key) (w : Plain.Net.Pair→ℚ×ℚ) (z : N→Point) {a : Slot→ℝ}
    (ord : Ordered (z∘Plain.Net.anchor) a) (bill gap : ℚ) (positive : 0<mass k) (nonneg : 0≤bill) (strict : 0<gap)
    {r : ℝ} (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) (top : value z (weighted i k)≤(bill:ℝ)*r^2)
    (root : pd (residual i k w)=true)
    (floor : ((bill/mass k*Root.cap^2+15*epsilon+gap:ℚ):ℝ)≤terminalValue w (z∘Plain.Net.anchor)) : False := by
  have psd := nonnegative root z
  have each (j : Slot) : Geometry.Basic.dot (z (Plain.Net.anchor j)) (z (Plain.Net.anchor j))=1 := by
    have u := ord.unit_length j
    change (z (Plain.Net.anchor j)).1^2+(z (Plain.Net.anchor j)).2^2=1 at u
    dsimp [Geometry.Basic.dot];linarith only [u]
  have unit : value z unitForm=15 := by simp [unitForm,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,each]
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


def test (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) (k : Key) (w : Plain.Net.Pair→ℚ×ℚ) :=
  decide (address i=k.val ∧ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i=(-1) ∧ (kindCode k=2 ∨ kindCode k=3) ∧
    0<mass k ∧ (∀ e,0≤coins k e) ∧ (∀ j,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.row ((DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.table (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)).get j)∈centers (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)) ∧
    (∀ p : Plain.Net.Pair,¬p.1<p.2 → w p=(0,0))) &&
    (pd (residual i k w) && decide (∀ t,threshold≤coefficient (family k) w t))

private def upperPairs15List : List Plain.Net.Pair :=
  ((List.finRange 15).flatMap fun i =>
    ((List.finRange 15).filter fun j => decide (i < j)).map fun j => (i, j))

private def upperPairs15 : Array Plain.Net.Pair := upperPairs15List.toArray

private theorem upperPairs15_mem (p : Plain.Net.Pair) : p ∈ upperPairs15.toList ↔ p.1 < p.2 := by
  change p ∈ upperPairs15List ↔ p.1 < p.2
  simp only [upperPairs15List, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, hlt, heq⟩; cases heq; exact hlt
  · intro hlt; exact ⟨p.1, p.2, hlt, rfl⟩

private theorem upperPairs15_nodup : upperPairs15.toList.Nodup := by native_decide

private theorem list_foldl_add15 {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

private theorem upperPairs15_sum (f : Plain.Net.Pair → ℤ) (hzero : ∀ p, ¬ p.1 < p.2 → f p = 0) :
    (upperPairs15.toList.map f).sum = ∑ p : Plain.Net.Pair, f p := by
  set U := upperPairs15.toList.toFinset
  have h1 : (upperPairs15.toList.map f).sum = ∑ p ∈ U, f p :=
    (List.sum_toFinset f upperPairs15_nodup).symm
  rw [h1]
  refine Finset.sum_subset (Finset.subset_univ U) fun p _ hp => ?_
  apply hzero p
  intro hlt
  exact hp (List.mem_toFinset.mpr ((upperPairs15_mem p).mpr hlt))

private def lcmPairDen (w : Plain.Net.Pair → ℚ × ℚ) : List Plain.Net.Pair → ℕ
  | [] => 1
  | p :: rest => Nat.lcm (Nat.lcm (w p).1.den (w p).2.den) (lcmPairDen w rest)

private theorem lcmPairDen_pos (w : Plain.Net.Pair → ℚ × ℚ) (l : List Plain.Net.Pair) :
    0 < lcmPairDen w l := by
  induction l with
  | nil => simp [lcmPairDen]
  | cons p rest ih => exact Nat.lcm_pos (Nat.lcm_pos (w p).1.den_pos (w p).2.den_pos) ih

private theorem lcmPairDen_dvd (w : Plain.Net.Pair → ℚ × ℚ) (l : List Plain.Net.Pair) :
    ∀ p ∈ l, (w p).1.den ∣ lcmPairDen w l ∧ (w p).2.den ∣ lcmPairDen w l := by
  induction l with
  | nil => intro p hp; cases hp
  | cons x rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact ⟨dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _),
             dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)⟩
    · exact ⟨dvd_trans (ih p hrest).1 (Nat.dvd_lcm_right _ _),
             dvd_trans (ih p hrest).2 (Nat.dvd_lcm_right _ _)⟩

private def jointPriceInt (k : Kind) (ph : Fin 4) (m : Fin 14) (b : ℕ) : ℤ :=
  let baseInt : ℤ := match ph.val with
    | 0 => 0
    | 1 => -640000000000
    | _ => -320000000000
  baseInt + Chords.unpacked.getD (10 * (14 * (4 * (degree k - 2) + ph.val) + m.val) + b) 0

private theorem jointPriceInt_eq (k : Kind) (hk : k ≠ .quartic) (ph : Fin 4) (m : Fin 14) (b : ℕ) :
    ((jointPriceInt k ph m b : ℤ) : ℚ) / 320000000000 =
      Chords.base ⟨k, ph⟩ + Chords.price ⟨k, ph⟩ m b := by
  have hk' : ¬ (⟨k, ph⟩ : Chords.Chart).k = .quartic := hk
  fin_cases ph <;>
    simp only [jointPriceInt, Chords.base, Chords.price, Chords.entry, Chords.credit,
      Chords.denominator, hk', ite_false, add_zero] <;>
    push_cast <;> ring

private theorem abs_rat_scale (den : ℕ) (x : ℚ) (hpos : 0 < den) (hdvd : x.den ∣ den) :
    (((x.num.natAbs * (den / x.den) : ℕ) : ℤ) : ℚ) / (den : ℚ) = |x| := by
  have hmul : den / x.den * x.den = den := Nat.div_mul_cancel hdvd
  have hden0 : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hxden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hxdenpos : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr x.den_pos
  have habs : |x| = (x.num.natAbs : ℚ) / (x.den : ℚ) := by
    conv_lhs => rw [← x.num_div_den]
    rw [abs_div, abs_of_pos hxdenpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hcast : ((den / x.den : ℕ) : ℚ) * (x.den : ℚ) = (den : ℚ) := by exact_mod_cast hmul
  rw [habs, Int.cast_natCast, Nat.cast_mul, div_eq_div_iff hden0 hxden0, ← hcast]
  ring

private def pairValInt (k : Kind) (wDen : ℕ) (w : Plain.Net.Pair → ℚ × ℚ) (p : Plain.Net.Pair) (b : ℕ) : ℤ :=
  let (x, y) := w p
  let c1 : ℤ := (x.num.natAbs * (wDen / x.den) : ℕ)
  let c2 : ℤ := (y.num.natAbs * (wDen / y.den) : ℕ)
  let ph1 : Fin 4 := if 0 ≤ x then 0 else 1
  let ph2 : Fin 4 := if 0 ≤ y then 2 else 3
  let m := Plain.Net.mode p
  c1 * jointPriceInt k ph1 m b + c2 * jointPriceInt k ph2 m b

private theorem pairValInt_eq (k : Kind) (hk : k ≠ .quartic) (wDen : ℕ) (hwPos : 0 < wDen)
    (w : Plain.Net.Pair → ℚ × ℚ) (p : Plain.Net.Pair)
    (hd1 : (w p).1.den ∣ wDen) (hd2 : (w p).2.den ∣ wDen) (b : ℕ) :
    ((pairValInt k wDen w p b : ℤ) : ℚ) / ((wDen : ℚ) * 320000000000) =
      combination k w p b := by
  unfold pairValInt combination term channel
  dsimp only
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have h1 := jointPriceInt_eq k hk (if 0 ≤ (w p).1 then 0 else 1) (Plain.Net.mode p) b
  have h2 := jointPriceInt_eq k hk (if 0 ≤ (w p).2 then 2 else 3) (Plain.Net.mode p) b
  have ha1 := abs_rat_scale wDen (w p).1 hwPos hd1
  have ha2 := abs_rat_scale wDen (w p).2 hwPos hd2
  have hden0 : (wDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hwPos)
  rw [← ha1, ← ha2, ← h1, ← h2]
  push_cast
  field_simp [hden0]

private theorem mask15_bool_eq (p : Plain.Net.Pair) (u : Slot) :
    (p.1.val ≤ u.val && u.val < p.2.val) = Plain.Net.mask p u := by
  apply Bool.eq_iff_iff.mpr
  simp only [Plain.Net.mask, Bool.and_eq_true, decide_eq_true_eq, Fin.le_def, Fin.lt_def]

private theorem sym15_surj (k : Kind) (s : _root_.Sym Slot (degree k)) :
    ∃ t : Tuple k, project k t = s := by
  rcases s with ⟨m, hm⟩
  induction m using Quotient.ind with
  | _ l =>
    have hl : l.length = degree k := hm
    refine ⟨fun i => l[i.val]'(by omega), ?_⟩
    apply Subtype.ext
    change Quotient.mk _ (List.ofFn fun i : Fin (degree k) => l[i.val]'(by omega)) = Quotient.mk _ l
    congr 1
    apply List.ext_getElem
    · simp [hl]
    · intro i hi1 hi2; simp

private theorem project15_addr (k : Kind) (t : Tuple k) (p : Plain.Net.Pair) :
    ((project k t).val.map fun j => (Plain.Net.mask p j).toNat).sum = count (Plain.Net.mask p ∘ t) := by
  simp [project, count, _root_.Sym.ofVector, Multiset.map_coe, List.map_ofFn,
    List.sum_ofFn, Function.comp_def]

private def jointGramEntries15 (wDen : ℕ) (w : Plain.Net.Pair → ℚ × ℚ) :
    Array (Nat × Nat × Int × Int × Int) :=
  upperPairs15.map fun p =>
    (p.1.val, p.2.val, pairValInt .gram wDen w p 0, pairValInt .gram wDen w p 1, pairValInt .gram wDen w p 2)

private def jointCubicEntries15 (wDen : ℕ) (w : Plain.Net.Pair → ℚ × ℚ) :
    Array (Nat × Nat × Int × Int × Int × Int) :=
  upperPairs15.map fun p =>
    (p.1.val, p.2.val, pairValInt .cubic wDen w p 0, pairValInt .cubic wDen w p 1,
      pairValInt .cubic wDen w p 2, pairValInt .cubic wDen w p 3)

private theorem jointGramEntries15_eq (w : Plain.Net.Pair → ℚ × ℚ)
    (htri : ∀ p : Plain.Net.Pair, ¬ p.1 < p.2 → w p = (0, 0)) (u v : Slot) :
    let wDen := lcmPairDen w upperPairs15.toList
    (((jointGramEntries15 wDen w).foldl (fun s (i, j, v0, v1, v2) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) + (if i ≤ v.val && v.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 : ℤ) : ℚ) / ((wDen : ℚ) * 320000000000) =
    coefficient .gram w (project .gram ![u, v]) := by
  intro wDen
  have hwPos : 0 < wDen := lcmPairDen_pos w upperPairs15.toList
  rw [← Array.foldl_toList, jointGramEntries15, Array.toList_map, List.foldl_map]
  rw [list_foldl_add15 upperPairs15.toList, zero_add]
  have hmap : upperPairs15.toList.map (fun p =>
      let c := (if p.1.val ≤ u.val && u.val < p.2.val then 1 else 0) +
               (if p.1.val ≤ v.val && v.val < p.2.val then 1 else 0)
      if c == 0 then pairValInt .gram wDen w p 0 else if c == 1 then pairValInt .gram wDen w p 1
      else pairValInt .gram wDen w p 2) =
      upperPairs15.toList.map (fun p =>
        pairValInt .gram wDen w p (count (Plain.Net.mask p ∘ ![u, v]))) := by
    apply List.map_congr_left
    intro p _
    rw [mask15_bool_eq p u, mask15_bool_eq p v]
    have hcnt : count (Plain.Net.mask p ∘ ![u, v]) = (Plain.Net.mask p u).toNat + (Plain.Net.mask p v).toNat := by
      simp [count, Fin.sum_univ_two]
    rw [hcnt]; cases Plain.Net.mask p u <;> cases Plain.Net.mask p v <;> rfl
  rw [hmap, upperPairs15_sum _ (fun p hp => by simp [pairValInt, htri p hp]), Int.cast_sum, Finset.sum_div]
  unfold coefficient
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [project15_addr .gram ![u, v] p]
  by_cases hlt : p.1 < p.2
  · have hd := lcmPairDen_dvd w upperPairs15.toList p ((upperPairs15_mem p).mpr hlt)
    exact pairValInt_eq .gram (by decide) wDen hwPos w p hd.1 hd.2 _
  · simp [pairValInt, combination, term, htri p hlt]

private theorem jointCubicEntries15_eq (w : Plain.Net.Pair → ℚ × ℚ)
    (htri : ∀ p : Plain.Net.Pair, ¬ p.1 < p.2 → w p = (0, 0)) (u v y : Slot) :
    let wDen := lcmPairDen w upperPairs15.toList
    (((jointCubicEntries15 wDen w).foldl (fun s (i, j, v0, v1, v2, v3) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) +
               (if i ≤ v.val && v.val < j then 1 else 0) +
               (if i ≤ y.val && y.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else if c == 2 then v2 else v3)) 0 : ℤ) : ℚ) / ((wDen : ℚ) * 320000000000) =
    coefficient .cubic w (project .cubic ![u, v, y]) := by
  intro wDen
  have hwPos : 0 < wDen := lcmPairDen_pos w upperPairs15.toList
  rw [← Array.foldl_toList, jointCubicEntries15, Array.toList_map, List.foldl_map]
  rw [list_foldl_add15 upperPairs15.toList, zero_add]
  have hmap : upperPairs15.toList.map (fun p =>
      let c := (if p.1.val ≤ u.val && u.val < p.2.val then 1 else 0) +
               (if p.1.val ≤ v.val && v.val < p.2.val then 1 else 0) +
               (if p.1.val ≤ y.val && y.val < p.2.val then 1 else 0)
      if c == 0 then pairValInt .cubic wDen w p 0 else if c == 1 then pairValInt .cubic wDen w p 1
      else if c == 2 then pairValInt .cubic wDen w p 2 else pairValInt .cubic wDen w p 3) =
      upperPairs15.toList.map (fun p =>
        pairValInt .cubic wDen w p (count (Plain.Net.mask p ∘ ![u, v, y]))) := by
    apply List.map_congr_left
    intro p _
    rw [mask15_bool_eq p u, mask15_bool_eq p v, mask15_bool_eq p y]
    have hcnt : count (Plain.Net.mask p ∘ ![u, v, y]) =
        (Plain.Net.mask p u).toNat + (Plain.Net.mask p v).toNat + (Plain.Net.mask p y).toNat := by
      simp [count, Fin.sum_univ_three, add_assoc]
    rw [hcnt]; cases Plain.Net.mask p u <;> cases Plain.Net.mask p v <;> cases Plain.Net.mask p y <;> rfl
  rw [hmap, upperPairs15_sum _ (fun p hp => by simp [pairValInt, htri p hp]), Int.cast_sum, Finset.sum_div]
  unfold coefficient
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [project15_addr .cubic ![u, v, y] p]
  by_cases hlt : p.1 < p.2
  · have hd := lcmPairDen_dvd w upperPairs15.toList p ((upperPairs15_mem p).mpr hlt)
    exact pairValInt_eq .cubic (by decide) wDen hwPos w p hd.1 hd.2 _
  · simp [pairValInt, combination, term, htri p hlt]

private def addEntryJoint (M : Array (Array Int)) (r c : Nat) (d : Int) : Array (Array Int) :=
  let row := M.getD r #[]
  M.set! r (row.set! c (row.getD c 0 + d))

private theorem addEntryJoint_size {M : Array (Array Int)} {n : Nat} (r c : Nat) (d : Int)
    (hM : M.size = n) : (addEntryJoint M r c d).size = n := by
  unfold addEntryJoint; rw [Array.size_set!, hM]

private theorem addEntryJoint_row_size {M : Array (Array Int)} {n : Nat} (r c : Nat) (d : Int)
    (hM : M.size = n) (hR : ∀ i < n, (M.getD i #[]).size = n) (hr : r < n) :
    ∀ i < n, ((addEntryJoint M r c d).getD i #[]).size = n := by
  intro i hi
  unfold addEntryJoint
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hir : i = r
  · subst hir
    have h1 : i < M.size := by omega
    rw [ite_eq_left rfl, ite_eq_left h1, Option.getD_some, Array.size_set!]
    exact hR i hi
  · rw [ite_eq_right (Ne.symm hir), ← Array.getD_eq_getD_getElem?]
    exact hR i hi

private theorem addEntryJoint_getD {M : Array (Array Int)} {n : Nat} (r c : Nat) (d : Int)
    (hM : M.size = n) (hR : ∀ i < n, (M.getD i #[]).size = n) (hr : r < n) (hc : c < n)
    (i j : Fin n) :
    ((addEntryJoint M r c d).getD i.val #[]).getD j.val 0 =
      (M.getD i.val #[]).getD j.val 0 + (if i.val = r ∧ j.val = c then d else 0) := by
  unfold addEntryJoint
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds]
  by_cases hir : i.val = r
  · have h1 : r < M.size := by omega
    rw [ite_eq_left hir.symm, ite_eq_left h1, Option.getD_some,
        Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hjc : j.val = c
    · have h2 : c < (M.getD r #[]).size := by rw [hR r hr]; exact hc
      rw [ite_eq_left hjc.symm, ite_eq_left h2, Option.getD_some, ite_eq_left ⟨hir, hjc⟩, ← hir, ← hjc]
    · rw [ite_eq_right (Ne.symm hjc), ← Array.getD_eq_getD_getElem?,
        ite_eq_right (fun h => hjc h.2), add_zero, ← hir]
  · rw [ite_eq_right (fun h => hir h.symm), ← Array.getD_eq_getD_getElem?,
      ← Array.getD_eq_getD_getElem?, ite_eq_right (fun h => hir h.1), add_zero]

private def addAtomJoint (v : ℕ) (M : Array (Array Int)) (k : Int) : Atom v → Array (Array Int)
  | .sq a b =>
    let ax := a.val; let ay := v + a.val
    let bx := b.val; let by_ := v + b.val
    let k2 := 2 * k
    let M := addEntryJoint M ax ax k2
    let M := addEntryJoint M bx bx k2
    let M := addEntryJoint M ax bx (-k2)
    let M := addEntryJoint M bx ax (-k2)
    let M := addEntryJoint M ay ay k2
    let M := addEntryJoint M by_ by_ k2
    let M := addEntryJoint M ay by_ (-k2)
    addEntryJoint M by_ ay (-k2)
  | .scalar a b =>
    let ax := a.val; let ay := v + a.val
    let bx := b.val; let by_ := v + b.val
    let M := addEntryJoint M ax bx k
    let M := addEntryJoint M bx ax k
    let M := addEntryJoint M ay by_ k
    addEntryJoint M by_ ay k
  | .determinant a b =>
    let ax := a.val; let ay := v + a.val
    let bx := b.val; let by_ := v + b.val
    let M := addEntryJoint M ax by_ k
    let M := addEntryJoint M by_ ax k
    let M := addEntryJoint M ay bx (-k)
    addEntryJoint M bx ay (-k)

private theorem addAtomJoint_size (v : ℕ) {M : Array (Array Int)} (hM : M.size = v + v)
    (hR : ∀ i < v + v, (M.getD i #[]).size = v + v) (k : Int) (a : Atom v) :
    (addAtomJoint v M k a).size = v + v ∧ ∀ i < v + v, ((addAtomJoint v M k a).getD i #[]).size = v + v := by
  have step : ∀ {A : Array (Array Int)} (r c : Nat) (d : Int),
      A.size = v + v ∧ (∀ i < v + v, (A.getD i #[]).size = v + v) → r < v + v →
      (addEntryJoint A r c d).size = v + v ∧ ∀ i < v + v, ((addEntryJoint A r c d).getD i #[]).size = v + v :=
    fun r c d h hr => ⟨addEntryJoint_size r c d h.1, addEntryJoint_row_size r c d h.1 h.2 hr⟩
  cases a with
  | sq p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtomJoint; dsimp only
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _
      (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ ⟨hM, hR⟩ hp1) hq1) hp1) hq1) hp2) hq2) hp2) hq2
  | scalar p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtomJoint; dsimp only
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ ⟨hM, hR⟩ hp1) hq1) hp2) hq2
  | determinant p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtomJoint; dsimp only
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ ⟨hM, hR⟩ hp1) hq2) hp2) hq1

private theorem sq_part_eq_joint {v : ℕ} (r1 r2 : Nat) (k : ℚ) (i j : Fin (v + v)) :
    (if i.val = r1 ∧ j.val = r1 then 2 * k else 0) +
    (if i.val = r2 ∧ j.val = r2 then 2 * k else 0) +
    (if i.val = r1 ∧ j.val = r2 then -(2 * k) else 0) +
    (if i.val = r2 ∧ j.val = r1 then -(2 * k) else 0) =
    2 * k * (((if i.val = r1 then (1 : ℚ) else 0) - (if i.val = r2 then 1 else 0)) *
             ((if j.val = r1 then (1 : ℚ) else 0) - (if j.val = r2 then 1 else 0))) := by
  have h : ∀ (p1 p2 q1 q2 : Prop) [Decidable p1] [Decidable p2] [Decidable q1] [Decidable q2],
      (if p1 ∧ q1 then 2 * k else 0) + (if p2 ∧ q2 then 2 * k else 0) +
      (if p1 ∧ q2 then -(2 * k) else 0) + (if p2 ∧ q1 then -(2 * k) else 0) =
      2 * k * (((if p1 then (1 : ℚ) else 0) - (if p2 then 1 else 0)) *
               ((if q1 then (1 : ℚ) else 0) - (if q2 then 1 else 0))) := by
    intro p1 p2 q1 q2 _ _ _ _
    by_cases hp1 : p1 <;> by_cases hp2 : p2 <;> by_cases hq1 : q1 <;> by_cases hq2 : q2 <;>
      simp [hp1, hp2, hq1, hq2]
  exact h _ _ _ _

private theorem sym_part_eq_joint {v : ℕ} (r1 r2 : Nat) (k : ℚ) (i j : Fin (v + v)) :
    (if i.val = r1 ∧ j.val = r2 then k else 0) +
    (if i.val = r2 ∧ j.val = r1 then k else 0) =
    2 * k * (((if i.val = r1 then (1 : ℚ) else 0) * (if j.val = r2 then 1 else 0) +
              (if i.val = r2 then (1 : ℚ) else 0) * (if j.val = r1 then 1 else 0)) / 2) := by
  have h : ∀ (p1 p2 q1 q2 : Prop) [Decidable p1] [Decidable p2] [Decidable q1] [Decidable q2],
      (if p1 ∧ q2 then k else 0) + (if p2 ∧ q1 then k else 0) =
      2 * k * (((if p1 then (1 : ℚ) else 0) * (if q2 then 1 else 0) +
                (if p2 then (1 : ℚ) else 0) * (if q1 then 1 else 0)) / 2) := by
    intro p1 p2 q1 q2 _ _ _ _
    by_cases hp1 : p1 <;> by_cases hp2 : p2 <;> by_cases hq1 : q1 <;> by_cases hq2 : q2 <;>
      simp [hp1, hp2, hq1, hq2] <;> ring
  exact h _ _ _ _

private theorem basis_val_eq_joint {v : ℕ} (b : Bool) (p : Fin v) (i : Fin (v + v)) :
    basis b p i = if i.val = (if b then v + p.val else p.val) then 1 else 0 := by
  unfold basis ix
  cases b <;> simp [Fin.ext_iff]

private theorem addAtomJoint_getD (v : ℕ) {M : Array (Array Int)} (hM : M.size = v + v)
    (hR : ∀ i < v + v, (M.getD i #[]).size = v + v) (k : Int) (a : Atom v) (i j : Fin (v + v)) :
    (((addAtomJoint v M k a).getD i.val #[]).getD j.val 0 : ℚ) =
      ((M.getD i.val #[]).getD j.val 0 : ℚ) + 2 * (k : ℚ) * a.mat i j := by
  cases a with
  | sq p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtomJoint; dsimp only
    have s1 := addEntryJoint_size p.val p.val (2 * k) hM
    have r1 := addEntryJoint_row_size p.val p.val (2 * k) hM hR hp1
    have s2 := addEntryJoint_size q.val q.val (2 * k) s1
    have r2 := addEntryJoint_row_size q.val q.val (2 * k) s1 r1 hq1
    have s3 := addEntryJoint_size p.val q.val (-(2 * k)) s2
    have r3 := addEntryJoint_row_size p.val q.val (-(2 * k)) s2 r2 hp1
    have s4 := addEntryJoint_size q.val p.val (-(2 * k)) s3
    have r4 := addEntryJoint_row_size q.val p.val (-(2 * k)) s3 r3 hq1
    have s5 := addEntryJoint_size (v + p.val) (v + p.val) (2 * k) s4
    have r5 := addEntryJoint_row_size (v + p.val) (v + p.val) (2 * k) s4 r4 hp2
    have s6 := addEntryJoint_size (v + q.val) (v + q.val) (2 * k) s5
    have r6 := addEntryJoint_row_size (v + q.val) (v + q.val) (2 * k) s5 r5 hq2
    have s7 := addEntryJoint_size (v + p.val) (v + q.val) (-(2 * k)) s6
    have r7 := addEntryJoint_row_size (v + p.val) (v + q.val) (-(2 * k)) s6 r6 hp2
    rw [addEntryJoint_getD (v + q.val) (v + p.val) (-(2 * k)) s7 r7 hq2 hp2,
        addEntryJoint_getD (v + p.val) (v + q.val) (-(2 * k)) s6 r6 hp2 hq2,
        addEntryJoint_getD (v + q.val) (v + q.val) (2 * k) s5 r5 hq2 hq2,
        addEntryJoint_getD (v + p.val) (v + p.val) (2 * k) s4 r4 hp2 hp2,
        addEntryJoint_getD q.val p.val (-(2 * k)) s3 r3 hq1 hp1,
        addEntryJoint_getD p.val q.val (-(2 * k)) s2 r2 hp1 hq1,
        addEntryJoint_getD q.val q.val (2 * k) s1 r1 hq1 hq1,
        addEntryJoint_getD p.val p.val (2 * k) hM hR hp1 hp1]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_zero]
    have hx := sq_part_eq_joint p.val q.val (k : ℚ) i j
    have hy := sq_part_eq_joint (v + p.val) (v + q.val) (k : ℚ) i j
    simp only [Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.mat, DiskCovering.Energy.Graph.JointQuadraticForm.outer, basis_val_eq_joint,
      Bool.false_eq_true, ite_false, ite_true]
    linarith
  | scalar p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtomJoint; dsimp only
    have s1 := addEntryJoint_size p.val q.val k hM
    have r1 := addEntryJoint_row_size p.val q.val k hM hR hp1
    have s2 := addEntryJoint_size q.val p.val k s1
    have r2 := addEntryJoint_row_size q.val p.val k s1 r1 hq1
    have s3 := addEntryJoint_size (v + p.val) (v + q.val) k s2
    have r3 := addEntryJoint_row_size (v + p.val) (v + q.val) k s2 r2 hp2
    rw [addEntryJoint_getD (v + q.val) (v + p.val) k s3 r3 hq2 hp2,
        addEntryJoint_getD (v + p.val) (v + q.val) k s2 r2 hp2 hq2,
        addEntryJoint_getD q.val p.val k s1 r1 hq1 hp1,
        addEntryJoint_getD p.val q.val k hM hR hp1 hq1]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_zero]
    have hx := sym_part_eq_joint p.val q.val (k : ℚ) i j
    have hy := sym_part_eq_joint (v + p.val) (v + q.val) (k : ℚ) i j
    simp only [Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.mat, DiskCovering.Energy.Graph.JointQuadraticForm.symOuter, basis_val_eq_joint,
      Bool.false_eq_true, ite_false, ite_true]
    linarith
  | determinant p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtomJoint; dsimp only
    have s1 := addEntryJoint_size p.val (v + q.val) k hM
    have r1 := addEntryJoint_row_size p.val (v + q.val) k hM hR hp1
    have s2 := addEntryJoint_size (v + q.val) p.val k s1
    have r2 := addEntryJoint_row_size (v + q.val) p.val k s1 r1 hq2
    have s3 := addEntryJoint_size (v + p.val) q.val (-k) s2
    have r3 := addEntryJoint_row_size (v + p.val) q.val (-k) s2 r2 hp2
    rw [addEntryJoint_getD q.val (v + p.val) (-k) s3 r3 hq1 hp2,
        addEntryJoint_getD (v + p.val) q.val (-k) s2 r2 hp2 hq1,
        addEntryJoint_getD (v + q.val) p.val k s1 r1 hq2 hp1,
        addEntryJoint_getD p.val (v + q.val) k hM hR hp1 hq2]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_zero]
    have h1 := sym_part_eq_joint p.val (v + q.val) (k : ℚ) i j
    have h2 := sym_part_eq_joint (v + p.val) q.val (-(k : ℚ)) i j
    simp only [Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.mat, DiskCovering.Energy.Graph.JointQuadraticForm.symOuter, basis_val_eq_joint,
      Bool.false_eq_true, ite_false, ite_true]
    linarith

private def lcmDenJoint {v : ℕ} : Terms v → ℕ
  | [] => 1
  | t :: rest => Nat.lcm t.1.den (lcmDenJoint rest)

private theorem lcmDenJoint_pos {v : ℕ} (L : Terms v) : 0 < lcmDenJoint L := by
  induction L with
  | nil => simp [lcmDenJoint]
  | cons t rest ih => exact Nat.lcm_pos t.1.den_pos ih

private theorem lcmDenJoint_dvd {v : ℕ} (L : Terms v) : ∀ t ∈ L, t.1.den ∣ lcmDenJoint L := by
  induction L with
  | nil => intro t ht; cases ht
  | cons t rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih x hrest) (Nat.dvd_lcm_right _ _)

private def scaleCoeffJoint (den : ℕ) (q : ℚ) : ℤ :=
  q.num * ((den / q.den : ℕ) : ℤ)

private theorem scaleCoeffJoint_eq (den : ℕ) (q : ℚ) (hdvd : q.den ∣ den) :
    ((scaleCoeffJoint den q : ℤ) : ℚ) = (den : ℚ) * q := by
  unfold scaleCoeffJoint
  have hmul : den / q.den * q.den = den := Nat.div_mul_cancel hdvd
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcast : ((den / q.den : ℕ) : ℚ) * (q.den : ℚ) = (den : ℚ) := by exact_mod_cast hmul
  conv_rhs => rw [hq]
  rw [Int.cast_mul, Int.cast_natCast]
  field_simp [hden0]
  rw [← hcast]; ring

private def buildIntMatrixJointAux (v : ℕ) (den : ℕ) (M : Array (Array Int)) :
    Terms v → Array (Array Int)
  | [] => M
  | (c, a) :: rest => buildIntMatrixJointAux v den (addAtomJoint v M (scaleCoeffJoint den c) a) rest

private theorem buildIntMatrixJointAux_getD (v : ℕ) (den : ℕ) (M : Array (Array Int))
    (hM : M.size = v + v) (hR : ∀ i < v + v, (M.getD i #[]).size = v + v)
    (L : Terms v) (hdvd : ∀ t ∈ L, t.1.den ∣ den) (i j : Fin (v + v)) :
    (((buildIntMatrixJointAux v den M L).getD i.val #[]).getD j.val 0 : ℚ) =
      ((M.getD i.val #[]).getD j.val 0 : ℚ) + (2 * (den : ℤ) : ℚ) * matrix L i j := by
  induction L generalizing M with
  | nil => simp [buildIntMatrixJointAux, matrix]
  | cons t rest ih =>
    rcases t with ⟨c, a⟩
    have hsz := addAtomJoint_size v hM hR (scaleCoeffJoint den c) a
    have hrest : ∀ x ∈ rest, x.1.den ∣ den := fun x hx => hdvd x (List.mem_cons_of_mem _ hx)
    have hc : c.den ∣ den := hdvd (c, a) (List.mem_cons_self ..)
    unfold buildIntMatrixJointAux
    rw [ih _ hsz.1 hsz.2 hrest, addAtomJoint_getD v hM hR (scaleCoeffJoint den c) a i j,
      scaleCoeffJoint_eq den c hc]
    simp only [matrix, List.map_cons, List.sum_cons, Int.cast_natCast]
    ring

@[no_expose] private def buildIntMatrixJoint (v : ℕ) (L : Terms v) : Int × Array (Array Int) :=
  let den := lcmDenJoint L
  let zero := Array.replicate (v + v) (Array.replicate (v + v) 0)
  (2 * (den : Int), buildIntMatrixJointAux v den zero L)

private theorem buildIntMatrixJoint_pos (v : ℕ) (L : Terms v) :
    0 < (buildIntMatrixJoint v L).1 := by
  unfold buildIntMatrixJoint; dsimp only
  have := lcmDenJoint_pos L; omega

private theorem buildIntMatrixJoint_getD (v : ℕ) (L : Terms v) (i j : Fin (v + v)) :
    ((((buildIntMatrixJoint v L).2.getD i.val #[]).getD j.val 0 : Int) : ℚ) =
      ((buildIntMatrixJoint v L).1 : ℚ) * matrix L i j := by
  unfold buildIntMatrixJoint
  dsimp only
  have hM : (Array.replicate (v + v) (Array.replicate (v + v) (0 : Int))).size = v + v := by simp
  have hR : ∀ k < v + v, ((Array.replicate (v + v) (Array.replicate (v + v) (0 : Int))).getD k #[]).size = v + v := by
    intro k hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hk, Option.getD_some, Array.size_replicate]
  have h0 : ((Array.replicate (v + v) (Array.replicate (v + v) (0 : Int))).getD i.val #[]).getD j.val 0 = 0 := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, i.isLt, j.isLt, ite_true, Option.getD_some]
  rw [buildIntMatrixJointAux_getD v (lcmDenJoint L) _ hM hR L (lcmDenJoint_dvd L) i j,
    h0, Int.cast_zero, zero_add]
  push_cast; rfl

private def divRoundJoint (num den : Int) : Int :=
  if num ≥ 0 then (num + den / 2) / den else -((-num + den / 2) / den)

private def tryCholJoint (n : Nat) (S eps : Int) (B : Array (Array Int)) : Option (Array (Array Int)) := Id.run do
  let S2 : Int := S * S
  let mut C : Array (Array Int) := Array.replicate n (Array.replicate n 0)
  for j in [0:n] do
    let bj := B.getD j #[]
    let cj := C.getD j #[]
    let mut diag : Int := S2 * bj.getD j 0 - eps
    for k in [0:j] do
      let cjk := cj.getD k 0
      if cjk != 0 then diag := diag - cjk * cjk
    if diag ≤ 0 then return none
    let d : Int := (Nat.sqrt diag.toNat : Int)
    if d ≤ 0 then return none
    C := C.set! j (cj.set! j d)
    let cj := C.getD j #[]
    for i in [j+1:n] do
      let ci := C.getD i #[]
      let mut s : Int := S2 * (B.getD i #[]).getD j 0
      for k in [0:j] do
        let cik := ci.getD k 0
        let cjk := cj.getD k 0
        if cik != 0 && cjk != 0 then s := s - cik * cjk
      if s != 0 then
        C := C.set! i (ci.set! j (divRoundJoint s d))
  return some C

private def pdJointLoop (n : Nat) (S : Int) (B : Array (Array Int)) : Nat → Int → Bool
  | 0, _ => false
  | k + 1, eps =>
    match tryCholJoint n S eps B with
    | some C => Lower.NativeKernel.Matrix.certifyIntPD n S B C
    | none => pdJointLoop n S B k (eps / 4)

private theorem pdJointLoop_sound (n : Nat) (S : Int) (hS : 0 < S) (B : Array (Array Int))
    (k : Nat) (eps : Int) (h : pdJointLoop n S B k eps = true) :
    (∀ i j : Fin n, (B.getD i.val #[]).getD j.val 0 = (B.getD j.val #[]).getD i.val 0) ∧
    (∀ x : Fin n → ℚ, x ≠ 0 →
      0 < ∑ i : Fin n, ∑ j : Fin n, x i * (((B.getD i.val #[]).getD j.val 0 : Int) : ℚ) * x j) := by
  induction k generalizing eps with
  | zero => simp [pdJointLoop] at h
  | succ k ih =>
    unfold pdJointLoop at h
    cases hC : tryCholJoint n S eps B with
    | none =>
      simp only [hC] at h
      exact ih (eps / 4) h
    | some C =>
      simp only [hC] at h
      exact Lower.Classification.NativeBridge.certifyIntPD_sound n S hS B C h

@[no_expose] private def pdJoint (L : Terms 68) : Bool :=
  let (qden, B) := buildIntMatrixJoint 68 L
  let eps0 := qden / 100000000000
  if pdJointLoop 136 1024 B 20 (1024 * 1024 * eps0) then true
  else if pdJointLoop 136 1000000 B 20 (1000000 * 1000000 * eps0) then true
  else pdJointLoop 136 1000000000000 B 20 (1000000000000 * 1000000000000 * eps0)

private theorem pdJoint_sound (L : Terms 68) (h : pdJoint L = true) : pd L = true := by
  unfold pdJoint at h
  dsimp only at h
  set M := buildIntMatrixJoint 68 L
  have hQ : (0 : Int) < M.1 := buildIntMatrixJoint_pos 68 L
  have hB := buildIntMatrixJoint_getD 68 L
  have hPD : (∀ i j : Fin 136, (M.2.getD i.val #[]).getD j.val 0 = (M.2.getD j.val #[]).getD i.val 0) ∧
      (∀ x : Fin 136 → ℚ, x ≠ 0 →
        0 < ∑ i : Fin 136, ∑ j : Fin 136, x i * (((M.2.getD i.val #[]).getD j.val 0 : Int) : ℚ) * x j) := by
    split at h
    · exact pdJointLoop_sound 136 1024 (by decide) M.2 20 _ ‹_›
    · split at h
      · exact pdJointLoop_sound 136 1000000 (by decide) M.2 20 _ ‹_›
      · exact pdJointLoop_sound 136 1000000000000 (by decide) M.2 20 _ h
  obtain ⟨hSymB, hPDB⟩ := hPD
  have hQpos : (0 : ℚ) < (M.1 : ℚ) := by exact_mod_cast hQ
  have hSymA : ∀ i j : Fin 136, matrix L i j = matrix L j i := by
    intro i j
    have h1 := hB i j
    have h2 := hB j i
    have h3 : (((M.2.getD i.val #[]).getD j.val 0 : Int) : ℚ) =
        (((M.2.getD j.val #[]).getD i.val 0 : Int) : ℚ) := by exact_mod_cast hSymB i j
    nlinarith
  have hPDA : ∀ x : Fin 136 → ℚ, x ≠ 0 → 0 < ∑ i : Fin 136, ∑ j : Fin 136, x i * matrix L i j * x j := by
    intro x hx
    have hpos := hPDB x hx
    have hEq : ∑ i : Fin 136, ∑ j : Fin 136, x i * (((M.2.getD i.val #[]).getD j.val 0 : Int) : ℚ) * x j =
        (M.1 : ℚ) * ∑ i : Fin 136, ∑ j : Fin 136, x i * matrix L i j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB i j]; ring
    rw [hEq] at hpos
    nlinarith
  have hLDL := Lower.Classification.NativeBridge.ldl_check_of_posDef (matrix L) hSymA hPDA
  unfold pd
  rwa [Exact.Certificate.FiniteTable.materialize_get (matrix L)]

private theorem pdFast68_eq (L : Terms 68) :
    (if pdJoint L then true else pd L) = pd L := by
  cases h : pdJoint L with
  | false => rfl
  | true => exact (pdJoint_sound L h).symm

@[no_expose] def testFast (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) (k : Key) (w : Plain.Net.Pair → ℚ × ℚ) : Bool :=
  if !(decide (address i = k.val ∧ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i = (-1) ∧ (kindCode k = 2 ∨ kindCode k = 3) ∧
      0 < mass k ∧ (∀ e, 0 ≤ coins k e) ∧
      (∀ j, DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.row ((DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.table (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)).get j) ∈ centers (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)) ∧
      (∀ p : Plain.Net.Pair, ¬ p.1 < p.2 → w p = (0, 0)))) then false
  else
    let wDen := lcmPairDen w upperPairs15.toList
    let thresh := Int.ceil (threshold * ((wDen : ℚ) * 320000000000))
    let coeffOk := if kindCode k = 2 then
      Lower.NativeKernel.Simplex.checkSymInt2 15 (jointGramEntries15 wDen w) thresh
    else
      Lower.NativeKernel.Simplex.checkSymInt3 15 (jointCubicEntries15 wDen w) thresh
    let pdOk := let L := residual i k w; if pdJoint L then true else pd L
    pdOk && coeffOk

@[csimp] theorem test_eq_fast : test = testFast := by
  funext i k w
  apply Bool.eq_iff_iff.mpr
  unfold test testFast
  by_cases hsh : address i = k.val ∧ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i = (-1) ∧ (kindCode k = 2 ∨ kindCode k = 3) ∧
      0 < mass k ∧ (∀ e, 0 ≤ coins k e) ∧
      (∀ j, DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.row ((DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.table (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)).get j) ∈ centers (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)) ∧
      (∀ p : Plain.Net.Pair, ¬ p.1 < p.2 → w p = (0, 0))
  · simp only [decide_eq_true hsh, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and,
      Bool.and_eq_true, decide_eq_true_eq, pdFast68_eq]
    have htri := hsh.2.2.2.2.2.2
    set wDen := lcmPairDen w upperPairs15.toList
    have hps : (0 : ℚ) < (wDen : ℚ) * 320000000000 := by
      have := lcmPairDen_pos w upperPairs15.toList
      positivity
    have hiff : ∀ kk : Kind, (∀ t, threshold ≤ coefficient kk w t) ↔
        (∀ t : Tuple kk, threshold ≤ coefficient kk w (project kk t)) := by
      intro kk; constructor
      · intro h t; exact h (project kk t)
      · intro h s; obtain ⟨t, rfl⟩ := sym15_surj kk s; exact h t
    suffices hce :
        (∀ t, threshold ≤ coefficient (family k) w t) ↔
        (if kindCode k = 2 then
          Lower.NativeKernel.Simplex.checkSymInt2 15 (jointGramEntries15 wDen w)
            (Int.ceil (threshold * ((wDen : ℚ) * 320000000000)))
        else
          Lower.NativeKernel.Simplex.checkSymInt3 15 (jointCubicEntries15 wDen w)
            (Int.ceil (threshold * ((wDen : ℚ) * 320000000000)))) = true by
      rw [hce]
    by_cases hk2 : kindCode k = 2
    · have hfam : family k = .gram := ite_eq_left hk2
      rw [hfam, hiff .gram, ite_eq_left hk2, Lower.Classification.NativeBridge.checkSymInt2_iff]
      constructor
      · intro h u v
        have h1 := h (![u, v] : Tuple .gram)
        rw [← jointGramEntries15_eq w htri u v, le_div_iff₀ hps] at h1
        exact Int.ceil_le.mpr h1
      · intro h t
        let t' : Fin 2 → Slot := t
        have h1 := h (t' 0) (t' 1)
        have heq : (![t' 0, t' 1] : Tuple .gram) = t := by funext j; fin_cases j <;> rfl
        rw [← heq, ← jointGramEntries15_eq w htri (t' 0) (t' 1), le_div_iff₀ hps]
        exact Int.ceil_le.mp h1
    · have hfam : family k = .cubic := ite_eq_right hk2
      rw [hfam, hiff .cubic, ite_eq_right hk2, Lower.Classification.NativeBridge.checkSymInt3_iff]
      constructor
      · intro h u v y
        have h1 := h (![u, v, y] : Tuple .cubic)
        rw [← jointCubicEntries15_eq w htri u v y, le_div_iff₀ hps] at h1
        exact Int.ceil_le.mpr h1
      · intro h t
        let t' : Fin 3 → Slot := t
        have h1 := h (t' 0) (t' 1) (t' 2)
        have heq : (![t' 0, t' 1, t' 2] : Tuple .cubic) = t := by funext j; fin_cases j <;> rfl
        rw [← heq, ← jointCubicEntries15_eq w htri (t' 0) (t' 1) (t' 2), le_div_iff₀ hps]
        exact Int.ceil_le.mp h1
  · simp only [decide_eq_false hsh, Bool.false_and, Bool.not_false, ite_true]

theorem excludes {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {g : Run→ℕ} (B : ChargePlacement g r) (ports : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Charges B D) (wallet : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Wallet B)
    (i : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id) (k : Key) (w : Plain.Net.Pair→ℚ×ℚ) (same : g=DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i) (ok : test i k w=true)
    (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : False := by
  subst g
  obtain ⟨shape,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨joint,phase⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨_,_,_,pos,nonneg,rows,triangle⟩ := of_decide_eq_true shape
  obtain ⟨z,a,ord,cells⟩ := placed i B ports wallet rows
  have top := weighted_upper i k z nonneg cells
  have low := price (family k) w threshold triangle (of_decide_eq_true phase) ord
  apply impossible_when i k w z ord (mass k) margin pos pos.le (by norm_num [margin]) hr hu top joint
  simpa only [div_self (ne_of_gt pos),one_mul,threshold] using low

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Joint
