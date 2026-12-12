module

public import DiskCovering.N29.Lower.B18.SharedLeaf
public import Std.Data.HashMap.Lemmas
meta import DiskCovering.N29.Lower.B18.SharedLeaf
meta import Std.Data.HashMap.Lemmas

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
open Geometry.Basic (dot)
open Geometry.Radial (sqDist_swap)
open Exact.Interval Geometry.Circle.HarmonicCapTree
open DiskCovering.N29.Lower.Classification
open scoped BigOperators Classical

def ownerRange : Bounds := ⟨351/100,451/100⟩
def endRange (l : Bool) : Bounds := ⟨151/100,if l then 235/100 else 451/100⟩
def empty (both : Bool) (S T V : Bounds) := decide (351/100<min S.lo T.lo ∨
  (outerW S T V).hi<(outerW S T V).lo ∨
  (both=true ∧ (innerW S T).hi<(innerW S T).lo) ∨
  (7/20+2≤V.lo ∧ available both S T V<0))

def eqPrices (p q : Prices) : Bool :=
  p.k == q.k && p.h == q.h && p.lam == q.lam &&
  (List.finRange 17).all (fun i => p.weight i == q.weight i) &&
  p.g == q.g && p.eta == q.eta &&
  (List.finRange 3).all (fun i => p.premium i == q.premium i) &&
  p.outer == q.outer &&
  (List.finRange 3).all (fun i => p.limit i == q.limit i)

private theorem eqPrices_refl (p : Prices) : eqPrices p p = true := by
  unfold eqPrices
  simp

def priceRow (p : Prices) : Option (Fin 6) :=
  if p.k == 7 && p.h == 1 then (if eqPrices p (rows 0) then some 0 else none)
  else if p.k == 7 && p.h == 2 then (if eqPrices p (rows 1) then some 1 else none)
  else if p.k == 7 && p.h == 3 then (if eqPrices p (rows 2) then some 2 else none)
  else if p.k == 8 && p.h == 1 then (if eqPrices p (rows 3) then some 3 else none)
  else if p.k == 8 && p.h == 2 then (if eqPrices p (rows 4) then some 4 else none)
  else if p.k == 9 && p.h == 1 then (if eqPrices p (rows 5) then some 5 else none)
  else none

private theorem rows_kh :
    ((rows 0).k = 7 ∧ (rows 0).h = 1) ∧
    ((rows 1).k = 7 ∧ (rows 1).h = 2) ∧
    ((rows 2).k = 7 ∧ (rows 2).h = 3) ∧
    ((rows 3).k = 8 ∧ (rows 3).h = 1) ∧
    ((rows 4).k = 8 ∧ (rows 4).h = 2) ∧
    ((rows 5).k = 9 ∧ (rows 5).h = 1) := by
  unfold rows
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private theorem priceRow_rows (i : Fin 6) : priceRow (rows i) = some i := by
  obtain ⟨⟨k0, h0⟩, ⟨k1, h1⟩, ⟨k2, h2⟩, ⟨k3, h3⟩, ⟨k4, h4⟩, ⟨k5, h5⟩⟩ := rows_kh
  fin_cases i
  · simp [priceRow, k0, h0, eqPrices_refl]
  · simp [priceRow, k1, h1, eqPrices_refl]
  · simp [priceRow, k2, h2, eqPrices_refl]
  · simp [priceRow, k3, h3, eqPrices_refl]
  · simp [priceRow, k4, h4, eqPrices_refl]
  · simp [priceRow, k5, h5, eqPrices_refl]

def edgeLeaf (p : Prices) (l r : Bool) (S T V : Bounds) : Bool :=
  match priceRow p with
  | some row => acceptAff row l r S T V
  | none => acceptEdge p l r S T V

def sameBounds (S T : Bounds) : Bool := S.lo == T.lo && S.hi == T.hi

private theorem sameBounds_refl (S : Bounds) : sameBounds S S = true := by
  unfold sameBounds
  simp

private theorem sameBounds_eq {S T : Bounds} (h : sameBounds S T = true) : S = T := by
  obtain ⟨slo, shi⟩ := S
  obtain ⟨tlo, thi⟩ := T
  simp only [sameBounds, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, h.2]

def edgeRunCore (sym : Bool) (p : Prices) (l r : Bool) (S T V : Bounds) : ℕ → Bool
  | 0 => (sym && decide (T.hi < S.lo)) || empty (l && r) S T V || edgeLeaf p l r S T V
  | k+1 => ((sym && decide (T.hi < S.lo)) || empty (l && r) S T V || edgeLeaf p l r S T V) ||
    (if max (T.hi-T.lo) (V.hi-V.lo)≤S.hi-S.lo
      then edgeRunCore sym p l r (leftHalf S) T V k && edgeRunCore sym p l r (rightHalf S) T V k
      else if V.hi-V.lo≤T.hi-T.lo
      then edgeRunCore sym p l r S (leftHalf T) V k && edgeRunCore sym p l r S (rightHalf T) V k
      else edgeRunCore sym p l r S T (leftHalf V) k && edgeRunCore sym p l r S T (rightHalf V) k)

def edgeRun (p : Prices) (l r : Bool) (S T V : Bounds) (k : ℕ) : Bool :=
  if !l && r then edgeRunCore false p true false T S V k
  else if l == r && sameBounds S T then edgeRunCore true p l r S T V k
  else edgeRunCore false p l r S T V k

def ownerRun (p : Prices) (V : Bounds) : ℕ→Bool
  | 0 => fixedCheck V && decide (fixedPay p V≤p.outer)
  | k+1 => (fixedCheck V && decide (fixedPay p V≤p.outer)) ||
    (ownerRun p (leftHalf V) k && ownerRun p (rightHalf V) k)
def needed (p : Prices) (l r : Bool) := l || r || decide (0<10-p.k-p.h)
def rowCheck (p : Prices) := ownerRun p ownerRange 32 && decide (∀ l r : Bool,needed p l r=true →
  edgeRun p l r (endRange l) (endRange r) ownerRange 66=true)
def allRows := decide (∀ row : Fin 6,rowCheck (rows row)=true)

@[no_expose] private def qRadii : Vector Lower.NativeKernel.Q 17 :=
  Vector.ofFn (fun i : Fin 17 => NativeBridge.ofRat (radii i))

private theorem qRadii_get (i : Fin 17) :
    qRadii[i.val] = NativeBridge.ofRat (radii i) := by
  dsimp only [qRadii]; exact Vector.getElem_ofFn i.isLt

@[no_expose] private def ownerRowsFast (vN : Lower.NativeKernel.Bounds) : Vector (Lower.NativeKernel.Q × Lower.NativeKernel.Q) 17 :=
  Vector.ofFn (fun i : Fin 17 => Lower.NativeKernel.Trig.angleRow vN (qRadii[i.val]'i.isLt))

@[no_expose] private def ownerChkAux (vN : Lower.NativeKernel.Bounds)
    (rs : Vector (Lower.NativeKernel.Q × Lower.NativeKernel.Q) 17) : Nat → Bool
  | 0 => true
  | n + 1 =>
    ownerChkAux vN rs n &&
    (if hn : n < 17 then
      let r := rs[n]'hn
      Lower.NativeKernel.Trig.angleRowCheck r.1 r.2 vN (qRadii[n]'hn)
    else true)

private theorem ownerChkAux_spec (vN : Lower.NativeKernel.Bounds)
    (rs : Vector (Lower.NativeKernel.Q × Lower.NativeKernel.Q) 17) :
    ∀ m ≤ 17, ownerChkAux vN rs m = true →
    ∀ i : Fin 17, i.val < m →
      let r := rs[i.val]'i.isLt
      Lower.NativeKernel.Trig.angleRowCheck r.1 r.2 vN (qRadii[i.val]'i.isLt) = true := by
  intro m hm htrue
  induction m with
  | zero => intro i hi; omega
  | succ k ih =>
    unfold ownerChkAux at htrue
    obtain ⟨hprev, hcur⟩ := Bool.and_eq_true_iff.mp htrue
    have hk : k < 17 := hm
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · exact ih hk.le hprev i hlt
    · simp only [hk, ↓reduceDIte] at hcur
      have hie : i = ⟨k, hk⟩ := Fin.ext heq
      subst hie; exact hcur

@[no_expose] private def ownerPayFast (row : Fin 6) (rs : Vector (Lower.NativeKernel.Q × Lower.NativeKernel.Q) 17) : ℚ :=
  ∑ i : Fin 17, (rows row).weight i * NativeBridge.toRat (rs[i.val]'i.isLt).2

private theorem ownerChkFast_sound {vN : Lower.NativeKernel.Bounds}
    (hV : NativeIntervalBridge.ValidB vN)
    (hok : ownerChkAux vN (ownerRowsFast vN) 17 = true) :
    fixedCheck (NativeIntervalBridge.toBounds vN) = true := by
  have hall := ownerChkAux_spec vN (ownerRowsFast vN) 17 le_rfl hok
  unfold fixedCheck
  rw [decide_eq_true_eq]
  intro i
  have hi := hall i i.isLt
  have hqr : 0 < (qRadii[i.val]'i.isLt).den := by
    rw [qRadii_get i]; exact NativeBridge.ofRat_den_pos _
  have hq_eq : NativeBridge.toRat (qRadii[i.val]'i.isLt) = radii i := by
    rw [qRadii_get i, NativeBridge.toRat_ofRat]
  have hval := NativeIntervalBridge.angleRow_valid hV hqr
  have hrow := NativeIntervalBridge.angleRow_eq hV hqr
  rw [hq_eq] at hrow
  have hrs : (ownerRowsFast vN)[i.val]'i.isLt = Lower.NativeKernel.Trig.angleRow vN (qRadii[i.val]'i.isLt) := by
    dsimp only [ownerRowsFast]; exact Vector.getElem_ofFn i.isLt
  dsimp only at hi
  rw [hrs] at hi
  have hchk := NativeIntervalBridge.angleRowCheck_eq hval.1 hval.2 hV hqr
  rw [hi, hq_eq, hrow.1, hrow.2] at hchk
  have hcost : (costRows (NativeIntervalBridge.toBounds vN)).get i =
      DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (NativeIntervalBridge.toBounds vN) (radii i) := by
    dsimp only [costRows, Vector.get]; exact Vector.getElem_ofFn i.isLt
  rw [hcost]
  cases hrow_eq : DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (NativeIntervalBridge.toBounds vN) (radii i) with
  | mk cs up =>
    rw [hrow_eq] at hchk
    exact hchk.symm

private theorem ownerPayFast_eq {vN : Lower.NativeKernel.Bounds}
    (hV : NativeIntervalBridge.ValidB vN) (row : Fin 6) :
    ownerPayFast row (ownerRowsFast vN) = fixedPay (rows row) (NativeIntervalBridge.toBounds vN) := by
  unfold ownerPayFast fixedPay
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine congrArg ((rows row).weight i * ·) ?_
  have hqr : 0 < (qRadii[i.val]'i.isLt).den := by
    rw [qRadii_get i]; exact NativeBridge.ofRat_den_pos _
  have hq_eq : NativeBridge.toRat (qRadii[i.val]'i.isLt) = radii i := by
    rw [qRadii_get i, NativeBridge.toRat_ofRat]
  have hrow := NativeIntervalBridge.angleRow_eq hV hqr
  dsimp only at hrow
  rw [hq_eq] at hrow
  have hrs : (ownerRowsFast vN)[i.val]'i.isLt = Lower.NativeKernel.Trig.angleRow vN (qRadii[i.val]'i.isLt) := by
    dsimp only [ownerRowsFast]; exact Vector.getElem_ofFn i.isLt
  have hcost : (costRows (NativeIntervalBridge.toBounds vN)).get i =
      DiskCovering.N29.Lower.Classification.TenInnerRadial.angleRow (NativeIntervalBridge.toBounds vN) (radii i) := by
    dsimp only [costRows, Vector.get]; exact Vector.getElem_ofFn i.isLt
  rw [hrs, hcost]
  exact hrow.2

@[no_expose] private def clearPaid (rs : Vector (Lower.NativeKernel.Q × Lower.NativeKernel.Q) 17) : Nat → Nat → Nat
  | 0, rem => rem
  | n + 1, rem =>
    let rem' := clearPaid rs n rem
    if hn : n < 6 then
      if ((rem' &&& (1 <<< n)) != 0) && decide (ownerPayFast ⟨n, hn⟩ rs ≤ (rows ⟨n, hn⟩).outer)
      then rem' ^^^ (1 <<< n)
      else rem'
    else rem'

private theorem clearPaid_sound (rs : Vector (Lower.NativeKernel.Q × Lower.NativeKernel.Q) 17) :
    ∀ m ≤ 6, ∀ rem : Nat, ∀ row : Fin 6,
      (rem &&& (1 <<< row.val)) ≠ 0 →
      (clearPaid rs m rem &&& (1 <<< row.val)) ≠ 0 ∨
        (row.val < m ∧ ownerPayFast row rs ≤ (rows row).outer) := by
  intro m hm rem row hrem
  induction m with
  | zero => exact Or.inl hrem
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hm) with hrem' | hpaid
    · unfold clearPaid
      have hk : k < 6 := hm
      simp only [hk, ↓reduceDIte]
      split_ifs with hc
      · obtain ⟨hbit, hle⟩ := Bool.and_eq_true_iff.mp hc
        by_cases heq : row.val = k
        · have hfeq : (⟨k, hk⟩ : Fin 6) = row := Fin.ext heq.symm
          have hle' := of_decide_eq_true hle
          rw [hfeq] at hle'
          exact Or.inr ⟨by omega, hle'⟩
        · have hdisj : (1 <<< k) &&& (1 <<< row.val) = 0 := by
            fin_cases row <;> interval_cases k <;> (first | exact absurd rfl heq | decide)
          have hkeep : (clearPaid rs k rem ^^^ (1 <<< k)) &&& (1 <<< row.val) =
              clearPaid rs k rem &&& (1 <<< row.val) := by
            rw [Nat.and_xor_distrib_right, hdisj, Nat.xor_zero]
          rw [hkeep]
          exact Or.inl hrem'
      · exact Or.inl hrem'
    · exact Or.inr ⟨Nat.lt_succ_of_lt hpaid.1, hpaid.2⟩

@[no_expose] private def ownerRunFast (k rem : Nat) (vN : Lower.NativeKernel.Bounds) : Bool :=
  if rem == 0 then true
  else
    let rs := ownerRowsFast vN
    let rem' := if ownerChkAux vN rs 17 then clearPaid rs 6 rem else rem
    if rem' == 0 then true
    else match k with
      | 0 => false
      | k + 1 => ownerRunFast k rem' vN.leftHalf && ownerRunFast k rem' vN.rightHalf

private theorem ownerRunFast_sound (k : Nat) :
    ∀ (rem : Nat) (vN : Lower.NativeKernel.Bounds),
      NativeIntervalBridge.ValidB vN →
      ownerRunFast k rem vN = true →
      ∀ row : Fin 6, (rem &&& (1 <<< row.val)) ≠ 0 →
        ownerRun (rows row) (NativeIntervalBridge.toBounds vN) k = true := by
  induction k with
  | zero =>
    intro rem vN hV hok row hbit
    unfold ownerRunFast at hok
    by_cases hrem0 : (rem == 0) = true
    · have hz : rem = 0 := beq_iff_eq.mp hrem0
      subst hz; exact absurd (Nat.zero_and (1 <<< row.val)) hbit
    · have hremF : (rem == 0) = false := Bool.eq_false_iff.mpr hrem0
      rw [ite_eq_right hrem0] at hok
      dsimp only at hok
      by_cases hchk : ownerChkAux vN (ownerRowsFast vN) 17 = true
      · rw [ite_eq_left hchk] at hok
        by_cases hrem'0 : (clearPaid (ownerRowsFast vN) 6 rem == 0) = true
        · have hz : clearPaid (ownerRowsFast vN) 6 rem = 0 := beq_iff_eq.mp hrem'0
          rcases clearPaid_sound (ownerRowsFast vN) 6 le_rfl rem row hbit with hnz | hpaid
          · rw [hz] at hnz; exact absurd (Nat.zero_and (1 <<< row.val)) hnz
          · unfold ownerRun
            have hfc := ownerChkFast_sound hV hchk
            have hfp := ownerPayFast_eq hV row
            exact Bool.and_eq_true_iff.mpr ⟨hfc, decide_eq_true (hfp ▸ hpaid.2)⟩
        · rw [ite_eq_right hrem'0] at hok
          exact absurd hok Bool.false_ne_true
      · rw [ite_eq_right hchk] at hok
        rw [ite_eq_right (by simp [hremF])] at hok
        exact absurd hok Bool.false_ne_true
  | succ k ih =>
    intro rem vN hV hok row hbit
    unfold ownerRunFast at hok
    by_cases hrem0 : (rem == 0) = true
    · have hz : rem = 0 := beq_iff_eq.mp hrem0
      subst hz; exact absurd (Nat.zero_and (1 <<< row.val)) hbit
    · rw [ite_eq_right hrem0] at hok
      dsimp only at hok
      by_cases hchk : ownerChkAux vN (ownerRowsFast vN) 17 = true
      · rw [ite_eq_left hchk] at hok
        set rem' := clearPaid (ownerRowsFast vN) 6 rem
        have hpaid_or := clearPaid_sound (ownerRowsFast vN) 6 le_rfl rem row hbit
        by_cases hrem'0 : (rem' == 0) = true
        · have hz : rem' = 0 := beq_iff_eq.mp hrem'0
          rcases hpaid_or with hnz | hpaid
          · change (rem' &&& (1 <<< row.val)) ≠ 0 at hnz
            rw [hz] at hnz; exact absurd (Nat.zero_and (1 <<< row.val)) hnz
          · unfold ownerRun
            have hfc := ownerChkFast_sound hV hchk
            have hfp := ownerPayFast_eq hV row
            exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr ⟨hfc, decide_eq_true (hfp ▸ hpaid.2)⟩))
        · rw [ite_eq_right hrem'0] at hok
          obtain ⟨hkL, hkR⟩ := Bool.and_eq_true_iff.mp hok
          rcases hpaid_or with hstill | hpaid
          · unfold ownerRun
            have hL := ih rem' vN.leftHalf (NativeIntervalBridge.leftHalf_valid hV) hkL row hstill
            have hR := ih rem' vN.rightHalf (NativeIntervalBridge.rightHalf_valid hV) hkR row hstill
            rw [NativeIntervalBridge.toBounds_leftHalf hV] at hL
            rw [NativeIntervalBridge.toBounds_rightHalf hV] at hR
            exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨hL, hR⟩))
          · unfold ownerRun
            have hfc := ownerChkFast_sound hV hchk
            have hfp := ownerPayFast_eq hV row
            exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr ⟨hfc, decide_eq_true (hfp ▸ hpaid.2)⟩))
      · rw [ite_eq_right hchk] at hok
        have hremF : (rem == 0) = false := Bool.eq_false_iff.mpr hrem0
        rw [ite_eq_right (by simp [hremF])] at hok
        obtain ⟨hkL, hkR⟩ := Bool.and_eq_true_iff.mp hok
        unfold ownerRun
        have hL := ih rem vN.leftHalf (NativeIntervalBridge.leftHalf_valid hV) hkL row hbit
        have hR := ih rem vN.rightHalf (NativeIntervalBridge.rightHalf_valid hV) hkR row hbit
        rw [NativeIntervalBridge.toBounds_leftHalf hV] at hL
        rw [NativeIntervalBridge.toBounds_rightHalf hV] at hR
        exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨hL, hR⟩))

private abbrev KeyB := Int × Nat × Int × Nat
@[inline] private def keyOfB (B : Bounds) : KeyB := (B.lo.num, B.lo.den, B.hi.num, B.hi.den)
private abbrev MemA := Std.HashMap KeyB AxisAff

private def MemAOk (m : MemA) : Prop :=
  ∀ k ax, m[k]? = some ax → ∀ B, keyOfB B = k → ax = mkAxisAff B

private theorem keyOfB_inj {A B : Bounds} (h : keyOfB A = keyOfB B) : A = B := by
  cases A with | mk alo ahi => cases B with | mk blo bhi =>
  simp only [keyOfB, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4⟩
  have hlo : alo = blo := by
    rw [← alo.num_div_den, ← blo.num_div_den, h1, h2]
  have hhi : ahi = bhi := by
    rw [← ahi.num_div_den, ← bhi.num_div_den, h3, h4]
  rw [hlo, hhi]

@[no_expose] private def getAff (B : Bounds) (mem : MemA) : AxisAff × MemA :=
  let k := keyOfB B
  match mem[k]? with
  | some ax => (ax, mem)
  | none =>
    let ax := mkAxisAff B
    (ax, mem.insert k ax)

private theorem getAff_spec (B : Bounds) {mem : MemA} (hm : MemAOk mem) :
    (getAff B mem).1 = mkAxisAff B ∧ MemAOk (getAff B mem).2 := by
  dsimp only [getAff]
  cases h : mem[keyOfB B]? with
  | some ax => exact ⟨hm _ _ h B rfl, hm⟩
  | none =>
    refine ⟨rfl, ?_⟩
    intro k ax hk B' hB'
    rw [Std.HashMap.getElem?_insert] at hk
    split at hk
    · rename_i heq
      have hkey : keyOfB B = k := beq_iff_eq.mp heq
      cases keyOfB_inj (hkey.trans hB'.symm)
      cases hk; rfl
    · exact hm k ax hk B' hB'

@[no_expose] private def runAff (mask : Nat) (l r sym : Bool) (S T V : Bounds)
    (axS axT axV : AxisAff) (mem : MemA) : Nat → Bool × MemA
  | 0 =>
    if (sym && decide (T.hi < S.lo)) || empty (l && r) S T V || qAffAccept mask l r axS axT axV
    then (true, mem) else (false, mem)
  | k + 1 =>
    if (sym && decide (T.hi < S.lo)) || empty (l && r) S T V || qAffAccept mask l r axS axT axV
    then (true, mem)
    else if max (T.hi - T.lo) (V.hi - V.lo) ≤ S.hi - S.lo then
      let sL := leftHalf S; let (axSL, mem1) := getAff sL mem
      let (bL, mem2) := runAff mask l r sym sL T V axSL axT axV mem1 k
      if !bL then (false, mem2)
      else
        let sR := rightHalf S; let (axSR, mem3) := getAff sR mem2
        runAff mask l r sym sR T V axSR axT axV mem3 k
    else if V.hi - V.lo ≤ T.hi - T.lo then
      let tL := leftHalf T; let (axTL, mem1) := getAff tL mem
      let (bL, mem2) := runAff mask l r sym S tL V axS axTL axV mem1 k
      if !bL then (false, mem2)
      else
        let tR := rightHalf T; let (axTR, mem3) := getAff tR mem2
        runAff mask l r sym S tR V axS axTR axV mem3 k
    else
      let vL := leftHalf V; let (axVL, mem1) := getAff vL mem
      let (bL, mem2) := runAff mask l r sym S T vL axS axT axVL mem1 k
      if !bL then (false, mem2)
      else
        let vR := rightHalf V; let (axVR, mem3) := getAff vR mem2
        runAff mask l r sym S T vR axS axT axVR mem3 k

private theorem runAff_leaf_sound (mask : Nat) (l r sym : Bool) {S T V : Bounds}
    {axS axT axV : AxisAff} (haxS : axS = mkAxisAff S) (haxT : axT = mkAxisAff T) (haxV : axV = mkAxisAff V)
    (hlf : ((sym && decide (T.hi < S.lo)) || empty (l && r) S T V || qAffAccept mask l r axS axT axV) = true)
    (row : Fin 6) (hbit : (mask &&& (1 <<< row.val)) ≠ 0) :
    ((sym && decide (T.hi < S.lo)) || empty (l && r) S T V || edgeLeaf (rows row) l r S T V) = true := by
  rcases Bool.or_eq_true_iff.mp hlf with h1 | hq
  · exact Bool.or_eq_true_iff.mpr (Or.inl h1)
  · rw [haxS, haxT, haxV] at hq
    have ha := qAffAccept_to_acceptAff row hbit hq
    rw [edgeLeaf, priceRow_rows row]
    exact Bool.or_eq_true_iff.mpr (Or.inr ha)

private theorem runAff_sound (mask : Nat) (l r sym : Bool) (k : ℕ) :
    ∀ (S T V : Bounds) (axS axT axV : AxisAff) (mem : MemA),
      MemAOk mem → axS = mkAxisAff S → axT = mkAxisAff T → axV = mkAxisAff V →
      MemAOk (runAff mask l r sym S T V axS axT axV mem k).2 ∧
      ((runAff mask l r sym S T V axS axT axV mem k).1 = true →
        ∀ row : Fin 6, (mask &&& (1 <<< row.val)) ≠ 0 →
          edgeRunCore sym (rows row) l r S T V k = true) := by
  induction k with
  | zero =>
    intro S T V axS axT axV mem hmem haxS haxT haxV
    unfold runAff
    by_cases hlf : ((sym && decide (T.hi < S.lo)) || empty (l && r) S T V || qAffAccept mask l r axS axT axV) = true
    · rw [ite_eq_left hlf]
      refine ⟨hmem, fun _ row hbit => ?_⟩
      exact runAff_leaf_sound mask l r sym haxS haxT haxV hlf row hbit
    · rw [ite_eq_right hlf]
      exact ⟨hmem, fun hf => absurd hf Bool.false_ne_true⟩
  | succ k ih =>
    intro S T V axS axT axV mem hmem haxS haxT haxV
    unfold runAff
    by_cases hlf : ((sym && decide (T.hi < S.lo)) || empty (l && r) S T V || qAffAccept mask l r axS axT axV) = true
    · rw [ite_eq_left hlf]
      refine ⟨hmem, fun _ row hbit => ?_⟩
      unfold edgeRunCore
      exact Bool.or_eq_true_iff.mpr (Or.inl (runAff_leaf_sound mask l r sym haxS haxT haxV hlf row hbit))
    · rw [ite_eq_right hlf]
      by_cases hS : max (T.hi - T.lo) (V.hi - V.lo) ≤ S.hi - S.lo
      · rw [ite_eq_left hS]
        dsimp only
        have gSL := getAff_spec (leftHalf S) hmem
        have ihL := ih (leftHalf S) T V (getAff (leftHalf S) mem).1 axT axV (getAff (leftHalf S) mem).2
          gSL.2 gSL.1 haxT haxV
        set resL := runAff mask l r sym (leftHalf S) T V (getAff (leftHalf S) mem).1 axT axV (getAff (leftHalf S) mem).2 k
        by_cases hbL : resL.1 = true
        · have hbLF : (!resL.1) = false := by simp [hbL]
          rw [ite_eq_right (by simp [hbLF])]
          have gSR := getAff_spec (rightHalf S) ihL.1
          have ihR := ih (rightHalf S) T V (getAff (rightHalf S) resL.2).1 axT axV (getAff (rightHalf S) resL.2).2
            gSR.2 gSR.1 haxT haxV
          refine ⟨ihR.1, fun hbR row hbit => ?_⟩
          unfold edgeRunCore
          rw [ite_eq_left hS]
          exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨ihL.2 hbL row hbit, ihR.2 hbR row hbit⟩))
        · have hbLT : (!resL.1) = true := by
            cases hrv : resL.1 with
            | false => rfl
            | true => exact absurd hrv hbL
          rw [ite_eq_left (by simp [hbLT])]
          exact ⟨ihL.1, fun hf => absurd hf Bool.false_ne_true⟩
      · rw [ite_eq_right hS]
        by_cases hT : V.hi - V.lo ≤ T.hi - T.lo
        · rw [ite_eq_left hT]
          dsimp only
          have gTL := getAff_spec (leftHalf T) hmem
          have ihL := ih S (leftHalf T) V axS (getAff (leftHalf T) mem).1 axV (getAff (leftHalf T) mem).2
            gTL.2 haxS gTL.1 haxV
          set resL := runAff mask l r sym S (leftHalf T) V axS (getAff (leftHalf T) mem).1 axV (getAff (leftHalf T) mem).2 k
          by_cases hbL : resL.1 = true
          · have hbLF : (!resL.1) = false := by simp [hbL]
            rw [ite_eq_right (by simp [hbLF])]
            have gTR := getAff_spec (rightHalf T) ihL.1
            have ihR := ih S (rightHalf T) V axS (getAff (rightHalf T) resL.2).1 axV (getAff (rightHalf T) resL.2).2
              gTR.2 haxS gTR.1 haxV
            refine ⟨ihR.1, fun hbR row hbit => ?_⟩
            unfold edgeRunCore
            rw [ite_eq_right hS, ite_eq_left hT]
            exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨ihL.2 hbL row hbit, ihR.2 hbR row hbit⟩))
          · have hbLT : (!resL.1) = true := by
              cases hrv : resL.1 with
              | false => rfl
              | true => exact absurd hrv hbL
            rw [ite_eq_left (by simp [hbLT])]
            exact ⟨ihL.1, fun hf => absurd hf Bool.false_ne_true⟩
        · rw [ite_eq_right hT]
          dsimp only
          have gVL := getAff_spec (leftHalf V) hmem
          have ihL := ih S T (leftHalf V) axS axT (getAff (leftHalf V) mem).1 (getAff (leftHalf V) mem).2
            gVL.2 haxS haxT gVL.1
          set resL := runAff mask l r sym S T (leftHalf V) axS axT (getAff (leftHalf V) mem).1 (getAff (leftHalf V) mem).2 k
          by_cases hbL : resL.1 = true
          · have hbLF : (!resL.1) = false := by simp [hbL]
            rw [ite_eq_right (by simp [hbLF])]
            have gVR := getAff_spec (rightHalf V) ihL.1
            have ihR := ih S T (rightHalf V) axS axT (getAff (rightHalf V) resL.2).1 (getAff (rightHalf V) resL.2).2
              gVR.2 haxS haxT gVR.1
            refine ⟨ihR.1, fun hbR row hbit => ?_⟩
            unfold edgeRunCore
            rw [ite_eq_right hS, ite_eq_right hT]
            exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨ihL.2 hbL row hbit, ihR.2 hbR row hbit⟩))
          · have hbLT : (!resL.1) = true := by
              cases hrv : resL.1 with
              | false => rfl
              | true => exact absurd hrv hbL
            rw [ite_eq_left (by simp [hbLT])]
            exact ⟨ihL.1, fun hf => absurd hf Bool.false_ne_true⟩

@[no_expose] private def runStageFF : Bool × MemA :=
  let (axFF, mem1) := getAff (endRange false) (∅ : MemA)
  let (axV, mem2) := getAff ownerRange mem1
  runAff 11 false false true (endRange false) (endRange false) ownerRange axFF axFF axV mem2 66

@[no_expose] private def runStageTF (mem : MemA) : Bool × MemA :=
  let (axTF, mem1) := getAff (endRange true) mem
  let (axFF, mem2) := getAff (endRange false) mem1
  let (axV, mem3) := getAff ownerRange mem2
  runAff 63 true false false (endRange true) (endRange false) ownerRange axTF axFF axV mem3 66

@[no_expose] private def runStageTT (mem : MemA) : Bool × MemA :=
  let (axTF, mem1) := getAff (endRange true) mem
  let (axV, mem2) := getAff ownerRange mem1
  runAff 63 true true true (endRange true) (endRange true) ownerRange axTF axTF axV mem2 66

private theorem runStageFF_sound :
    MemAOk runStageFF.2 ∧
    (runStageFF.1 = true → ∀ row : Fin 6, (11 &&& (1 <<< row.val)) ≠ 0 →
      edgeRunCore true (rows row) false false (endRange false) (endRange false) ownerRange 66 = true) := by
  have hm0 : MemAOk (∅ : MemA) := by intro k v hk; simp at hk
  have gFF := getAff_spec (endRange false) hm0
  have gV := getAff_spec ownerRange gFF.2
  exact runAff_sound 11 false false true 66 (endRange false) (endRange false) ownerRange
    _ _ _ _ gV.2 gFF.1 gFF.1 gV.1

private theorem runStageTF_sound {mem : MemA} (hm : MemAOk mem) :
    MemAOk (runStageTF mem).2 ∧
    ((runStageTF mem).1 = true → ∀ row : Fin 6, (63 &&& (1 <<< row.val)) ≠ 0 →
      edgeRunCore false (rows row) true false (endRange true) (endRange false) ownerRange 66 = true) := by
  have gTF := getAff_spec (endRange true) hm
  have gFF := getAff_spec (endRange false) gTF.2
  have gV := getAff_spec ownerRange gFF.2
  exact runAff_sound 63 true false false 66 (endRange true) (endRange false) ownerRange
    _ _ _ _ gV.2 gTF.1 gFF.1 gV.1

private theorem runStageTT_sound {mem : MemA} (hm : MemAOk mem) :
    MemAOk (runStageTT mem).2 ∧
    ((runStageTT mem).1 = true → ∀ row : Fin 6, (63 &&& (1 <<< row.val)) ≠ 0 →
      edgeRunCore true (rows row) true true (endRange true) (endRange true) ownerRange 66 = true) := by
  have gTF := getAff_spec (endRange true) hm
  have gV := getAff_spec ownerRange gTF.2
  exact runAff_sound 63 true true true 66 (endRange true) (endRange true) ownerRange
    _ _ _ _ gV.2 gTF.1 gTF.1 gV.1

private theorem if_not_false_and {c r : Bool}
    (h : (if (!c) = true then false else r) = true) : c = true ∧ r = true := by
  cases c <;> simp_all

@[no_expose] private def allRowsRunStages : Bool :=
  let rFF := runStageFF
  if !rFF.1 then false
  else
    let rTF := runStageTF rFF.2
    if !rTF.1 then false
    else (runStageTT rTF.2).1

@[no_expose] def allRowsFast : Bool :=
  ownerRunFast 32 63 (NativeIntervalBridge.ofBounds ownerRange) && allRowsRunStages

private theorem ff_mask_needed (row : Fin 6) (h : needed (rows row) false false = true) :
    (11 &&& (1 <<< row.val)) ≠ 0 := by
  obtain ⟨⟨k0, h0⟩, ⟨k1, h1⟩, ⟨k2, h2⟩, ⟨k3, h3⟩, ⟨k4, h4⟩, ⟨k5, h5⟩⟩ := rows_kh
  fin_cases row
  · decide
  · decide
  · simp [needed, k2, h2] at h
  · decide
  · simp [needed, k4, h4] at h
  · simp [needed, k5, h5] at h

theorem allRowsFast_sound (h : allRowsFast = true) : allRows = true := by
  unfold allRowsFast at h
  obtain ⟨hov, hstages⟩ := Bool.and_eq_true_iff.mp h
  unfold allRowsRunStages at hstages
  dsimp only at hstages
  obtain ⟨hbFF, hrest⟩ := if_not_false_and hstages
  obtain ⟨hbTF, hbTT⟩ := if_not_false_and hrest
  have hFF := runStageFF_sound
  have hTF := runStageTF_sound hFF.1
  have hTT := runStageTT_sound hTF.1
  have hOwn := ownerRunFast_sound 32 63 (NativeIntervalBridge.ofBounds ownerRange)
    (NativeIntervalBridge.ofBounds_valid ownerRange) hov
  rw [NativeIntervalBridge.toBounds_ofBounds] at hOwn
  unfold allRows rowCheck
  rw [decide_eq_true_eq]
  intro row
  refine Bool.and_eq_true_iff.mpr ⟨hOwn row (by fin_cases row <;> decide), ?_⟩
  rw [decide_eq_true_eq]
  intro l r hneed
  have h63 : (63 &&& (1 <<< row.val)) ≠ 0 := by fin_cases row <;> decide
  unfold edgeRun
  cases l <;> cases r
  · rw [ite_eq_right (by decide), ite_eq_left (by simp [sameBounds_refl])]
    exact hFF.2 hbFF row (ff_mask_needed row hneed)
  · rw [ite_eq_left (by decide)]
    exact hTF.2 hbTF row h63
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hTF.2 hbTF row h63
  · rw [ite_eq_right (by decide), ite_eq_left (by simp [sameBounds_refl])]
    exact hTT.2 hbTT row h63

noncomputable section
private theorem empty_false {S T V : Bounds} {s t v δ : ℝ} {b : Bool} (H : Scalar s t v δ b)
    (hs : Contains S s) (ht : Contains T t) (hv : Contains V v) (pair : min s t≤351/100) :
    empty b S T V≠true := by
  intro h
  rcases of_decide_eq_true h with wrong|out|inside|⟨vl,gap⟩
  · have low : 351/100<min (S.lo:ℝ) T.lo := by
      have b : ((351/100 : ℚ) : ℝ) < ((min S.lo T.lo : ℚ) : ℝ) := Rat.cast_lt.mpr wrong
      push_cast at b
      exact b
    exact (not_lt_of_ge ((min_le_min hs.1 ht.1).trans pair)) low
  · obtain ⟨p,z,o,w,lp,lz,lo,_,pr,zr,orr,_⟩ := H.witnesses
    have G := outer_contains (lp.symm ▸ hs) (lz.symm ▸ ht) (lo.symm ▸ hv) pr zr orr
    exact (not_lt_of_ge (show (outerW S T V).lo≤(outerW S T V).hi by exact_mod_cast G.1.trans G.2)) out
  · obtain ⟨yes,fail⟩ := inside
    obtain ⟨p,z,o,w,lp,lz,_,_,_,_,_,inn⟩ := H.witnesses
    obtain ⟨_,wi,_,wp,pr,zr⟩ := inn yes
    have G := inner_contains (lp.symm ▸ hs) (lz.symm ▸ ht) wp pr zr
    exact (not_lt_of_ge (show (innerW S T).lo≤(innerW S T).hi by exact_mod_cast G.1.trans G.2)) fail
  · have vlo : 7/20+2≤(V.lo:ℝ) := by
      have b : ((7/20+2 : ℚ) : ℝ) ≤ (V.lo : ℝ) := Rat.cast_le.mpr vl
      push_cast at b
      exact b
    have eng := (windowInputs H hs ht hv vlo).2.2
    have z : (available b S T V:ℝ)<0 := by exact_mod_cast gap
    unfold available at z; push_cast at z
    nlinarith only [eng,z,mul_nonneg (mul_nonneg (show 0≤s by linarith [H.low.1]) (show 0≤t by linarith [H.low.2]))
      (sub_nonneg.mpr (Real.cos_le_one δ))]

private theorem scalar_symm {s t v δ : ℝ} {both : Bool} (H : Scalar s t v δ both) :
    Scalar t s v δ both := by
  refine ⟨⟨H.low.2, H.low.1⟩, H.rim, H.step, ?_⟩
  obtain ⟨p, z, o, wo, lp, lz, lo, dpz, sp, sz, so, hboth⟩ := H.witnesses
  refine ⟨z, p, o, wo, lz, lp, lo, ?_, sz, sp, so, ?_⟩
  · have hcomm : dot z p = dot p z := by dsimp [dot]; ring
    rw [hcomm, dpz]; ring
  · intro hb
    obtain ⟨hsq, wi, h1, h2, hp, hz⟩ := hboth hb
    exact ⟨by rw [sqDist_swap]; exact hsq, wi, h1, h2, hz, hp⟩

private theorem kind_symm (l r : Bool) : kind r l = kind l r := by
  cases l <;> cases r <;> rfl

private theorem charge_symm (p : Prices) (l r : Bool) (s t v δ : ℝ) (j : Fin 3) :
    charge p r l t s v δ j = charge p l r s t v δ j := by
  unfold charge
  rw [add_comm (markedMass p (r = true) t) (markedMass p (l = true) s), mul_comm t s]

private theorem edgeRunCore_false_sound {row : Fin 6} {l r : Bool} {s t v δ : ℝ}
    (H : Scalar s t v δ (l && r)) (pair : min s t ≤ 351 / 100) {S T V : Bounds} {k : ℕ}
    (ok : edgeRunCore false (rows row) l r S T V k = true)
    (hs : Contains S s) (ht : Contains T t) (hv : Contains V v) (j : Fin 3) :
    charge (rows row) l r s t v δ j ≤ ((rows row).limit (kind l r) : ℝ) := by
  have leaf {A B C : Bounds}
      (h : ((false && decide (B.hi < A.lo)) || empty (l && r) A B C || edgeLeaf (rows row) l r A B C) = true)
      (ax : Contains A s) (bx : Contains B t) (cx : Contains C v) :
      charge (rows row) l r s t v δ j ≤ ((rows row).limit (kind l r) : ℝ) := by
    simp only [Bool.false_and, Bool.false_or] at h
    rcases Bool.or_eq_true_iff.mp h with z | u
    · exact (empty_false H ax bx cx pair z).elim
    · rw [edgeLeaf, priceRow_rows row] at u
      exact acceptAff_sound row l r H ax bx cx u j
  induction k generalizing S T V with
  | zero => exact leaf ok hs ht hv
  | succ k ih =>
    unfold edgeRunCore at ok
    rcases Bool.or_eq_true_iff.mp ok with h | h
    · exact leaf h hs ht hv
    · split at h
      · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
        rcases midpoint_cases hs with u | u
        · exact ih a u ht hv
        · exact ih b u ht hv
      · split at h
        · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
          rcases midpoint_cases ht with u | u
          · exact ih a hs u hv
          · exact ih b hs u hv
        · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
          rcases midpoint_cases hv with u | u
          · exact ih a hs ht u
          · exact ih b hs ht u

private theorem edgeRunCore_true_sound {row : Fin 6} {l r : Bool} {s t v δ : ℝ}
    (H : Scalar s t v δ (l && r)) (pair : min s t ≤ 351 / 100) {S T V : Bounds} {k : ℕ}
    (ok : edgeRunCore true (rows row) l r S T V k = true)
    (hs : Contains S s) (ht : Contains T t) (hv : Contains V v) (hst : s ≤ t) (j : Fin 3) :
    charge (rows row) l r s t v δ j ≤ ((rows row).limit (kind l r) : ℝ) := by
  have leaf {A B C : Bounds}
      (h : ((true && decide (B.hi < A.lo)) || empty (l && r) A B C || edgeLeaf (rows row) l r A B C) = true)
      (ax : Contains A s) (bx : Contains B t) (cx : Contains C v) :
      charge (rows row) l r s t v δ j ≤ ((rows row).limit (kind l r) : ℝ) := by
    rcases Bool.or_eq_true_iff.mp h with h1 | u
    · rcases Bool.or_eq_true_iff.mp h1 with hsym | z
      · simp only [Bool.true_and] at hsym
        have hle : (A.lo : ℝ) ≤ (B.hi : ℝ) := ax.1.trans (hst.trans bx.2)
        have hltR : (B.hi : ℝ) < (A.lo : ℝ) := Rat.cast_lt.mpr (of_decide_eq_true hsym)
        exact absurd hltR (not_lt_of_ge hle)
      · exact (empty_false H ax bx cx pair z).elim
    · rw [edgeLeaf, priceRow_rows row] at u
      exact acceptAff_sound row l r H ax bx cx u j
  induction k generalizing S T V with
  | zero => exact leaf ok hs ht hv
  | succ k ih =>
    unfold edgeRunCore at ok
    rcases Bool.or_eq_true_iff.mp ok with h | h
    · exact leaf h hs ht hv
    · split at h
      · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
        rcases midpoint_cases hs with u | u
        · exact ih a u ht hv
        · exact ih b u ht hv
      · split at h
        · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
          rcases midpoint_cases ht with u | u
          · exact ih a hs u hv
          · exact ih b hs u hv
        · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
          rcases midpoint_cases hv with u | u
          · exact ih a hs ht u
          · exact ih b hs ht u

theorem run_sound {row : Fin 6} {l r : Bool} {s t v δ : ℝ} (H : Scalar s t v δ (l && r))
    (pair : min s t≤351/100) {S T V : Bounds} {k : ℕ} (ok : edgeRun (rows row) l r S T V k=true)
    (hs : Contains S s) (ht : Contains T t) (hv : Contains V v) (j : Fin 3) :
    charge (rows row) l r s t v δ j≤((rows row).limit (kind l r):ℝ) := by
  unfold edgeRun at ok
  by_cases hft : (!l && r) = true
  · rw [ite_eq_left hft] at ok
    cases l <;> cases r
    · exact absurd hft (by decide)
    · have h1 := edgeRunCore_false_sound (row := row) (l := true) (r := false) (scalar_symm H)
        (by simpa [min_comm] using pair) ok ht hs hv j
      rwa [kind_symm, charge_symm] at h1
    · exact absurd hft (by decide)
    · exact absurd hft (by decide)
  · rw [ite_eq_right hft] at ok
    by_cases hsym : (l == r && sameBounds S T) = true
    · rw [ite_eq_left hsym] at ok
      obtain ⟨hlr, hst⟩ := Bool.and_eq_true_iff.mp hsym
      have hlr' : l = r := beq_iff_eq.mp hlr
      have hst' : S = T := sameBounds_eq hst
      subst hlr' hst'
      rcases le_total s t with hle | hle
      · exact edgeRunCore_true_sound H pair ok hs ht hv hle j
      · have h1 := edgeRunCore_true_sound (scalar_symm H) (by simpa [min_comm] using pair) ok ht hs hv hle j
        rwa [charge_symm] at h1
    · rw [ite_eq_right hsym] at ok
      exact edgeRunCore_false_sound H pair ok hs ht hv j

theorem owner_sound {row : Fin 6} {V : Bounds} {k : ℕ} (ok : ownerRun (rows row) V k=true)
    {v : ℝ} (hv : Contains V v) : mass (rows row) v≤((rows row).outer:ℝ) := by
  have leaf {A : Bounds} (h : (fixedCheck A && decide (fixedPay (rows row) A≤(rows row).outer))=true)
      (ax : Contains A v) : mass (rows row) v≤((rows row).outer:ℝ) := by
    obtain ⟨rows,cap⟩ := Bool.and_eq_true_iff.mp h
    exact (fixed_sound rows ax).trans (by exact_mod_cast (of_decide_eq_true cap))
  induction k generalizing V with
  | zero => exact leaf ok hv
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ok with h|h
    · exact leaf h hv
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      rcases midpoint_cases hv with u|u
      · exact ih a u
      · exact ih b u

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
