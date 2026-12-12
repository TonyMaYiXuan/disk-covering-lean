module

public import DiskCovering.N29.Lower.B18.BlendInput
public import DiskCovering.N29.Lower.B18.BlendRow
public import DiskCovering.N29.Lower.Classification.NativeBridge
public import Mathlib.Data.Fin.Tuple.Sort
meta import DiskCovering.N29.Lower.B18.BlendInput
meta import DiskCovering.N29.Lower.B18.BlendRow
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Bank
open Geometry.Basic (length vsmul)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.Energy Energy.Graph Energy.Simplex.QuarticSimplex
open scoped BigOperators

abbrev Table (α : Type) := Vector (Vector (Vector (Vector (Vector α 9) 9) 9) 9) 9
def tabulate {α : Type} (f : (Fin 5→Fin 9)→α) : Table α :=
  Vector.ofFn (fun a => Vector.ofFn (fun b => Vector.ofFn (fun c => Vector.ofFn (fun d =>
    Vector.ofFn (fun e => f ![a,b,c,d,e])))))
def lookup {α : Type} (T : Table α) (t : Fin 5→Fin 9) := (((((T.get (t 0)).get (t 1)).get (t 2)).get (t 3)).get (t 4))

theorem at_tabulate {α : Type} (f : (Fin 5→Fin 9)→α) (t : Fin 5→Fin 9) : lookup (tabulate f) t=f t := by
  have e : ![t 0,t 1,t 2,t 3,t 4]=t := by funext i; fin_cases i <;> rfl
  simpa only [lookup,tabulate,vector_at] using congrArg f e

def source (i : Fin 9) : Row := actual.get i
def gramRadius (i : Fin 9) := let r := source i; gramCheck r (eliminate r) && prices r
def makeSamples (i : Fin 9) := let r := source i; samples r (eliminate r)
def pointTicks (i : Fin 9) (t : Fin 5→Fin 9) := rowTicks (source i) (makeSamples i) t
def pureCheck (i : Fin 9) := gramRadius i && decide (1≤pointTicks i (fun _ => i))
def sourceChecks (check : Fin 9→Bool) : Bool := decide (∀ i : Fin 9,check i=true)
def allSources : Bool := sourceChecks gramRadius

def coefficientCheck (cache : Vector (Table ℤ) 9) : Bool :=
  decide (∀ t : Fin 6→Fin 9,(6:ℤ)≤∑ h,lookup (cache.get (t h)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t h))

def allCoefficients : Bool :=
  coefficientCheck (Vector.ofFn (fun i : Fin 9 =>
    let r := source i
    let co := samples r (eliminate r)
    tabulate (rowTicks r co)))

private def polarMaskBits (p : Fin 36) : Nat :=
  (List.finRange 9).foldl (fun m i => if DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p i then m ||| (1 <<< i.val) else m) 0

private theorem polarMaskBits_test : ∀ (p : Fin 36) (i : Fin 9),
    ((polarMaskBits p &&& (1 <<< i.val)) != 0) = DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p i := by native_decide

private def blendRowEntries (r : Row) : Array (Nat × Int × Int × Int × Int × Int × Int) :=
  let co := samples r (eliminate r)
  Array.ofFn fun p : Fin 36 =>
    let v := co.get p
    (polarMaskBits p, v.get 0, v.get 1, v.get 2, v.get 3, v.get 4, v.get 5)

private def blendBaseS (r : Row) : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (((∑ i, κ r i * gapCap) - ceiling r) * (scale : ℚ))

private def blendKScaled (r : Row) : Array Lower.NativeKernel.Q :=
  Array.ofFn fun u : Fin 9 =>
    Lower.Classification.NativeBridge.ofRat (((surplusApprox + eps) / 5 * κ r u) * (scale : ℚ))

section
attribute [local irreducible] actual source eliminateFor samples

private theorem count_five_eq (b0 b1 b2 b3 b4 : Bool) :
    count ![b0, b1, b2, b3, b4] =
      ⟨(if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
        (if b3 then 1 else 0) + (if b4 then 1 else 0),
        by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide⟩ := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private theorem select6_eq_get_count (v : Vector ℤ 6) (b0 b1 b2 b3 b4 : Bool) :
    (let c := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
              (if b3 then 1 else 0) + (if b4 then 1 else 0)
     if c == 0 then v.get 0 else if c == 1 then v.get 1 else if c == 2 then v.get 2
     else if c == 3 then v.get 3 else if c == 4 then v.get 4 else v.get 5) =
    v.get (count ![b0, b1, b2, b3, b4]) := by
  rw [count_five_eq]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private theorem evalBlendRow5_eq (i a0 a1 a2 a3 a4 : Fin 9) :
    Lower.NativeKernel.Simplex.evalBlendRow5
      (blendRowEntries (source i)) (blendBaseS (source i)) (blendKScaled (source i))
      a0.val a1.val a2.val a3.val a4.val =
    pointTicks i ![a0, a1, a2, a3, a4] := by
  open Lower.Classification.NativeBridge in
  unfold Lower.NativeKernel.Simplex.evalBlendRow5 pointTicks rowTicks makeSamples
  dsimp only
  have hkd : ∀ u : Fin 9, (blendKScaled (source i)).getD u.val Lower.NativeKernel.Q.zero =
      ofRat (((surplusApprox + eps) / 5 * κ (source i) u) * (scale : ℚ)) := by
    intro u
    simp only [blendKScaled, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, u.isLt, dite_true,
      Option.getD_some]
  have hcorr : Lower.NativeKernel.Q.floor (Lower.NativeKernel.Q.sub
      (blendBaseS (source i))
      (Lower.NativeKernel.Q.add
        (Lower.NativeKernel.Q.add ((blendKScaled (source i)).getD a0.val Lower.NativeKernel.Q.zero)
          ((blendKScaled (source i)).getD a1.val Lower.NativeKernel.Q.zero))
        (Lower.NativeKernel.Q.add ((blendKScaled (source i)).getD a2.val Lower.NativeKernel.Q.zero)
          (Lower.NativeKernel.Q.add ((blendKScaled (source i)).getD a3.val Lower.NativeKernel.Q.zero)
            ((blendKScaled (source i)).getD a4.val Lower.NativeKernel.Q.zero))))) =
      ⌊adjustment (source i) ![a0, a1, a2, a3, a4] * (scale : ℚ)⌋ := by
    dsimp only [blendBaseS]
    rw [hkd a0, hkd a1, hkd a2, hkd a3, hkd a4]
    rw [q_floor_eq (sub_den_pos _ _), toRat_sub (ofRat_den_pos _) (add_den_pos _ _),
        toRat_add (add_den_pos _ _) (add_den_pos _ _),
        toRat_add (ofRat_den_pos _) (ofRat_den_pos _),
        toRat_add (ofRat_den_pos _) (add_den_pos _ _),
        toRat_add (ofRat_den_pos _) (ofRat_den_pos _)]
    simp only [toRat_ofRat, adjustment, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    congr 1; ring
  rw [hcorr]
  rw [array_foldl_add]
  have hsum : (∑ j : Fin (blendRowEntries (source i)).size,
      (fun (x : Nat × Int × Int × Int × Int × Int × Int) =>
        let (mask, t0, t1, t2, t3, t4, t5) := x
        let c := (if (mask &&& (1 <<< a0.val)) != 0 then 1 else 0) +
                 (if (mask &&& (1 <<< a1.val)) != 0 then 1 else 0) +
                 (if (mask &&& (1 <<< a2.val)) != 0 then 1 else 0) +
                 (if (mask &&& (1 <<< a3.val)) != 0 then 1 else 0) +
                 (if (mask &&& (1 <<< a4.val)) != 0 then 1 else 0)
        if c == 0 then t0 else if c == 1 then t1 else if c == 2 then t2
        else if c == 3 then t3 else if c == 4 then t4 else t5)
      (blendRowEntries (source i))[j.val]) =
      ∑ p : Fin 36, chordTicks (samples (source i) (eliminate (source i))) p ![a0, a1, a2, a3, a4] := by
    have hsz : (blendRowEntries (source i)).size = 36 := by simp [blendRowEntries]
    refine Finset.sum_equiv (finCongr hsz) (fun _ => by simp) fun j _ => ?_
    let p : Fin 36 := finCongr hsz j
    have hp : (blendRowEntries (source i))[j.val] =
        (polarMaskBits p, ((samples (source i) (eliminate (source i))).get p).get 0,
         ((samples (source i) (eliminate (source i))).get p).get 1,
         ((samples (source i) (eliminate (source i))).get p).get 2,
         ((samples (source i) (eliminate (source i))).get p).get 3,
         ((samples (source i) (eliminate (source i))).get p).get 4,
         ((samples (source i) (eliminate (source i))).get p).get 5) := by
      simp only [blendRowEntries, Array.getElem_ofFn]; rfl
    have hpeq : (finCongr hsz) j = p := rfl
    conv_rhs => rw [hpeq]
    rw [hp]
    dsimp only
    rw [polarMaskBits_test p a0, polarMaskBits_test p a1, polarMaskBits_test p a2,
        polarMaskBits_test p a3, polarMaskBits_test p a4]
    have hcomp : DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p ∘ ![a0, a1, a2, a3, a4] =
        ![DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p a0, DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p a1, DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p a2, DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p a3, DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p a4] := by
      funext k; fin_cases k <;> rfl
    unfold chordTicks
    rw [hcomp]
    exact select6_eq_get_count _ _ _ _ _ _
  rw [hsum, add_comm]

private theorem sum_delete_perm {α : Type*} [AddCommGroup α] (f : Fin 9 → α)
    (t : Fin 6 → Fin 9) (σ : Equiv.Perm (Fin 6)) (h : Fin 6) :
    ∑ k : Fin 5, f (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete (t ∘ σ) h k) = ∑ k : Fin 5, f (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t (σ h) k) := by
  have h1 : f (t (σ h)) + ∑ k : Fin 5, f (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete (t ∘ σ) h k) = ∑ j : Fin 6, f (t (σ j)) := by
    simpa only [DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete, Function.comp_apply] using (Fin.sum_univ_succAbove (fun j => f (t (σ j))) h).symm
  have h2 : f (t (σ h)) + ∑ k : Fin 5, f (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t (σ h) k) = ∑ j : Fin 6, f (t j) := by
    simpa only [DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete] using (Fin.sum_univ_succAbove (fun j => f (t j)) (σ h)).symm
  have h3 : ∑ j : Fin 6, f (t (σ j)) = ∑ j : Fin 6, f (t j) := Equiv.sum_comp σ (fun j => f (t j))
  have h4 : f (t (σ h)) + ∑ k : Fin 5, f (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete (t ∘ σ) h k) =
      f (t (σ h)) + ∑ k : Fin 5, f (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t (σ h) k) := h1.trans (h3.trans h2.symm)
  exact add_left_cancel h4

private theorem pointTicks_delete_perm (t : Fin 6 → Fin 9) (σ : Equiv.Perm (Fin 6)) (h : Fin 6) :
    pointTicks (t (σ h)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete (t ∘ σ) h) = pointTicks (t (σ h)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t (σ h)) := by
  unfold pointTicks rowTicks
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    unfold chordTicks
    congr 1
    apply Fin.ext
    unfold count
    dsimp only
    rw [Finset.card_filter, Finset.card_filter]
    have hsum := sum_delete_perm (fun i => (if DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p i = true then (1 : ℤ) else 0)) t σ h
    exact_mod_cast hsum
  · unfold adjustment
    rw [sum_delete_perm (fun i => κ (source (t (σ h))) i) t σ h]

private theorem sum_pointTicks_perm (t : Fin 6 → Fin 9) (σ : Equiv.Perm (Fin 6)) :
    ∑ h : Fin 6, pointTicks ((t ∘ σ) h) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete (t ∘ σ) h) =
      ∑ h : Fin 6, pointTicks (t h) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t h) := by
  calc ∑ h : Fin 6, pointTicks (t (σ h)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete (t ∘ σ) h)
      = ∑ h : Fin 6, pointTicks (t (σ h)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t (σ h)) :=
        Finset.sum_congr rfl fun h _ => pointTicks_delete_perm t σ h
    _ = ∑ h : Fin 6, pointTicks (t h) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t h) :=
        Equiv.sum_comp σ (fun h => pointTicks (t h) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t h))

@[no_expose] def allCoefficientsNative : Bool :=
  let allEntries := Array.ofFn fun i : Fin 9 => blendRowEntries (source i)
  let allBaseS := Array.ofFn fun i : Fin 9 => blendBaseS (source i)
  let allKScaled := Array.ofFn fun i : Fin 9 => blendKScaled (source i)
  Lower.NativeKernel.Simplex.checkBlendSexticSym allEntries allBaseS allKScaled

private theorem coefficientCheck_iff (cache : Vector (Table ℤ) 9) :
    coefficientCheck cache = true ↔
      ∀ t : Fin 6 → Fin 9, (6 : ℤ) ≤ ∑ h, lookup (cache.get (t h)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t h) := by
  unfold coefficientCheck
  rw [decide_eq_true_eq]

private theorem checkBlendSexticSym_iff
    (allEntries : Array (Array (Nat × Int × Int × Int × Int × Int × Int)))
    (allBaseS : Array Lower.NativeKernel.Q)
    (allKScaled : Array (Array Lower.NativeKernel.Q)) :
    Lower.NativeKernel.Simplex.checkBlendSexticSym allEntries allBaseS allKScaled = true ↔
      ∀ u0, 0 ≤ u0 → u0 < 9 →
      ∀ u1, u0 ≤ u1 → u1 < u0 + (9 - u0) →
      ∀ u2, u1 ≤ u2 → u2 < u1 + (9 - u1) →
      ∀ u3, u2 ≤ u3 → u3 < u2 + (9 - u2) →
      ∀ u4, u3 ≤ u4 → u4 < u3 + (9 - u3) →
      ∀ u5, u4 ≤ u5 → u5 < u4 + (9 - u4) →
        (6 : ℤ) ≤
          Lower.NativeKernel.Simplex.evalBlendRow5
            (allEntries.getD u0 #[]) (allBaseS.getD u0 Lower.NativeKernel.Q.zero)
            (allKScaled.getD u0 #[]) u1 u2 u3 u4 u5 +
          Lower.NativeKernel.Simplex.evalBlendRow5
            (allEntries.getD u1 #[]) (allBaseS.getD u1 Lower.NativeKernel.Q.zero)
            (allKScaled.getD u1 #[]) u0 u2 u3 u4 u5 +
          Lower.NativeKernel.Simplex.evalBlendRow5
            (allEntries.getD u2 #[]) (allBaseS.getD u2 Lower.NativeKernel.Q.zero)
            (allKScaled.getD u2 #[]) u0 u1 u3 u4 u5 +
          Lower.NativeKernel.Simplex.evalBlendRow5
            (allEntries.getD u3 #[]) (allBaseS.getD u3 Lower.NativeKernel.Q.zero)
            (allKScaled.getD u3 #[]) u0 u1 u2 u4 u5 +
          Lower.NativeKernel.Simplex.evalBlendRow5
            (allEntries.getD u4 #[]) (allBaseS.getD u4 Lower.NativeKernel.Q.zero)
            (allKScaled.getD u4 #[]) u0 u1 u2 u3 u5 +
          Lower.NativeKernel.Simplex.evalBlendRow5
            (allEntries.getD u5 #[]) (allBaseS.getD u5 Lower.NativeKernel.Q.zero)
            (allKScaled.getD u5 #[]) u0 u1 u2 u3 u4 := by
  unfold Lower.NativeKernel.Simplex.checkBlendSexticSym
  simp only [Lower.Classification.NativeBridge.allRangeFrom_eq_true, decide_eq_true_eq, Nat.zero_add]

@[csimp] theorem allCoefficients_eq_native : allCoefficients = allCoefficientsNative := by
  apply Bool.eq_iff_iff.mpr
  have hL : allCoefficients = true ↔
      ∀ t : Fin 6 → Fin 9, (6 : ℤ) ≤ ∑ h, pointTicks (t h) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t h) := by
    rw [show allCoefficients = coefficientCheck (Vector.ofFn (fun i : Fin 9 =>
      let r := source i; let co := samples r (eliminate r); tabulate (rowTicks r co))) from rfl,
      coefficientCheck_iff]
    refine forall_congr' fun t => ?_
    have hsum : (∑ h, lookup ((Vector.ofFn (fun i : Fin 9 =>
        let r := source i; let co := samples r (eliminate r); tabulate (rowTicks r co))).get (t h)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t h)) =
        ∑ h, pointTicks (t h) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t h) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [vector_at, at_tabulate, pointTicks, makeSamples]
    rw [hsum]
  rw [hL, show allCoefficientsNative = Lower.NativeKernel.Simplex.checkBlendSexticSym
      (Array.ofFn fun i : Fin 9 => blendRowEntries (source i))
      (Array.ofFn fun i : Fin 9 => blendBaseS (source i))
      (Array.ofFn fun i : Fin 9 => blendKScaled (source i)) from rfl,
    checkBlendSexticSym_iff]
  have hgetE : ∀ u : Fin 9,
      (Array.ofFn fun i : Fin 9 => blendRowEntries (source i)).getD u.val #[] = blendRowEntries (source u) := by
    intro u; simp [Array.getD_eq_getD_getElem?, u.isLt]
  have hgetB : ∀ u : Fin 9,
      (Array.ofFn fun i : Fin 9 => blendBaseS (source i)).getD u.val Lower.NativeKernel.Q.zero = blendBaseS (source u) := by
    intro u; simp [Array.getD_eq_getD_getElem?, u.isLt]
  have hgetK : ∀ u : Fin 9,
      (Array.ofFn fun i : Fin 9 => blendKScaled (source i)).getD u.val #[] = blendKScaled (source u) := by
    intro u; simp [Array.getD_eq_getD_getElem?, u.isLt]
  have h6 : ∀ u0 u1 u2 u3 u4 u5 : Fin 9,
      pointTicks u0 ![u1, u2, u3, u4, u5] + pointTicks u1 ![u0, u2, u3, u4, u5] +
      pointTicks u2 ![u0, u1, u3, u4, u5] + pointTicks u3 ![u0, u1, u2, u4, u5] +
      pointTicks u4 ![u0, u1, u2, u3, u5] + pointTicks u5 ![u0, u1, u2, u3, u4] =
      ∑ h : Fin 6, pointTicks (![u0, u1, u2, u3, u4, u5] h) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete ![u0, u1, u2, u3, u4, u5] h) := by
    intro u0 u1 u2 u3 u4 u5
    rw [Fin.sum_univ_six]
    have d0 : DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete ![u0, u1, u2, u3, u4, u5] 0 = ![u1, u2, u3, u4, u5] := by funext k; fin_cases k <;> rfl
    have d1 : DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete ![u0, u1, u2, u3, u4, u5] 1 = ![u0, u2, u3, u4, u5] := by funext k; fin_cases k <;> rfl
    have d2 : DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete ![u0, u1, u2, u3, u4, u5] 2 = ![u0, u1, u3, u4, u5] := by funext k; fin_cases k <;> rfl
    have d3 : DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete ![u0, u1, u2, u3, u4, u5] 3 = ![u0, u1, u2, u4, u5] := by funext k; fin_cases k <;> rfl
    have d4 : DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete ![u0, u1, u2, u3, u4, u5] 4 = ![u0, u1, u2, u3, u5] := by funext k; fin_cases k <;> rfl
    have d5 : DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete ![u0, u1, u2, u3, u4, u5] 5 = ![u0, u1, u2, u3, u4] := by funext k; fin_cases k <;> rfl
    rw [d0, d1, d2, d3, d4, d5]; rfl
  constructor
  · intro hall u0 _ hu0 u1 h01 hu1 u2 h12 hu2 u3 h23 hu3 u4 h34 hu4 u5 h45 hu5
    let f0 : Fin 9 := ⟨u0, by omega⟩; let f1 : Fin 9 := ⟨u1, by omega⟩
    let f2 : Fin 9 := ⟨u2, by omega⟩; let f3 : Fin 9 := ⟨u3, by omega⟩
    let f4 : Fin 9 := ⟨u4, by omega⟩; let f5 : Fin 9 := ⟨u5, by omega⟩
    change 6 ≤
      Lower.NativeKernel.Simplex.evalBlendRow5 _ _ _ f1.val f2.val f3.val f4.val f5.val +
      Lower.NativeKernel.Simplex.evalBlendRow5 _ _ _ f0.val f2.val f3.val f4.val f5.val +
      Lower.NativeKernel.Simplex.evalBlendRow5 _ _ _ f0.val f1.val f3.val f4.val f5.val +
      Lower.NativeKernel.Simplex.evalBlendRow5 _ _ _ f0.val f1.val f2.val f4.val f5.val +
      Lower.NativeKernel.Simplex.evalBlendRow5 _ _ _ f0.val f1.val f2.val f3.val f5.val +
      Lower.NativeKernel.Simplex.evalBlendRow5 _ _ _ f0.val f1.val f2.val f3.val f4.val
    rw [hgetE f0, hgetB f0, hgetK f0, hgetE f1, hgetB f1, hgetK f1,
        hgetE f2, hgetB f2, hgetK f2, hgetE f3, hgetB f3, hgetK f3,
        hgetE f4, hgetB f4, hgetK f4, hgetE f5, hgetB f5, hgetK f5,
        evalBlendRow5_eq f0, evalBlendRow5_eq f1, evalBlendRow5_eq f2,
        evalBlendRow5_eq f3, evalBlendRow5_eq f4, evalBlendRow5_eq f5, h6]
    exact hall ![f0, f1, f2, f3, f4, f5]
  · intro hall t
    let σ := Tuple.sort t
    let u := t ∘ σ
    have hmono : Monotone u := Tuple.monotone_sort t
    have hle01 : (u 0).val ≤ (u 1).val := hmono (by decide)
    have hle12 : (u 1).val ≤ (u 2).val := hmono (by decide)
    have hle23 : (u 2).val ≤ (u 3).val := hmono (by decide)
    have hle34 : (u 3).val ≤ (u 4).val := hmono (by decide)
    have hle45 : (u 4).val ≤ (u 5).val := hmono (by decide)
    have hrun := hall (u 0).val (Nat.zero_le _) (by omega)
      (u 1).val hle01 (by omega) (u 2).val hle12 (by omega)
      (u 3).val hle23 (by omega) (u 4).val hle34 (by omega)
      (u 5).val hle45 (by omega)
    rw [hgetE (u 0), hgetB (u 0), hgetK (u 0), hgetE (u 1), hgetB (u 1), hgetK (u 1),
        hgetE (u 2), hgetB (u 2), hgetK (u 2), hgetE (u 3), hgetB (u 3), hgetK (u 3),
        hgetE (u 4), hgetB (u 4), hgetK (u 4), hgetE (u 5), hgetB (u 5), hgetK (u 5),
        evalBlendRow5_eq (u 0), evalBlendRow5_eq (u 1), evalBlendRow5_eq (u 2),
        evalBlendRow5_eq (u 3), evalBlendRow5_eq (u 4), evalBlendRow5_eq (u 5), h6] at hrun
    have hu : ![u 0, u 1, u 2, u 3, u 4, u 5] = u := by funext j; fin_cases j <;> rfl
    rw [hu, sum_pointTicks_perm t σ] at hrun
    exact hrun

end

private theorem coefficientCheck_sound (cache : Vector (Table ℤ) 9)
    (ok : coefficientCheck cache = true) (t : Fin 6→Fin 9) :
    (6:ℤ) ≤ ∑ h,lookup (cache.get (t h)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t h) := by
  unfold coefficientCheck at ok
  exact (of_decide_eq_true ok) t

theorem first_check : pureCheck 0=true := by native_decide

noncomputable section
theorem checked_words (h : allCoefficients=true) (t : Fin 6→Fin 9) : (6:ℤ)≤∑ j,pointTicks (t j) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t j) := by
  unfold allCoefficients at h
  have z := coefficientCheck_sound _ h t
  simpa only [vector_at,at_tabulate,pointTicks,makeSamples] using z

private theorem checked_sources (check : Fin 9→Bool)
    (ok : sourceChecks check=true) (i : Fin 9) : check i=true := by
  unfold sourceChecks at ok
  exact (of_decide_eq_true ok) i

attribute [local irreducible] source eliminateFor gramFor prices samples gramRadius

theorem full_sound {n : ℕ} (hS : allSources=true) (hC : allCoefficients=true)
    (d : Fin n→Point) (o : Fin 9→Fin n) (nr : ∀ i,o i≠o (finRotate 9 i))
    (w : Fin 9→Point) (z : Node→Point)
    (wind : (∑ i,turn w i)=2*Real.pi) (hw : ∀ i,0<length (w i))
    (lim : ∀ i,|turn w i|≤(capAt o i:ℝ)) (out : ∀ i,z (outer i)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (w i))
    (rangeW : ∀ i,radial (d (o i))-1≤radial (w i) ∧ radial (w i)≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (raw : ∀ e : Fin 60,sqDist (z (centers e).1) (z (centers e).2)≤rodCap d o e)
    (range : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (foot : Real.pi-9*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i))))
    (stepCap : ∀ i,|turn w i|≤step (radial (d (o i)))+step (radial (d (o (finRotate 9 i))))) : False := by
  let x := coordinate o w
  let F (i : Fin 9) (t : Fin 5→Fin 9) : ℝ := (pointTicks i t:ℝ)/(scale:ℝ)
  obtain ⟨_,hx,one,_⟩ := simplex o w wind lim
  apply DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.impossible x hx one F (1/(scale:ℝ)) (by norm_num [scale])
  · intro t
    have h : (6:ℝ)≤∑ j,(pointTicks (t j) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t j):ℝ) := by exact_mod_cast checked_words hC t
    unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.elevate
    change 1/(scale:ℝ)≤(∑ h,(pointTicks (t h) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.delete t h):ℝ)/(scale:ℝ))/6
    rw [←Finset.sum_div]
    calc
      1/(scale:ℝ)=(6/(scale:ℝ))/6 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)) (by norm_num)
  · intro i
    unfold allSources at hS
    have verified : gramRadius i=true := checked_sources gramRadius hS i
    unfold gramRadius at verified
    dsimp only at verified
    obtain ⟨g,p⟩ := Bool.and_eq_true_iff.mp verified
    exact row_bound (source i) (eliminate (source i)) g p d o nr w z wind hw lim out rangeW raw range foot stepCap

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Bank
