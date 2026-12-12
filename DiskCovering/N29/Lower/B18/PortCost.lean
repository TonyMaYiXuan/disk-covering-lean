module

public import DiskCovering.N29.Lower.B18.PortMultiplicity
public import DiskCovering.N29.Lower.B18.PortQuartic
public import DiskCovering.N29.Lower.B18.BlendPrice
public import DiskCovering.N29.Lower.Classification.NativeBridge
public import Mathlib.Data.Fin.Tuple.Sort
meta import DiskCovering.N29.Lower.B18.PortQuartic
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.B18.PortMultiplicity
meta import DiskCovering.N29.Lower.B18.BlendPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow Exact.Interval
open scoped BigOperators
abbrev R := Blend.Bank.Row
def localCap (B : Finset (Fin 9)) (i : Fin 9) : ℚ := if i∈B then 578/1000 else gapCap
def cap (B : Finset (Fin 9)) (p : Fin 36) : ℚ := ∑ i∈mask p,localCap B i
def rad (B : Finset (Fin 9)) : ℚ := ((∑ i,localCap B i)-6283185/1000000)/2
def amt (r : R) (B : Finset (Fin 9)) : ℚ := fixedCost (Blend.Bank.weight r)+
  (∑ i,Blend.Bank.ownerCap r i)-Blend.Bank.angleWeight r*(3141592/1000000-((9+B.card:ℕ):ℚ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap)
def correction (r : R) (B : Finset (Fin 9)) (t : Fin 4→Fin 9) : ℚ :=
  (∑ i,Blend.Bank.κ r i*localCap B i)-(2*rad B+eps)/4*(∑ h,Blend.Bank.κ r (t h))-amt r B
def blank (_r : R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank :=
  ⟨rad B,cap B,(fun p => 2*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q^2*Blend.Bank.conductance E p),fun _ => Vector.replicate 5 0,fun _ => Vector.replicate 5 0,-10000000000000⟩
def sample (A : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank) (p : Fin 36) (k : Fin 5) : ℤ :=
  ⌊(1-DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi A p (fun j => decide (j.val<k.val))-
    Energy.Analytic.QuarticCosineInterval.errorUpper (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox A p) (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox A p) A.radius-eps)*10000000⌋
def filled (r : R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank :=
  let base := blank r B E
  let sc := Vector.ofFn (fun p => Vector.ofFn (fun k => sample base p k))
  let en := Vector.ofFn (fun p => Vector.ofFn (fun k => ⌊base.amp p*((sc.get p).get k:ℚ)⌋))
  {base with scalarTicks:=sc.get,energyTicks:=en.get}
def grid (r : R) (B : Finset (Fin 9)) := decide (∀ i,Blend.Bank.runWith r i
  (Blend.Bank.angleWeight r/(multiplicity B i:ℚ)) ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q⟩ 28=true)
def verifiedFor (es : Fin 60→Node×Node) (r : R) (B : Finset (Fin 9)) : Bool :=
  let E := Blend.Bank.eliminateFor es r
  let A := filled r B E
  ((Blend.Bank.gramFor es r E && grid r B) && decide (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Checks A)) &&
    decide ((∀ i,Blend.Bank.a r i=DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ∧ Blend.Bank.b r i=0) ∧
      ∀ t : Fin 4→Fin 9,(1:ℤ)≤(∑ p,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p t)+⌊correction r B t*10000000⌋)

private def maskBits9 (p : Fin 36) : Nat :=
  (List.finRange 9).foldl (fun m i => if DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.flags p i then m ||| (1 <<< i.val) else m) 0

private theorem maskBits9_test : ∀ (p : Fin 36) (i : Fin 9),
    ((maskBits9 p &&& (1 <<< i.val)) != 0) = DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.flags p i := by native_decide

@[no_expose] def quarticEntries (A : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank) : Array (Nat × Int × Int × Int × Int × Int) :=
  Array.ofFn fun p : Fin 36 =>
    let v := A.energyTicks p
    (maskBits9 p, v.get 0, v.get 1, v.get 2, v.get 3, v.get 4)

private theorem count4_eq (b0 b1 b2 b3 : Bool) :
    DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.count ![b0, b1, b2, b3] =
      ⟨(if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0),
        by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide⟩ := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem select5_eq_get_count4 (v : Vector ℤ 5) (b0 b1 b2 b3 : Bool) :
    (let c := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)
     if c == 0 then v.get 0 else if c == 1 then v.get 1 else if c == 2 then v.get 2
     else if c == 3 then v.get 3 else v.get 4) =
    v.get (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.count ![b0, b1, b2, b3]) := by
  rw [count4_eq]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem checkPortQuarticSym_iff (A : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank) (m : Nat) (hm : m ≤ 9)
    (baseRat : ℚ) (kRat : Fin 9 → ℚ) :
    Lower.NativeKernel.Simplex.checkPortQuarticSym m (quarticEntries A)
      (Lower.Classification.NativeBridge.ofRat (baseRat * 10000000))
      (Array.ofFn fun u : Fin 9 => Lower.Classification.NativeBridge.ofRat (kRat u * 10000000)) = true ↔
    ∀ t : Fin 4 → Fin 9, (∀ j, (t j).val < m) →
      (1 : ℤ) ≤ (∑ p, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p t) +
        ⌊(baseRat - ∑ h : Fin 4, kRat (t h)) * 10000000⌋ := by
  open Lower.Classification.NativeBridge in
  unfold Lower.NativeKernel.Simplex.checkPortQuarticSym
  simp only [allRangeFrom_eq_true, decide_eq_true_eq]
  have hkd : ∀ u : Fin 9,
      (Array.ofFn fun u : Fin 9 => ofRat (kRat u * 10000000)).getD u.val Lower.NativeKernel.Q.zero =
      ofRat (kRat u * 10000000) := by
    intro u; simp [Array.getD_eq_getD_getElem?, u.isLt]
  have heval : ∀ u0 u1 u2 u3 : Fin 9,
      let kArr := Array.ofFn fun u : Fin 9 => ofRat (kRat u * 10000000)
      let corr := Lower.NativeKernel.Q.floor
        (Lower.NativeKernel.Q.sub (ofRat (baseRat * 10000000))
          (Lower.NativeKernel.Q.add
            (Lower.NativeKernel.Q.add
              (Lower.NativeKernel.Q.add (kArr.getD u0.val Lower.NativeKernel.Q.zero)
                (kArr.getD u1.val Lower.NativeKernel.Q.zero))
              (kArr.getD u2.val Lower.NativeKernel.Q.zero))
            (kArr.getD u3.val Lower.NativeKernel.Q.zero)))
      (quarticEntries A).foldl (fun s (mask, t0, t1, t2, t3, t4) =>
        let c := (if (mask &&& (1 <<< u0.val)) != 0 then 1 else 0) +
                 (if (mask &&& (1 <<< u1.val)) != 0 then 1 else 0) +
                 (if (mask &&& (1 <<< u2.val)) != 0 then 1 else 0) +
                 (if (mask &&& (1 <<< u3.val)) != 0 then 1 else 0)
        s + (if c == 0 then t0 else if c == 1 then t1 else if c == 2 then t2
             else if c == 3 then t3 else t4)) corr =
      (∑ p, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p ![u0, u1, u2, u3]) +
        ⌊(baseRat - ∑ h : Fin 4, kRat (![u0, u1, u2, u3] h)) * 10000000⌋ := by
    intro u0 u1 u2 u3
    dsimp only
    have hcorr : Lower.NativeKernel.Q.floor
        (Lower.NativeKernel.Q.sub (ofRat (baseRat * 10000000))
          (Lower.NativeKernel.Q.add
            (Lower.NativeKernel.Q.add
              (Lower.NativeKernel.Q.add
                ((Array.ofFn fun u : Fin 9 => ofRat (kRat u * 10000000)).getD u0.val Lower.NativeKernel.Q.zero)
                ((Array.ofFn fun u : Fin 9 => ofRat (kRat u * 10000000)).getD u1.val Lower.NativeKernel.Q.zero))
              ((Array.ofFn fun u : Fin 9 => ofRat (kRat u * 10000000)).getD u2.val Lower.NativeKernel.Q.zero))
            ((Array.ofFn fun u : Fin 9 => ofRat (kRat u * 10000000)).getD u3.val Lower.NativeKernel.Q.zero))) =
        ⌊(baseRat - ∑ h : Fin 4, kRat (![u0, u1, u2, u3] h)) * 10000000⌋ := by
      rw [hkd u0, hkd u1, hkd u2, hkd u3,
          q_floor_eq (sub_den_pos _ _), toRat_sub (ofRat_den_pos _) (add_den_pos _ _),
          toRat_add (add_den_pos _ _) (ofRat_den_pos _),
          toRat_add (add_den_pos _ _) (ofRat_den_pos _),
          toRat_add (ofRat_den_pos _) (ofRat_den_pos _),
          toRat_ofRat, toRat_ofRat, toRat_ofRat, toRat_ofRat, toRat_ofRat]
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      congr 1; ring
    rw [hcorr, array_foldl_add]
    have hsum : (∑ j : Fin (quarticEntries A).size,
        (fun (x : Nat × Int × Int × Int × Int × Int) =>
          let (mask, t0, t1, t2, t3, t4) := x
          let c := (if (mask &&& (1 <<< u0.val)) != 0 then 1 else 0) +
                   (if (mask &&& (1 <<< u1.val)) != 0 then 1 else 0) +
                   (if (mask &&& (1 <<< u2.val)) != 0 then 1 else 0) +
                   (if (mask &&& (1 <<< u3.val)) != 0 then 1 else 0)
          if c == 0 then t0 else if c == 1 then t1 else if c == 2 then t2
          else if c == 3 then t3 else t4)
        (quarticEntries A)[j.val]) =
        ∑ p : Fin 36, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p ![u0, u1, u2, u3] := by
      have hsz : (quarticEntries A).size = 36 := by simp [quarticEntries]
      refine Finset.sum_equiv (finCongr hsz) (fun _ => by simp) fun j _ => ?_
      let p : Fin 36 := finCongr hsz j
      have hp : (quarticEntries A)[j.val] =
          (maskBits9 p, (A.energyTicks p).get 0, (A.energyTicks p).get 1,
           (A.energyTicks p).get 2, (A.energyTicks p).get 3, (A.energyTicks p).get 4) := by
        simp only [quarticEntries, Array.getElem_ofFn]; rfl
      have hpeq : (finCongr hsz) j = p := rfl
      conv_rhs => rw [hpeq]
      rw [hp]; dsimp only
      rw [maskBits9_test p u0, maskBits9_test p u1, maskBits9_test p u2, maskBits9_test p u3]
      have hcomp : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.flags p ∘ ![u0, u1, u2, u3] =
          ![DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.flags p u0, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.flags p u1, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.flags p u2, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.flags p u3] := by
        funext k; fin_cases k <;> rfl
      unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry
      rw [hcomp]
      exact select5_eq_get_count4 _ _ _ _ _
    rw [hsum, Int.add_comm]
  constructor
  · intro hall t ht
    let σ := Tuple.sort t
    let u := t ∘ σ
    have hmono : Monotone u := Tuple.monotone_sort t
    have hu0 : (u 0).val < m := ht (σ 0)
    have hu1 : (u 1).val < m := ht (σ 1)
    have hu2 : (u 2).val < m := ht (σ 2)
    have hu3 : (u 3).val < m := ht (σ 3)
    have hrun := hall (u 0).val (Nat.zero_le _) (by omega)
      (u 1).val (hmono (by decide)) (by omega)
      (u 2).val (hmono (by decide)) (by omega)
      (u 3).val (hmono (by decide)) (by omega)
    rw [heval (u 0) (u 1) (u 2) (u 3)] at hrun
    have hu : ![u 0, u 1, u 2, u 3] = u := by funext j; fin_cases j <;> rfl
    rw [hu] at hrun
    have hsumE : ∑ p, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p u = ∑ p, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p t := by
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry; congr 1; apply Fin.ext
      unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.count
      dsimp only
      rw [Finset.card_filter, Finset.card_filter]
      exact Equiv.sum_comp σ (fun j => if DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.flags p (t j) = true then 1 else 0)
    have hsumK : ∑ h : Fin 4, kRat (u h) = ∑ h : Fin 4, kRat (t h) :=
      Equiv.sum_comp σ (fun h => kRat (t h))
    rw [hsumE, hsumK] at hrun
    exact hrun
  · intro hall u0 _ hu0 u1 h01 hu1 u2 h12 hu2 u3 h23 hu3
    let f0 : Fin 9 := ⟨u0, by omega⟩; let f1 : Fin 9 := ⟨u1, by omega⟩
    let f2 : Fin 9 := ⟨u2, by omega⟩; let f3 : Fin 9 := ⟨u3, by omega⟩
    have h := hall ![f0, f1, f2, f3] (by intro j; fin_cases j <;> dsimp [f0, f1, f2, f3] <;> omega)
    rw [← heval f0 f1 f2 f3] at h
    exact h

@[no_expose] def filledFast (r : R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank :=
  let base := blank r B E
  let radPow : Vector ℚ 5 := Vector.ofFn fun k : Fin 5 => base.radius ^ k.val / (Nat.choose 4 k.val : ℚ)
  let rows : Vector (Vector ℤ 5 × Vector ℤ 5) 36 := Vector.ofFn fun p : Fin 36 =>
    let cb := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox base p
    let sb := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox base p
    let err := Energy.Analytic.QuarticCosineInterval.errorUpper cb sb base.radius
    let pboxes : Vector Bounds 5 := Vector.ofFn fun k : Fin 5 =>
      Energy.Analytic.QuarticCosineInterval.polynomialBox cb sb base.radius k
    let sc : Vector ℤ 5 := Vector.ofFn fun cnt : Fin 5 =>
      let ph := ∑ k : Fin 5, (scaleBounds (pboxes.get k)
        (radPow.get k * ((Energy.Analytic.QuarticSimplex.integerElementary (fun j => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sign (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.canon4 cnt j)) k : ℤ) : ℚ))).hi
      ⌊(1 - ph - err - eps) * 10000000⌋
    let en : Vector ℤ 5 := Vector.ofFn fun cnt : Fin 5 => ⌊base.amp p * (sc.get cnt : ℚ)⌋
    (sc, en)
  { base with scalarTicks := fun p => (rows.get p).1, energyTicks := fun p => (rows.get p).2 }

@[csimp] theorem filled_eq_fast : filled = filledFast := by
  funext r B E
  unfold filled filledFast
  dsimp only
  have hvec : ∀ {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n), (Vector.ofFn f).get i = f i := by
    intro n α f i
    simp only [Vector.get, Vector.ofFn, Array.getElem_ofFn]
    apply congrArg f; exact Fin.ext rfl
  have hsc : ∀ p : Fin 36, ∀ cnt : Fin 5,
      sample (blank r B E) p cnt =
      ⌊(1 - (∑ k : Fin 5, (scaleBounds ((Vector.ofFn fun k : Fin 5 =>
          Energy.Analytic.QuarticCosineInterval.polynomialBox (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox (blank r B E) p)
            (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox (blank r B E) p) (blank r B E).radius k).get k)
        (((Vector.ofFn fun k : Fin 5 => (blank r B E).radius ^ k.val / (Nat.choose 4 k.val : ℚ)).get k) *
          ((Energy.Analytic.QuarticSimplex.integerElementary (fun j => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sign (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.canon4 cnt j)) k : ℤ) : ℚ))).hi) -
        Energy.Analytic.QuarticCosineInterval.errorUpper (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox (blank r B E) p)
          (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox (blank r B E) p) (blank r B E).radius - eps) * 10000000⌋ := by
    intro p cnt
    have hpolar : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi (blank r B E) p (fun j => decide (j.val < cnt.val)) =
        ∑ k : Fin 5, (scaleBounds ((Vector.ofFn fun k : Fin 5 =>
            Energy.Analytic.QuarticCosineInterval.polynomialBox (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox (blank r B E) p)
              (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox (blank r B E) p) (blank r B E).radius k).get k)
          (((Vector.ofFn fun k : Fin 5 => (blank r B E).radius ^ k.val / (Nat.choose 4 k.val : ℚ)).get k) *
            ((Energy.Analytic.QuarticSimplex.integerElementary (fun j => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sign (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.canon4 cnt j)) k : ℤ) : ℚ))).hi := by
      unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.canon4
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hvec, hvec]
      congr 2; ring
    unfold sample
    rw [hpolar]
  have hmk : ∀ (b : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank) sc1 sc2 en1 en2, sc1 = sc2 → en1 = en2 →
      ({ b with scalarTicks := sc1, energyTicks := en1 } : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank) =
      { b with scalarTicks := sc2, energyTicks := en2 } := by
    rintro b sc1 sc2 en1 en2 rfl rfl; rfl
  apply hmk
  · funext p
    rw [hvec, hvec]
    apply Vector.ext; intro i hi
    simp only [Vector.getElem_ofFn]
    exact hsc p ⟨i, hi⟩
  · funext p
    rw [hvec, hvec]
    apply Vector.ext; intro i hi
    simp only [Vector.getElem_ofFn, hvec]
    rw [hsc p ⟨i, hi⟩]
    simp only [hvec]

@[no_expose] def verifiedWithElim (r : R) (B : Finset (Fin 9))
    (E : Blend.Bank.Elimination) (gramOk : Bool) : Bool :=
  if !gramOk then false
  else if !(decide (∀ i, Blend.Bank.a r i = DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ∧ Blend.Bank.b r i = 0)) then false
  else if !(grid r B) then false
  else
    let A := filled r B E
    if !(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool A) then false
    else
      let baseRat := (∑ i, Blend.Bank.κ r i * localCap B i) - amt r B
      let kRat : Fin 9 → ℚ := fun u => (2 * rad B + eps) / 4 * Blend.Bank.κ r u
      Lower.NativeKernel.Simplex.checkPortQuarticSym 9 (quarticEntries A)
        (Lower.Classification.NativeBridge.ofRat (baseRat * 10000000))
        (Array.ofFn fun u : Fin 9 => Lower.Classification.NativeBridge.ofRat (kRat u * 10000000))

theorem verifiedWithElim_eq (es : Fin 60 → Node × Node) (r : R) (B : Finset (Fin 9)) :
    verifiedWithElim r B (Blend.Bank.eliminateFor es r) (Blend.Bank.gramFor es r (Blend.Bank.eliminateFor es r)) =
      verifiedFor es r B := by
  apply Bool.eq_iff_iff.mpr
  unfold verifiedWithElim verifiedFor
  dsimp only
  set E := Blend.Bank.eliminateFor es r
  set A := filled r B E
  have hcorr : ∀ t : Fin 4 → Fin 9,
      ((∑ i, Blend.Bank.κ r i * localCap B i) - amt r B -
        ∑ h : Fin 4, (2 * rad B + eps) / 4 * Blend.Bank.κ r (t h)) = correction r B t := by
    intro t; unfold correction; rw [← Finset.mul_sum]; ring
  have hsym := checkPortQuarticSym_iff A 9 (le_refl 9)
    ((∑ i, Blend.Bank.κ r i * localCap B i) - amt r B)
    (fun u => (2 * rad B + eps) / 4 * Blend.Bank.κ r u)
  simp_rw [hcorr] at hsym
  have hlt9 : ∀ t : Fin 4 → Fin 9, ∀ j : Fin 4, (t j).val < 9 := fun t j => (t j).isLt
  have hsym' : Lower.NativeKernel.Simplex.checkPortQuarticSym 9 (quarticEntries A)
      (Lower.Classification.NativeBridge.ofRat (((∑ i, Blend.Bank.κ r i * localCap B i) - amt r B) * 10000000))
      (Array.ofFn fun u : Fin 9 => Lower.Classification.NativeBridge.ofRat (((2 * rad B + eps) / 4 * Blend.Bank.κ r u) * 10000000)) = true ↔
      ∀ t : Fin 4 → Fin 9, (1 : ℤ) ≤ (∑ p, DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p t) + ⌊correction r B t * 10000000⌋ := by
    rw [hsym]; exact ⟨fun h t => h t (hlt9 t), fun h t _ => h t⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hg : Blend.Bank.gramFor es r E = true
  · simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hab : ∀ i, Blend.Bank.a r i = DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ∧ Blend.Bank.b r i = 0
    · have h2 : (!(decide (∀ i, Blend.Bank.a r i = DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ∧ Blend.Bank.b r i = 0))) = false := by simp [hab]
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases hgr : grid r B = true
      · simp only [hgr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
        by_cases hck : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Checks A
        · have h4 : (!DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool A) = false := by
            simp [DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool, hck]
          simp only [h4, Bool.false_eq_true, ↓reduceIte, hck, true_and]
          rw [hsym']
          exact ⟨fun h => ⟨hab, h⟩, fun h => h.2⟩
        · have h4 : (!DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool A) = true := by
            simp [DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool, hck]
          simp only [h4, ↓reduceIte, Bool.false_eq_true, false_iff]
          intro h; exact hck h.1
      · simp only [Bool.not_eq_true] at hgr
        simp only [hgr, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro h; exact h.1.1
    · have h2 : (!(decide (∀ i, Blend.Bank.a r i = DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ∧ Blend.Bank.b r i = 0))) = true := by simp [hab]
      simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro h; exact hab h.2.1
  · simp only [Bool.not_eq_true] at hg
    simp only [hg, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro h; exact h.1.1.1

@[no_expose] def verifiedForFast (es : Fin 60 → Node × Node) (r : R) (B : Finset (Fin 9)) : Bool :=
  let E := Blend.Bank.eliminateFor es r
  verifiedWithElim r B E (Blend.Bank.gramFor es r E)

@[csimp] theorem verifiedFor_eq_fast : verifiedFor = verifiedForFast := by
  funext es r B
  exact (verifiedWithElim_eq es r B).symm

theorem verifiedWithElim_false (r : R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination) :
    verifiedWithElim r B E false = false := by
  unfold verifiedWithElim
  rfl

theorem verifiedWithElim_of_precomp (r : R) (B : Finset (Fin 9)) (E : Blend.Bank.Elimination)
    (hab : ∀ i : Fin 9, Blend.Bank.a r i = DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q ∧ Blend.Bank.b r i = 0)
    (hgrid : grid r B = true)
    (hchk : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool (filled r B E) = true) :
    verifiedWithElim r B E true =
      Lower.NativeKernel.Simplex.checkPortQuarticSym 9
        (quarticEntries (filled r B E))
        (Lower.Classification.NativeBridge.ofRat
          ((∑ i, Blend.Bank.κ r i * localCap B i - amt r B) * 10000000))
        (Array.ofFn fun u => Lower.Classification.NativeBridge.ofRat
          ((2 * rad B + eps) / 4 * Blend.Bank.κ r u * 10000000)) := by
  unfold verifiedWithElim
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true hab, hgrid, hchk]

def addEdgeVec (mat : Vector (Vector ℚ 40) 40) (u v : Node) (w : ℚ) :
    Vector (Vector ℚ 40) 40 :=
  if u = v then mat
  else
    let ru := mat.get u
    let mat1 := mat.set u.val (ru.set v.val (ru.get v + w) v.isLt) u.isLt
    let rv := mat1.get v
    mat1.set v.val (rv.set u.val (rv.get u + w) u.isLt) v.isLt

private theorem vector_get_set {n : ℕ} {α : Type} (v : Vector α n) (i j : Fin n) (x : α) :
    (v.set i.val x i.isLt).get j = if i = j then x else v.get j := by
  change (v.set i.val x i.isLt)[j.val] = if i = j then x else v[j.val]
  rw [Vector.getElem_set i.isLt j.isLt]
  congr 1; exact propext Fin.ext_iff.symm

private theorem addEdgeVec_get (mat : Vector (Vector ℚ 40) 40) (u v i j : Node) (w : ℚ) :
    ((addEdgeVec mat u v w).get i).get j =
      (mat.get i).get j +
        (if u ≠ v then (if u = i ∧ v = j then w else 0) + (if v = i ∧ u = j then w else 0) else 0) := by
  by_cases huv : u = v
  · subst huv; simp [addEdgeVec]
  · simp only [addEdgeVec, huv, ite_false, ne_eq, not_false_eq_true, ite_true]
    rw [vector_get_set]
    by_cases hvi : v = i
    · subst hvi
      have huvi : ¬(u = v) := huv
      rw [ite_eq_left rfl, vector_get_set, vector_get_set, ite_eq_right huvi]
      by_cases huj : u = j
      · subst huj
        have hvj : ¬(u = v) := huv
        rw [ite_eq_left rfl, ite_eq_right (fun h => huvi h.1), ite_eq_left ⟨rfl, rfl⟩]
        ring
      · rw [ite_eq_right huj, ite_eq_right (fun h => huvi h.1), ite_eq_right (fun h => huj h.2)]
        ring
    · rw [ite_eq_right hvi, vector_get_set]
      by_cases hui : u = i
      · subst hui
        rw [ite_eq_left rfl, vector_get_set]
        by_cases hvj : v = j
        · subst hvj
          rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h => hvi h.1)]
          ring
        · rw [ite_eq_right hvj, ite_eq_right (fun h => hvj h.2), ite_eq_right (fun h => hvi h.1)]
          ring
      · rw [ite_eq_right hui, ite_eq_right (fun h => hui h.1), ite_eq_right (fun h => hvi h.1)]
        ring

def buildGraphVec {m : ℕ} (es : Fin m → Node × Node) (w : Fin m → ℚ) : Vector (Vector ℚ 40) 40 :=
  (List.finRange m).foldl (fun acc e => addEdgeVec acc (es e).1 (es e).2 (w e))
    (Vector.replicate 40 (Vector.replicate 40 0))

private theorem foldl_addEdgeVec_get {m : ℕ} (es : Fin m → Node × Node) (w : Fin m → ℚ)
    (l : List (Fin m)) (init : Vector (Vector ℚ 40) 40) (i j : Node) :
    ((l.foldl (fun acc e => addEdgeVec acc (es e).1 (es e).2 (w e)) init).get i).get j =
      (init.get i).get j +
        (l.map fun e => if (es e).1 ≠ (es e).2 then
          (if (es e).1 = i ∧ (es e).2 = j then w e else 0) +
          (if (es e).2 = i ∧ (es e).1 = j then w e else 0) else 0).sum := by
  induction l generalizing init with
  | nil => simp
  | cons e es' ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, addEdgeVec_get]
    ring

theorem buildGraphVec_eq {m : ℕ} (es : Fin m → Node × Node) (w : Fin m → ℚ) (i j : Node) :
    ((buildGraphVec es w).get i).get j = graph es w i j := by
  unfold buildGraphVec graph
  rw [foldl_addEdgeVec_get]
  have hrep : ((Vector.replicate 40 (Vector.replicate 40 (0 : ℚ))).get i).get j = 0 := by
    simp [Vector.get]
  rw [hrep, zero_add, Fin.sum_univ_def]
  congr 1; refine List.map_congr_left fun e _ => ?_
  by_cases h : (es e).1 ≠ (es e).2
  · simp only [h, ne_eq, not_false_eq_true, ite_true]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : (es e).1 = i <;> by_cases h2 : (es e).2 = i <;> simp [h1, h2]
    · by_cases h1 : (es e).1 = i <;> by_cases h2 : (es e).2 = j <;>
        by_cases h3 : (es e).2 = i <;> by_cases h4 : (es e).1 = j <;>
        simp [h1, h2, h3, h4, hij, Ne.symm hij]
  · simp [h]

def laplacianVec (adj : Vector (Vector ℚ 40) 40) : Vector (Vector ℚ 40) 40 :=
  let rowSums := Vector.ofFn fun i : Fin 40 => ∑ k : Fin 40, (adj.get i).get k
  Vector.ofFn fun i : Fin 40 => Vector.ofFn fun j : Fin 40 =>
    (if i = j then rowSums.get i else 0) - (adj.get i).get j

theorem laplacianVec_eq {m : ℕ} (es : Fin m → Node × Node) (w : Fin m → ℚ) (i j : Node) :
    ((laplacianVec (buildGraphVec es w)).get i).get j =
      Energy.Graph.BoundaryGramResponse.laplacian (graph es w) i j := by
  have hv : ∀ {n : ℕ} {α : Type} (f : Fin n → α) (k : Fin n), (Vector.ofFn f).get k = f k := by
    intro n α f k; simp only [Vector.get, Vector.ofFn, Array.getElem_ofFn]; apply congrArg f; exact Fin.ext rfl
  unfold laplacianVec Energy.Graph.BoundaryGramResponse.laplacian
  dsimp only
  rw [hv, hv, hv]
  simp only [buildGraphVec_eq]

@[no_expose] def initialFast (es : Fin 60 → Node × Node) (r : Blend.Bank.Row) :
    Blend.Bank.Elimination :=
  { square := laplacianVec (buildGraphVec es (Blend.Bank.weight r)), gram := { factors := #[] } }

theorem initialFast_eq (es : Fin 60 → Node × Node) (r : Blend.Bank.Row) :
    initialFast es r = Blend.Bank.initialFor es r := by
  have hsq : laplacianVec (buildGraphVec es (Blend.Bank.weight r)) =
      Vector.ofFn fun i => Vector.ofFn fun j =>
        Energy.Graph.BoundaryGramResponse.laplacian (graph es (Blend.Bank.weight r)) i j := by
    apply Vector.ext; intro i hi
    apply Vector.ext; intro j hj
    have hget : ∀ (v : Vector (Vector ℚ 40) 40) (a b : Fin 40),
        (v[a.val])[b.val] = (v.get a).get b := fun _ _ _ => rfl
    have hve : ∀ {n : ℕ} {α : Type} (f : Fin n → α) (i : ℕ) (hi : i < n),
        (Vector.ofFn f)[i] = f ⟨i, hi⟩ := by
      intro n α f i hi; simp
    rw [hget _ ⟨i, hi⟩ ⟨j, hj⟩, hve _ i hi, hve _ j hj]
    exact laplacianVec_eq es (Blend.Bank.weight r) ⟨i, hi⟩ ⟨j, hj⟩
  unfold initialFast Blend.Bank.initialFor
  exact congrArg (fun sq => ({ square := sq, gram := { factors := #[] } } : Blend.Bank.Elimination)) hsq

@[no_expose] def eliminateFast (es : Fin 60 → Node × Node) (r : Blend.Bank.Row) :
    Blend.Bank.Elimination :=
  (List.finRange 31).foldl Blend.Bank.pivot (initialFast es r)

theorem eliminateFast_eq (es : Fin 60 → Node × Node) (r : Blend.Bank.Row) :
    eliminateFast es r = Blend.Bank.eliminateFor es r := by
  unfold eliminateFast Blend.Bank.eliminateFor
  rw [initialFast_eq]

private theorem foldl_q_add_spec (l : List ℕ) (f : ℕ → Lower.NativeKernel.Q)
    (hf : ∀ k ∈ l, 0 < (f k).den) (init : Lower.NativeKernel.Q) (hi : 0 < init.den) :
    let res := l.foldl (fun s k => Lower.NativeKernel.Q.add s (f k)) init
    0 < res.den ∧ Lower.Classification.NativeBridge.toRat res =
      Lower.Classification.NativeBridge.toRat init +
        (l.map fun k => Lower.Classification.NativeBridge.toRat (f k)).sum := by
  induction l generalizing init with
  | nil => simp [hi]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hx := hf x (List.mem_cons_self)
    have hxs : ∀ k ∈ xs, 0 < (f k).den := fun k hk => hf k (List.mem_cons_of_mem _ hk)
    obtain ⟨hd, hr⟩ := ih hxs (Lower.NativeKernel.Q.add init (f x))
      (Lower.Classification.NativeBridge.add_den_pos _ _)
    refine ⟨hd, ?_⟩
    rw [hr, Lower.Classification.NativeBridge.toRat_add hi hx, add_assoc]

private theorem foldl_kernel_spec (l : List Energy.Graph.BoundaryGramResponse.GramRow)
    (hl : ∀ g ∈ l, g.vector.size = 40) (i j : Fin 40)
    (init : Lower.NativeKernel.Q) (hi : 0 < init.den) :
    let fn := fun s (x : Lower.NativeKernel.Q × Array Lower.NativeKernel.Q) =>
      let (w, vec) := x
      let vi := vec.getD i.val Lower.NativeKernel.Q.zero
      let vj := vec.getD j.val Lower.NativeKernel.Q.zero
      if vi.num != 0 && vj.num != 0 then
        Lower.NativeKernel.Q.add s
          (Lower.NativeKernel.Q.mul (Lower.NativeKernel.Q.mul w vi) vj)
      else s
    let mapped := l.map fun g =>
      (Lower.Classification.NativeBridge.ofRat g.weight, g.vector.map Lower.Classification.NativeBridge.ofRat)
    0 < (mapped.foldl fn init).den ∧
    Lower.Classification.NativeBridge.toRat (mapped.foldl fn init) =
      Lower.Classification.NativeBridge.toRat init +
        (l.map fun g => g.weight * g.at i * g.at j).sum := by
  open Lower.Classification.NativeBridge Lower.NativeKernel in
  induction l generalizing init with
  | nil => simp [hi]
  | cons g gs ih =>
    intro fn
    have hg : g.vector.size = 40 := hl g List.mem_cons_self
    have hgs : ∀ g' ∈ gs, g'.vector.size = 40 := fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')
    have hvi : (g.vector.map ofRat).getD i.val Q.zero = ofRat (g.at i) := by
      simp [Energy.Graph.BoundaryGramResponse.GramRow.at, Array.getD_eq_getD_getElem?,
        show i.val < g.vector.size by omega]
    have hvj : (g.vector.map ofRat).getD j.val Q.zero = ofRat (g.at j) := by
      simp [Energy.Graph.BoundaryGramResponse.GramRow.at, Array.getD_eq_getD_getElem?,
        show j.val < g.vector.size by omega]
    have hstep : 0 < (fn init (ofRat g.weight, g.vector.map ofRat)).den ∧
        toRat (fn init (ofRat g.weight, g.vector.map ofRat)) =
          toRat init + g.weight * g.at i * g.at j := by
      dsimp only [fn]
      rw [hvi, hvj]
      by_cases hnz : ((ofRat (g.at i)).num != 0 && (ofRat (g.at j)).num != 0) = true
      · simp only [hnz, ↓reduceIte]
        refine ⟨add_den_pos _ _, ?_⟩
        rw [toRat_add hi (mul_den_pos _ _), toRat_mul (mul_den_pos _ _) (ofRat_den_pos _),
            toRat_mul (ofRat_den_pos _) (ofRat_den_pos _), toRat_ofRat, toRat_ofRat, toRat_ofRat]
      · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hi, ?_⟩
        have hz : g.at i = 0 ∨ g.at j = 0 := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, not_not] at hnz
          by_cases hi0 : (ofRat (g.at i)).num = 0
          · left; rw [← toRat_ofRat (g.at i)]; unfold toRat; simp [hi0]
          · have hj0 : (ofRat (g.at j)).num = 0 := hnz hi0
            right; rw [← toRat_ofRat (g.at j)]; unfold toRat; simp [hj0]
        rcases hz with hz | hz <;> simp [hz]
    obtain ⟨hd, hr⟩ := ih hgs (fn init (ofRat g.weight, g.vector.map ofRat)) hstep.1
    refine ⟨hd, ?_⟩
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    rw [hr, hstep.2, add_assoc]

@[no_expose] def gramCheckFast {m1 m2 : ℕ}
    (es1 : Fin m1 → Node × Node) (w1 : Fin m1 → ℚ)
    (es2 : Fin m2 → Node × Node) (w2 : Fin m2 → ℚ)
    (c : Energy.Graph.BoundaryGramResponse.Certificate) : Bool :=
  if !(c.factors.all fun g => g.vector.size == 40) then false
  else
    let upVec := buildGraphVec es1 w1
    let loVec := buildGraphVec es2 w2
    let up := Array.ofFn fun i : Fin 40 => Array.ofFn fun j : Fin 40 =>
      Lower.Classification.NativeBridge.ofRat ((upVec.get i).get j)
    let lo := Array.ofFn fun i : Fin 40 => Array.ofFn fun j : Fin 40 =>
      Lower.Classification.NativeBridge.ofRat ((loVec.get i).get j)
    let fs := c.factors.map fun g =>
      (Lower.Classification.NativeBridge.ofRat g.weight,
        g.vector.map Lower.Classification.NativeBridge.ofRat)
    Lower.NativeKernel.Matrix.gramCheck 40 up lo fs

private theorem map40_eq : List.range 40 = List.map Fin.val (List.finRange 40) := by decide

section
attribute [local irreducible] Lower.NativeKernel.Q.add
  Lower.NativeKernel.Q.sub Lower.NativeKernel.Q.mul

private theorem gram_rowSum_spec
    (U : Fin 40 → Fin 40 → ℚ)
    (m : Array (Array Lower.NativeKernel.Q))
    (hm : ∀ i j : Fin 40,
      (m.getD i.val #[]).getD j.val Lower.NativeKernel.Q.zero =
        Lower.Classification.NativeBridge.ofRat (U i j))
    (i : Fin 40) :
    let ur := (Array.ofFn fun i : Fin 40 =>
      (List.range 40).foldl
        (fun s k => Lower.NativeKernel.Q.add s
          ((m.getD i.val #[]).getD k Lower.NativeKernel.Q.zero))
        Lower.NativeKernel.Q.zero).getD i.val Lower.NativeKernel.Q.zero
    0 < ur.den ∧ Lower.Classification.NativeBridge.toRat ur = ∑ k : Fin 40, U i k := by
  open Lower.Classification.NativeBridge Lower.NativeKernel in
  dsimp only
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [i.isLt, dite_true, Option.getD_some]
  have hf : ∀ k ∈ List.range 40, 0 < ((m.getD i.val #[]).getD k Q.zero).den := by
    intro k hk
    have hk' : k < 40 := List.mem_range.mp hk
    rw [hm i ⟨k, hk'⟩]; exact ofRat_den_pos _
  obtain ⟨hd, hr⟩ := foldl_q_add_spec (List.range 40)
    (fun k => (m.getD i.val #[]).getD k Q.zero) hf Q.zero (by decide)
  refine ⟨hd, ?_⟩
  rw [hr, toRat_zero, zero_add, map40_eq, List.map_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  change toRat ((m.getD i.val #[]).getD k.val Q.zero) = U i k
  rw [hm i k, toRat_ofRat]

private theorem gram_sym_spec
    (U L : Fin 40 → Fin 40 → ℚ)
    (up lo : Array (Array Lower.NativeKernel.Q))
    (hup : ∀ i j : Fin 40,
      (up.getD i.val #[]).getD j.val Lower.NativeKernel.Q.zero =
        Lower.Classification.NativeBridge.ofRat (U i j))
    (hlo : ∀ i j : Fin 40,
      (lo.getD i.val #[]).getD j.val Lower.NativeKernel.Q.zero =
        Lower.Classification.NativeBridge.ofRat (L i j)) :
    Lower.NativeKernel.Simplex.allRangeFrom 0 40 (fun i =>
      Lower.NativeKernel.Simplex.allRangeFrom 0 40 fun j =>
        Lower.NativeKernel.Q.eq
          ((up.getD i #[]).getD j Lower.NativeKernel.Q.zero)
          ((up.getD j #[]).getD i Lower.NativeKernel.Q.zero) &&
        Lower.NativeKernel.Q.eq
          ((lo.getD i #[]).getD j Lower.NativeKernel.Q.zero)
          ((lo.getD j #[]).getD i Lower.NativeKernel.Q.zero)) = true ↔
      (∀ i j : Fin 40, U i j = U j i) ∧ (∀ i j : Fin 40, L i j = L j i) := by
  open Lower.Classification.NativeBridge Lower.NativeKernel in
  simp only [allRangeFrom_eq_true, Nat.zero_add, Bool.and_eq_true]
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have hij := (h i.val (Nat.zero_le _) i.isLt j.val (Nat.zero_le _) j.isLt).1
      rw [hup i j, hup j i, q_eq_iff (ofRat_den_pos _) (ofRat_den_pos _), toRat_ofRat, toRat_ofRat] at hij
      exact hij
    · have hij := (h i.val (Nat.zero_le _) i.isLt j.val (Nat.zero_le _) j.isLt).2
      rw [hlo i j, hlo j i, q_eq_iff (ofRat_den_pos _) (ofRat_den_pos _), toRat_ofRat, toRat_ofRat] at hij
      exact hij
  · rintro ⟨h1, h2⟩ i _ hi j _ hj
    let fi : Fin 40 := ⟨i, hi⟩
    let fj : Fin 40 := ⟨j, hj⟩
    change (Q.eq ((up.getD fi.val #[]).getD fj.val Q.zero) ((up.getD fj.val #[]).getD fi.val Q.zero) = true ∧
      Q.eq ((lo.getD fi.val #[]).getD fj.val Q.zero) ((lo.getD fj.val #[]).getD fi.val Q.zero) = true)
    rw [hup fi fj, hup fj fi, hlo fi fj, hlo fj fi,
        q_eq_iff (ofRat_den_pos _) (ofRat_den_pos _),
        q_eq_iff (ofRat_den_pos _) (ofRat_den_pos _),
        toRat_ofRat, toRat_ofRat, toRat_ofRat, toRat_ofRat]
    exact ⟨h1 fi fj, h2 fi fj⟩

private theorem gram_factors_spec
    (c : Energy.Graph.BoundaryGramResponse.Certificate)
    (fs : Array (Lower.NativeKernel.Q × Array Lower.NativeKernel.Q))
    (hszFin : ∀ g : Fin c.factors.size, c.factors[g].vector.size = 40)
    (hfs : fs = c.factors.map fun g =>
      (Lower.Classification.NativeBridge.ofRat g.weight,
        g.vector.map Lower.Classification.NativeBridge.ofRat)) :
    Lower.NativeKernel.Simplex.allRangeFrom 0 fs.size (fun g =>
      let p := fs.getD g (Lower.NativeKernel.Q.zero, #[])
      let s := (List.range 40).foldl (fun acc i =>
        Lower.NativeKernel.Q.add acc (p.2.getD i Lower.NativeKernel.Q.zero))
        Lower.NativeKernel.Q.zero
      Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero p.1 && s.num == 0) = true ↔
      ∀ g : Fin c.factors.size, 0 ≤ c.factors[g].weight ∧
        c.factors[g].vector.size = 40 ∧ (∑ i : Fin 40, c.factors[g].at i) = 0 := by
  open Lower.Classification.NativeBridge Lower.NativeKernel in
  have hfsz : fs.size = c.factors.size := by simp [hfs]
  rw [allRangeFrom_eq_true, Nat.zero_add, hfsz]
  constructor
  · intro h g
    have hg := h g.val (Nat.zero_le _) g.isLt
    dsimp only at hg
    have hp : fs.getD g.val (Q.zero, #[]) =
        (ofRat c.factors[g].weight, c.factors[g].vector.map ofRat) := by
      simp [hfs, Array.getD_eq_getD_getElem?, g.isLt]
    rw [hp, Bool.and_eq_true, beq_iff_eq] at hg
    have hw : 0 ≤ c.factors[g].weight := by
      have := (q_le_iff (by decide) (ofRat_den_pos _)).mp hg.1
      rwa [toRat_zero, toRat_ofRat] at this
    have hvec : ∀ k ∈ List.range 40, 0 < ((c.factors[g].vector.map ofRat).getD k Q.zero).den := by
      intro k hk
      have hk' : k < 40 := List.mem_range.mp hk
      have hszg := hszFin g
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
      rw [Array.getElem?_eq_getElem (by omega)]
      exact ofRat_den_pos _
    obtain ⟨hsd, hsr⟩ := foldl_q_add_spec (List.range 40)
      (fun k => (c.factors[g].vector.map ofRat).getD k Q.zero) hvec Q.zero (by decide)
    have hsum : ∑ i : Fin 40, c.factors[g].at i = 0 := by
      have hzero : toRat ((List.range 40).foldl
          (fun acc i => Q.add acc ((c.factors[g].vector.map ofRat).getD i Q.zero)) Q.zero) = 0 := by
        unfold toRat; rw [hg.2]; simp
      rw [hsr, toRat_zero, zero_add, map40_eq, List.map_map] at hzero
      rw [Fin.sum_univ_def, ← hzero]
      congr 1; refine List.map_congr_left fun k _ => ?_
      have hszg := hszFin g
      simp only [Function.comp_apply, Array.getD_eq_getD_getElem?, Array.getElem?_map,
        Array.getElem?_eq_getElem (by omega : k.val < c.factors[g].vector.size),
        Option.map_some, Option.getD_some, toRat_ofRat, Energy.Graph.BoundaryGramResponse.GramRow.at]
    exact ⟨hw, hszFin g, hsum⟩
  · intro h g _ hg
    let fg : Fin c.factors.size := ⟨g, hg⟩
    dsimp only
    have hp : fs.getD fg.val (Q.zero, #[]) =
        (ofRat c.factors[fg].weight, c.factors[fg].vector.map ofRat) := by
      simp [hfs, Array.getD_eq_getD_getElem?, fg.isLt]
    change (let p := fs.getD fg.val (Q.zero, #[])
      let s := (List.range 40).foldl (fun acc i => Q.add acc (p.2.getD i Q.zero)) Q.zero
      Q.le Q.zero p.1 && s.num == 0) = true
    rw [hp, Bool.and_eq_true, beq_iff_eq]
    obtain ⟨hw, hszg, hsum⟩ := h fg
    constructor
    · rw [q_le_iff (by decide) (ofRat_den_pos _), toRat_zero, toRat_ofRat]
      exact hw
    · have hvec : ∀ k ∈ List.range 40, 0 < ((c.factors[fg].vector.map ofRat).getD k Q.zero).den := by
        intro k hk
        have hk' : k < 40 := List.mem_range.mp hk
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_map,
          Array.getElem?_eq_getElem (by omega : k < c.factors[fg].vector.size),
          Option.map_some, Option.getD_some]
        exact ofRat_den_pos _
      obtain ⟨hsd, hsr⟩ := foldl_q_add_spec (List.range 40)
        (fun k => (c.factors[fg].vector.map ofRat).getD k Q.zero) hvec Q.zero (by decide)
      have hsr0 : toRat ((List.range 40).foldl
          (fun acc i => Q.add acc ((c.factors[fg].vector.map ofRat).getD i Q.zero)) Q.zero) = 0 := by
        rw [hsr, toRat_zero, zero_add, map40_eq, List.map_map, ← hsum, Fin.sum_univ_def]
        congr 1; refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_apply, Array.getD_eq_getD_getElem?, Array.getElem?_map,
          Array.getElem?_eq_getElem (by omega : k.val < c.factors[fg].vector.size),
          Option.map_some, Option.getD_some, toRat_ofRat, Energy.Graph.BoundaryGramResponse.GramRow.at]
      unfold toRat at hsr0
      have hdne : (((List.range 40).foldl
          (fun acc i => Q.add acc ((c.factors[fg].vector.map ofRat).getD i Q.zero)) Q.zero).den : ℚ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt hsd
      rw [div_eq_zero_iff] at hsr0
      rcases hsr0 with hnum | hden
      · exact_mod_cast hnum
      · exact absurd hden hdne

private theorem gram_ker_spec
    (U L : Fin 40 → Fin 40 → ℚ)
    (up lo : Array (Array Lower.NativeKernel.Q))
    (c : Energy.Graph.BoundaryGramResponse.Certificate)
    (fs : Array (Lower.NativeKernel.Q × Array Lower.NativeKernel.Q))
    (hup : ∀ i j : Fin 40,
      (up.getD i.val #[]).getD j.val Lower.NativeKernel.Q.zero =
        Lower.Classification.NativeBridge.ofRat (U i j))
    (hlo : ∀ i j : Fin 40,
      (lo.getD i.val #[]).getD j.val Lower.NativeKernel.Q.zero =
        Lower.Classification.NativeBridge.ofRat (L i j))
    (hszFin : ∀ g : Fin c.factors.size, c.factors[g].vector.size = 40)
    (hfs : fs = c.factors.map fun g =>
      (Lower.Classification.NativeBridge.ofRat g.weight,
        g.vector.map Lower.Classification.NativeBridge.ofRat)) :
    Lower.NativeKernel.Simplex.allRangeFrom 0 40 (fun i =>
      let ui := up.getD i #[]
      let li := lo.getD i #[]
      let ur := (Array.ofFn fun i : Fin 40 =>
        (List.range 40).foldl (fun s k => Lower.NativeKernel.Q.add s
          ((up.getD i.val #[]).getD k Lower.NativeKernel.Q.zero))
          Lower.NativeKernel.Q.zero).getD i Lower.NativeKernel.Q.zero
      let lr := (Array.ofFn fun i : Fin 40 =>
        (List.range 40).foldl (fun s k => Lower.NativeKernel.Q.add s
          ((lo.getD i.val #[]).getD k Lower.NativeKernel.Q.zero))
          Lower.NativeKernel.Q.zero).getD i Lower.NativeKernel.Q.zero
      Lower.NativeKernel.Simplex.allRangeFrom 0 40 fun j =>
        let lu := Lower.NativeKernel.Q.sub
          (if i == j then ur else Lower.NativeKernel.Q.zero)
          (ui.getD j Lower.NativeKernel.Q.zero)
        let ll := Lower.NativeKernel.Q.sub
          (if i == j then lr else Lower.NativeKernel.Q.zero)
          (li.getD j Lower.NativeKernel.Q.zero)
        let diff := Lower.NativeKernel.Q.sub lu ll
        let acc := fs.foldl (fun s (w, vec) =>
          let vi := vec.getD i Lower.NativeKernel.Q.zero
          let vj := vec.getD j Lower.NativeKernel.Q.zero
          if vi.num != 0 && vj.num != 0 then
            Lower.NativeKernel.Q.add s
              (Lower.NativeKernel.Q.mul
                (Lower.NativeKernel.Q.mul w vi) vj)
          else s) Lower.NativeKernel.Q.zero
        Lower.NativeKernel.Q.eq diff acc) = true ↔
      ∀ i j : Fin 40, Energy.Graph.BoundaryGramResponse.laplacian U i j -
          Energy.Graph.BoundaryGramResponse.laplacian L i j =
        Energy.Graph.BoundaryGramResponse.kernel c i j := by
  open Lower.Classification.NativeBridge Lower.NativeKernel in
  have hsz' : ∀ g ∈ c.factors.toList, g.vector.size = 40 := by
    intro g hg
    obtain ⟨idx, hi, hidx⟩ := List.mem_iff_getElem.mp hg
    rw [← hidx]
    exact hszFin ⟨idx, by simpa using hi⟩
  have hSumEq : ∀ i j : Fin 40,
      (c.factors.toList.map fun g => g.weight * g.at i * g.at j).sum =
      Energy.Graph.BoundaryGramResponse.kernel c i j := by
    intro i j
    unfold Energy.Graph.BoundaryGramResponse.kernel
    rw [Fin.sum_univ_def]
    have htl : c.factors.toList = (List.finRange c.factors.size).map (fun g : Fin c.factors.size => c.factors[g.val]) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp
    rw [htl, List.map_map]
    rfl
  have hEntry : ∀ i j : Fin 40,
      let ui := up.getD i.val #[]
      let li := lo.getD i.val #[]
      let ur := (Array.ofFn fun i : Fin 40 =>
        (List.range 40).foldl (fun s k => Q.add s ((up.getD i.val #[]).getD k Q.zero)) Q.zero).getD i.val Q.zero
      let lr := (Array.ofFn fun i : Fin 40 =>
        (List.range 40).foldl (fun s k => Q.add s ((lo.getD i.val #[]).getD k Q.zero)) Q.zero).getD i.val Q.zero
      let lu := Q.sub (if i.val == j.val then ur else Q.zero) (ui.getD j.val Q.zero)
      let ll := Q.sub (if i.val == j.val then lr else Q.zero) (li.getD j.val Q.zero)
      let diff := Q.sub lu ll
      let acc := fs.foldl (fun s (w, vec) =>
        let vi := vec.getD i.val Q.zero
        let vj := vec.getD j.val Q.zero
        if vi.num != 0 && vj.num != 0 then Q.add s (Q.mul (Q.mul w vi) vj) else s) Q.zero
      Q.eq diff acc = true ↔
        Energy.Graph.BoundaryGramResponse.laplacian U i j -
          Energy.Graph.BoundaryGramResponse.laplacian L i j =
        Energy.Graph.BoundaryGramResponse.kernel c i j := by
    intro i j
    dsimp only
    obtain ⟨hurd, hurr⟩ := gram_rowSum_spec U up hup i
    obtain ⟨hlrd, hlrr⟩ := gram_rowSum_spec L lo hlo i
    have hdu : 0 < (if i.val == j.val then
        (Array.ofFn fun i : Fin 40 =>
          (List.range 40).foldl (fun s k => Q.add s ((up.getD i.val #[]).getD k Q.zero)) Q.zero).getD i.val Q.zero
        else Q.zero).den := by
      split_ifs; exact hurd; decide
    have hdl : 0 < (if i.val == j.val then
        (Array.ofFn fun i : Fin 40 =>
          (List.range 40).foldl (fun s k => Q.add s ((lo.getD i.val #[]).getD k Q.zero)) Q.zero).getD i.val Q.zero
        else Q.zero).den := by
      split_ifs; exact hlrd; decide
    have hacc : 0 < (fs.foldl (fun s (w, vec) =>
        let vi := vec.getD i.val Q.zero
        let vj := vec.getD j.val Q.zero
        if vi.num != 0 && vj.num != 0 then Q.add s (Q.mul (Q.mul w vi) vj) else s) Q.zero).den ∧
        toRat (fs.foldl (fun s (w, vec) =>
          let vi := vec.getD i.val Q.zero
          let vj := vec.getD j.val Q.zero
          if vi.num != 0 && vj.num != 0 then Q.add s (Q.mul (Q.mul w vi) vj) else s) Q.zero) =
        Energy.Graph.BoundaryGramResponse.kernel c i j := by
      rw [← Array.foldl_toList]
      have hfsl : fs.toList = c.factors.toList.map fun g => (ofRat g.weight, g.vector.map ofRat) := by
        simp [hfs]
      rw [hfsl]
      obtain ⟨hd, hr⟩ := foldl_kernel_spec c.factors.toList hsz' i j Q.zero (by decide)
      refine ⟨hd, ?_⟩
      rw [hr, toRat_zero, zero_add, hSumEq i j]
    rw [q_eq_iff (sub_den_pos _ _) hacc.1, hacc.2]
    rw [toRat_sub (sub_den_pos _ _) (sub_den_pos _ _),
        toRat_sub hdu (by rw [hup i j]; exact ofRat_den_pos _),
        toRat_sub hdl (by rw [hlo i j]; exact ofRat_den_pos _),
        hup i j, hlo i j, toRat_ofRat, toRat_ofRat]
    have hiteU : toRat (if i.val == j.val then
        (Array.ofFn fun i : Fin 40 =>
          (List.range 40).foldl (fun s k => Q.add s ((up.getD i.val #[]).getD k Q.zero)) Q.zero).getD i.val Q.zero
        else Q.zero) = if i = j then ∑ k : Fin 40, U i k else 0 := by
      by_cases hij : i = j
      · subst hij; simp only [beq_self_eq_true, ↓reduceIte]; exact hurr
      · have hne : (i.val == j.val) = false := by simp [Fin.ext_iff] at hij; simp [hij]
        simp [hne, hij, toRat_zero]
    have hiteL : toRat (if i.val == j.val then
        (Array.ofFn fun i : Fin 40 =>
          (List.range 40).foldl (fun s k => Q.add s ((lo.getD i.val #[]).getD k Q.zero)) Q.zero).getD i.val Q.zero
        else Q.zero) = if i = j then ∑ k : Fin 40, L i k else 0 := by
      by_cases hij : i = j
      · subst hij; simp only [beq_self_eq_true, ↓reduceIte]; exact hlrr
      · have hne : (i.val == j.val) = false := by simp [Fin.ext_iff] at hij; simp [hij]
        simp [hne, hij, toRat_zero]
    rw [hiteU, hiteL]
    rfl
  simp only [allRangeFrom_eq_true, Nat.zero_add]
  constructor
  · intro h i j
    exact (hEntry i j).mp (h i.val (Nat.zero_le _) i.isLt j.val (Nat.zero_le _) j.isLt)
  · intro h i _ hi j _ hj
    exact (hEntry ⟨i, hi⟩ ⟨j, hj⟩).mpr (h ⟨i, hi⟩ ⟨j, hj⟩)

private theorem gramCheck_spec
    (U L : Fin 40 → Fin 40 → ℚ)
    (up lo : Array (Array Lower.NativeKernel.Q))
    (c : Energy.Graph.BoundaryGramResponse.Certificate)
    (fs : Array (Lower.NativeKernel.Q × Array Lower.NativeKernel.Q))
    (hup : ∀ i j : Fin 40,
      (up.getD i.val #[]).getD j.val Lower.NativeKernel.Q.zero =
        Lower.Classification.NativeBridge.ofRat (U i j))
    (hlo : ∀ i j : Fin 40,
      (lo.getD i.val #[]).getD j.val Lower.NativeKernel.Q.zero =
        Lower.Classification.NativeBridge.ofRat (L i j))
    (hszFin : ∀ g : Fin c.factors.size, c.factors[g].vector.size = 40)
    (hfs : fs = c.factors.map fun g =>
      (Lower.Classification.NativeBridge.ofRat g.weight,
        g.vector.map Lower.Classification.NativeBridge.ofRat)) :
    Lower.NativeKernel.Matrix.gramCheck 40 up lo fs =
      Energy.Graph.BoundaryGramResponse.check U L c := by
  open Lower.Classification.NativeBridge Lower.NativeKernel in
  apply Bool.eq_iff_iff.mpr
  unfold Matrix.gramCheck Energy.Graph.BoundaryGramResponse.check
  rw [decide_eq_true_eq, Bool.and_eq_true, Bool.and_eq_true]
  rw [gram_sym_spec U L up lo hup hlo,
      gram_factors_spec c fs hszFin hfs,
      gram_ker_spec U L up lo c fs hup hlo hszFin hfs]
  tauto

end

theorem gramCheckFast_eq {m1 m2 : ℕ}
    (es1 : Fin m1 → Node × Node) (w1 : Fin m1 → ℚ)
    (es2 : Fin m2 → Node × Node) (w2 : Fin m2 → ℚ)
    (c : Energy.Graph.BoundaryGramResponse.Certificate) :
    gramCheckFast es1 w1 es2 w2 c =
      Energy.Graph.BoundaryGramResponse.check (graph es1 w1) (graph es2 w2) c := by
  open Lower.Classification.NativeBridge Lower.NativeKernel in
  by_cases hsz : (c.factors.all fun g => g.vector.size == 40) = true
  · have hszFin : ∀ g : Fin c.factors.size, c.factors[g].vector.size = 40 := by
      intro g
      have hall := Array.all_eq_true.mp hsz
      exact beq_iff_eq.mp (hall g.val g.isLt)
    have hup : ∀ i j : Fin 40,
        ((Array.ofFn fun i : Fin 40 => Array.ofFn fun j : Fin 40 =>
            ofRat (((buildGraphVec es1 w1).get i).get j)).getD i.val #[]).getD j.val Q.zero =
          ofRat (graph es1 w1 i j) := by
      intro i j
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, i.isLt, j.isLt, dite_true,
        Option.getD_some, buildGraphVec_eq]
    have hlo : ∀ i j : Fin 40,
        ((Array.ofFn fun i : Fin 40 => Array.ofFn fun j : Fin 40 =>
            ofRat (((buildGraphVec es2 w2).get i).get j)).getD i.val #[]).getD j.val Q.zero =
          ofRat (graph es2 w2 i j) := by
      intro i j
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, i.isLt, j.isLt, dite_true,
        Option.getD_some, buildGraphVec_eq]
    unfold gramCheckFast
    simp only [hsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact gramCheck_spec (graph es1 w1) (graph es2 w2) _ _ c _ hup hlo hszFin rfl
  · simp only [Bool.not_eq_true] at hsz
    apply Bool.eq_iff_iff.mpr
    unfold gramCheckFast Energy.Graph.BoundaryGramResponse.check
    rw [decide_eq_true_eq]
    simp only [hsz, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro h
    have hall : (c.factors.all fun g => g.vector.size == 40) = true := by
      rw [Array.all_eq_true]
      intro idx hi
      exact beq_iff_eq.mpr (h.2.2.1 ⟨idx, hi⟩).2.1
    rw [hsz] at hall
    exact Bool.noConfusion hall

@[no_expose] def gramForFast (es : Fin 60 → Node × Node) (r : Blend.Bank.Row)
    (E : Blend.Bank.Elimination) : Bool :=
  gramCheckFast es (Blend.Bank.weight r) Blend.Bank.tips (Blend.Bank.conductance E) E.gram &&
    decide (∀ p : Fin 36, 0 ≤ Blend.Bank.conductance E p)

theorem gramForFast_eq (es : Fin 60 → Node × Node) (r : Blend.Bank.Row)
    (E : Blend.Bank.Elimination) :
    gramForFast es r E = Blend.Bank.gramFor es r E := by
  unfold gramForFast Blend.Bank.gramFor
  rw [gramCheckFast_eq]

noncomputable section
theorem projection (x : Fin 9→ℝ) (one : ∑ i,x i=1) (k : Fin 4) (f : Fin 9→ℝ) :
    Energy.Simplex.QuarticSimplex.average x (fun t : Fin 4→Fin 9 => f (t k))=∑ i,x i*f i := by
  let E := (Fin.insertNthEquiv (fun _ : Fin 4 => Fin 9) k).symm
  let F (u : Fin 9×(Fin 3→Fin 9)) := (x u.1*f u.1)*Energy.Simplex.QuarticSimplex.weight x u.2
  have form (t : Fin 4→Fin 9) : Energy.Simplex.QuarticSimplex.weight x t*f (t k)=F (E t) := by
    change (∏ j,x (t j))*f (t k)=(x (t k)*f (t k))*(∏ h,x (t (k.succAbove h)))
    rw [Fin.prod_univ_succAbove (fun j => x (t j)) k]; ring
  unfold Energy.Simplex.QuarticSimplex.average
  simp_rw [form]
  rw [Equiv.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [F,←Finset.mul_sum,Energy.Simplex.QuarticSimplex.weight_sum x one,mul_one]

theorem near {n : ℕ} (o : Fin 9→Fin n) (B : Finset (Fin 9)) (eq : B=duplicates o) :
    (∀ i,capAt o i=localCap B i) ∧ |deficit o-2*(rad B:ℝ)|≤(eps:ℝ) := by
  have c (i) : capAt o i=localCap B i := by
    by_cases h : o i=o (finRotate 9 i) <;> simp [eq,duplicates,capAt,angleCap,localCap,gapCap,h]
  refine ⟨c,?_⟩
  simp only [deficit,capSum,c,rad,Rat.cast_div,Rat.cast_sub,Rat.cast_sum,Rat.cast_ofNat]
  norm_num [eps]
  apply abs_le.mpr
  constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]

theorem lowerFor {n : ℕ} (es : Fin 60→Node×Node) (r : R) (B : Finset (Fin 9))
    (ok : verifiedFor es r B=true) (o : Fin 9→Fin n) (eq : B=duplicates o) (w : Fin 9→Point) (hw : ∀ i,0<length (w i))
    (wind : (∑ i,turn w i)=2*Real.pi) (lim : ∀ i,|turn w i|≤(capAt o i:ℝ)) :
    let E := Blend.Bank.eliminateFor es r
    (amt r B:ℝ)<(∑ p : Fin 36,(Blend.Bank.conductance E p:ℝ)*sqDist (anchor (w (portData.get p).1)) (anchor (w (portData.get p).2)))+
      ∑ i,(Blend.Bank.κ r i:ℝ)*turn w i := by
  intro E
  let A := filled r B E
  let x := coordinate o w
  unfold verifiedFor at ok
  obtain ⟨joint,final⟩ := Bool.and_eq_true_iff.mp ok
  have checks : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Checks A := of_decide_eq_true (Bool.and_eq_true_iff.mp joint).2
  have test := (of_decide_eq_true final).2
  obtain ⟨uc,close⟩ := near o B eq
  obtain ⟨_,hx,one,turns⟩ := simplex o w wind lim
  have lo (p : Fin 36) :
      Energy.Simplex.QuarticSimplex.average x (fun t => (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p t:ℝ)/10000000)≤
        (Blend.Bank.conductance E p:ℝ)*sqDist (anchor (w (portData.get p).1)) (anchor (w (portData.get p).2)) := by
    apply (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.chord_lower A checks (deficit o) close p x hx one).trans_eq
    rw [unrestricted_chord o w hw wind lim p]
    simp_rw [uc]
    change ((2*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q^2*Blend.Bank.conductance E p:ℚ):ℝ)*(1-Real.cos ((cap B p:ℝ)-_))=_
    simp [cap]; ring
  have tick (t : Fin 4→Fin 9) : (1/10000000:ℝ)≤(∑ p,(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p t:ℝ)/10000000)+(correction r B t:ℝ) := by
    have h : (1:ℝ)≤(∑ p,(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p t:ℝ))+(⌊correction r B t*10000000⌋:ℤ) := by exact_mod_cast test t
    have f : ((⌊correction r B t*10000000⌋:ℤ):ℝ)≤(correction r B t:ℝ)*10000000 := by
      exact_mod_cast Int.floor_le (correction r B t*10000000)
    rw [←Finset.sum_div]; linarith
  have avg := Energy.Simplex.QuarticSimplex.average_mono x hx _ _ tick
  rw [Energy.Simplex.QuarticSimplex.average_const x one,Energy.Simplex.QuarticSimplex.average_add,Energy.Simplex.QuarticSimplex.average_sum] at avg
  have form : (fun t : Fin 4→Fin 9 => (correction r B t:ℝ))=
      (fun t => ((∑ i,(Blend.Bank.κ r i:ℝ)*(localCap B i:ℝ))-
      ((2*(rad B:ℝ)+(eps:ℝ))/4)*(∑ j,(Blend.Bank.κ r (t j):ℝ)))-(amt r B:ℝ)) := by
    funext t; simp [correction]
  have projected :
      Energy.Simplex.QuarticSimplex.average x (fun t : Fin 4→Fin 9 => ∑ k,(Blend.Bank.κ r (t k):ℝ)) =
        ∑ _ : Fin 4,∑ i,x i*(Blend.Bank.κ r i:ℝ) := by
    rw [Energy.Simplex.QuarticSimplex.average_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact projection x one k (fun i => (Blend.Bank.κ r i:ℝ))
  rw [form,Energy.Simplex.QuarticSimplex.average_sub,Energy.Simplex.QuarticSimplex.average_sub,Energy.Simplex.QuarticSimplex.average_const x one,
    Energy.Simplex.QuarticSimplex.average_const x one,Energy.Simplex.QuarticSimplex.average_smul,projected] at avg
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at avg
  have pos : 0≤∑ i,x i*(Blend.Bank.κ r i:ℝ) := Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (by unfold Blend.Bank.κ; positivity))
  have up : deficit o≤2*(rad B:ℝ)+(eps:ℝ) := by linarith only [(abs_le.mp close).2]
  have trans : (∑ i,(Blend.Bank.κ r i:ℝ)*turn w i)=
      (∑ i,(Blend.Bank.κ r i:ℝ)*(localCap B i:ℝ))-deficit o*(∑ i,x i*(Blend.Bank.κ r i:ℝ)) := by
    have localTurn (i : Fin 9) : turn w i = (localCap B i:ℝ)-deficit o*x i := by
      rw [←uc]
      exact turns i
    simp_rw [localTurn,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    apply congrArg (fun s => (∑ i,(Blend.Bank.κ r i:ℝ)*(localCap B i:ℝ))-s)
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [trans]
  linarith only [avg,Finset.sum_le_sum (s:=Finset.univ) (fun p _ => lo p),mul_le_mul_of_nonneg_right up pos]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost
