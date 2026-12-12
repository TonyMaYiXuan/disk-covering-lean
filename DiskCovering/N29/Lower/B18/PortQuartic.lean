module

public import DiskCovering.N29.Lower.B18.PortAngle
public import DiskCovering.Energy.Analytic.QuarticIntegerPolar
public import DiskCovering.Energy.Analytic.QuarticCosineInterval
public import DiskCovering.N29.Lower.Classification.IntegerRadianBounds
meta import DiskCovering.Energy.Analytic.QuarticIntegerPolar
meta import DiskCovering.N29.Lower.Classification.IntegerRadianBounds
meta import DiskCovering.N29.Lower.B18.PortAngle
meta import DiskCovering.Energy.Analytic.QuarticCosineInterval

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic
open DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports Exact.Interval Energy.Analytic.QuarticSimplex Energy.Simplex.QuarticSimplex Energy.Analytic.QuarticCosineInterval
open scoped BigOperators

structure Bank where
  radius : ℚ
  cap : Fin 36→ℚ
  amp : Fin 36→ℚ
  scalarTicks : Fin 36→Vector ℤ 5
  energyTicks : Fin 36→Vector ℤ 5
  cut : ℤ

def center (A : Bank) (p : Fin 36) := A.cap p-A.radius
def cosBox (A : Bank) (p : Fin 36) : Bounds :=
  let b := Exact.Interval.RationalTrig.cosRadianBounds (center A p)
  ⟨b.1,b.2⟩
def sinBox (A : Bank) (p : Fin 36) : Bounds :=
  let b := Exact.Interval.RationalTrig.sinRadianBounds (center A p)
  ⟨b.1,b.2⟩
def sign (b : Bool) : ℤ := if b then -1 else 1

def count (b : Fin 4→Bool) : Fin 5 :=
  ⟨(Finset.univ.filter (fun j => b j=true)).card,
    Nat.lt_succ_of_le ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by decide))⟩

def flags (p : Fin 36) (i : Fin 9) : Bool := decide (i∈mask p)
def scalar (A : Bank) (p : Fin 36) (b : Fin 4→Bool) : ℚ :=
  (((A.scalarTicks p).get (count b)):ℚ)/10000000
def polarHi (A : Bank) (p : Fin 36) (b : Fin 4→Bool) : ℚ :=
  ∑ k : Fin 5,(scaleBounds (polynomialBox (cosBox A p) (sinBox A p) A.radius k)
    (A.radius^k.val*(integerElementary (fun j => sign (b j)) k:ℚ)/Nat.choose 4 k.val)).hi
def entry (A : Bank) (p : Fin 36) (t : Fin 4→Fin 9) : ℤ :=
  (A.energyTicks p).get (count (flags p ∘ t))

def Checks (A : Bank) : Prop :=
  0≤A.radius ∧ (∀ p,|center A p|≤7 ∧ 0≤A.amp p) ∧
  (∀ p b,scalar A p b≤1-polarHi A p b-errorUpper (cosBox A p) (sinBox A p) A.radius-eps ∧
    (((A.energyTicks p).get (count b):ℤ):ℚ)/10000000≤A.amp p*scalar A p b) ∧
  ∀ t : Fin 4→Fin 9,A.cut≤∑ p,entry A p t

instance (A : Bank) : Decidable (Checks A) := by unfold Checks; infer_instance

def canon4 (c : Fin 5) (j : Fin 4) : Bool := decide (j.val < c.val)

theorem count_canon4 : ∀ c : Fin 5, count (canon4 c) = c := by native_decide

theorem elem_symm4 : ∀ b : Fin 4 → Bool, ∀ k : Fin 5,
    integerElementary (fun j => sign (b j)) k =
      integerElementary (fun j => sign (canon4 (count b) j)) k := by native_decide

private def elem4Table : Vector (Vector ℤ 5) 5 :=
  Vector.ofFn fun c : Fin 5 => Vector.ofFn fun k : Fin 5 =>
    integerElementary (fun j => sign (canon4 c j)) k

private theorem elem4Table_eq (b : Fin 4 → Bool) (k : Fin 5) :
    (elem4Table.get (count b)).get k = integerElementary (fun j => sign (b j)) k := by
  have hget : (elem4Table.get (count b)).get k = integerElementary (fun j => sign (canon4 (count b) j)) k := by
    simp only [elem4Table, Vector.get, Vector.ofFn, Array.getElem_ofFn]; rfl
  rw [hget, ← elem_symm4 b k]

def checksBool (A : Bank) : Bool := decide (Checks A)

private def minRow5 (v : Vector ℤ 5) : ℤ :=
  min (v.get 0) (min (v.get 1) (min (v.get 2) (min (v.get 3) (v.get 4))))

private theorem minRow5_le (v : Vector ℤ 5) (k : Fin 5) : minRow5 v ≤ v.get k := by
  fin_cases k <;> unfold minRow5
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

@[no_expose] def checksBoolFast (A : Bank) : Bool :=
  if !(decide (0 ≤ A.radius)) then false
  else
    let radPow : Vector ℚ 5 := Vector.ofFn fun k : Fin 5 => A.radius ^ k.val / (Nat.choose 4 k.val : ℚ)
    let pOk := (List.finRange 36).all fun p =>
      let c := center A p
      if !(decide (|c| ≤ 7 ∧ 0 ≤ A.amp p)) then false
      else
        let cb := cosBox A p
        let sb := sinBox A p
        let err := errorUpper cb sb A.radius
        let pboxes : Vector Bounds 5 := Vector.ofFn fun k : Fin 5 => polynomialBox cb sb A.radius k
        let sc := A.scalarTicks p
        let en := A.energyTicks p
        (List.finRange 5).all fun cnt =>
          let ph := ∑ k : Fin 5, (scaleBounds (pboxes.get k)
            (radPow.get k * ((elem4Table.get cnt).get k : ℚ))).hi
          let sv : ℚ := (sc.get cnt : ℚ) / 10000000
          decide (sv ≤ 1 - ph - err - eps ∧ ((en.get cnt : ℤ) : ℚ) / 10000000 ≤ A.amp p * sv)
    if !pOk then false
    else
      let minSum : ℤ := ∑ p : Fin 36, minRow5 (A.energyTicks p)
      if decide (A.cut ≤ minSum) then true
      else decide (∀ t : Fin 4 → Fin 9, A.cut ≤ ∑ p, entry A p t)

@[csimp] theorem checksBool_eq_fast : checksBool = checksBoolFast := by
  funext A
  apply Bool.eq_iff_iff.mpr
  unfold checksBool checksBoolFast Checks
  rw [decide_eq_true_eq]
  have hvec : ∀ {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n), (Vector.ofFn f).get i = f i := by
    intro n α f i
    simp only [Vector.get, Vector.ofFn, Array.getElem_ofFn]
    apply congrArg f; exact Fin.ext rfl
  have hph : ∀ p : Fin 36, ∀ b : Fin 4 → Bool,
      (∑ k : Fin 5, (scaleBounds ((Vector.ofFn fun k : Fin 5 => polynomialBox (cosBox A p) (sinBox A p) A.radius k).get k)
        (((Vector.ofFn fun k : Fin 5 => A.radius ^ k.val / (Nat.choose 4 k.val : ℚ)).get k) *
          ((elem4Table.get (count b)).get k : ℚ))).hi) = polarHi A p b := by
    intro p b
    unfold polarHi
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hvec, hvec, elem4Table_eq b k]
    congr 2; ring
  have hpOk :
      ((List.finRange 36).all fun p =>
        let c := center A p
        if !(decide (|c| ≤ 7 ∧ 0 ≤ A.amp p)) then false
        else
          let cb := cosBox A p
          let sb := sinBox A p
          let err := errorUpper cb sb A.radius
          let pboxes : Vector Bounds 5 := Vector.ofFn fun k : Fin 5 => polynomialBox cb sb A.radius k
          let sc := A.scalarTicks p
          let en := A.energyTicks p
          (List.finRange 5).all fun cnt =>
            let ph := ∑ k : Fin 5, (scaleBounds (pboxes.get k)
              (((Vector.ofFn fun k : Fin 5 => A.radius ^ k.val / (Nat.choose 4 k.val : ℚ)).get k) *
                ((elem4Table.get cnt).get k : ℚ))).hi
            let sv : ℚ := (sc.get cnt : ℚ) / 10000000
            decide (sv ≤ 1 - ph - err - eps ∧ ((en.get cnt : ℤ) : ℚ) / 10000000 ≤ A.amp p * sv)) = true ↔
      ((∀ p, |center A p| ≤ 7 ∧ 0 ≤ A.amp p) ∧
       (∀ p b, scalar A p b ≤ 1 - polarHi A p b - errorUpper (cosBox A p) (sinBox A p) A.radius - eps ∧
         (((A.energyTicks p).get (count b) : ℤ) : ℚ) / 10000000 ≤ A.amp p * scalar A p b)) := by
    rw [List.all_eq_true]
    constructor
    · intro hall
      have h1 : ∀ p : Fin 36, |center A p| ≤ 7 ∧ 0 ≤ A.amp p := by
        intro p
        have hp := hall p (List.mem_finRange p)
        by_cases hc : |center A p| ≤ 7 ∧ 0 ≤ A.amp p
        · exact hc
        · simp [hc] at hp
      refine ⟨h1, fun p b => ?_⟩
      have hp := hall p (List.mem_finRange p)
      simp only [decide_eq_true (h1 p), Bool.not_true, Bool.false_eq_true, ite_false, List.all_eq_true] at hp
      have hb := of_decide_eq_true (hp (count b) (List.mem_finRange (count b)))
      rw [hph p b] at hb
      exact hb
    · rintro ⟨h1, h2⟩ p _
      simp only [decide_eq_true (h1 p), Bool.not_true, Bool.false_eq_true, ite_false, List.all_eq_true]
      intro cnt _
      have hb := h2 p (canon4 cnt)
      rw [← hph p (canon4 cnt), count_canon4 cnt] at hb
      exact decide_eq_true (by simpa only [scalar, count_canon4] using hb)
  by_cases hr : 0 ≤ A.radius
  · have hdr : (!(decide (0 ≤ A.radius))) = false := by simp [hr]
    rw [hdr]
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, hr, true_and]
    by_cases hp :
        ((List.finRange 36).all fun p =>
          let c := center A p
          if !(decide (|c| ≤ 7 ∧ 0 ≤ A.amp p)) then false
          else
            let cb := cosBox A p
            let sb := sinBox A p
            let err := errorUpper cb sb A.radius
            let pboxes : Vector Bounds 5 := Vector.ofFn fun k : Fin 5 => polynomialBox cb sb A.radius k
            let sc := A.scalarTicks p
            let en := A.energyTicks p
            (List.finRange 5).all fun cnt =>
              let ph := ∑ k : Fin 5, (scaleBounds (pboxes.get k)
                (((Vector.ofFn fun k : Fin 5 => A.radius ^ k.val / (Nat.choose 4 k.val : ℚ)).get k) *
                  ((elem4Table.get cnt).get k : ℚ))).hi
              let sv : ℚ := (sc.get cnt : ℚ) / 10000000
              decide (sv ≤ 1 - ph - err - eps ∧ ((en.get cnt : ℤ) : ℚ) / 10000000 ≤ A.amp p * sv)) = true
    · rw [hp]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hpOk.mp hp
      by_cases hmin : A.cut ≤ ∑ p : Fin 36, minRow5 (A.energyTicks p)
      · simp only [decide_eq_true hmin, ↓reduceIte, iff_true]
        exact ⟨h1, h2, fun _ => hmin.trans (Finset.sum_le_sum fun p _ => minRow5_le (A.energyTicks p) _)⟩
      · simp only [decide_eq_false hmin, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        exact ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩
    · simp only [Bool.not_eq_true] at hp
      rw [hp]
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, iff_false]
      intro hall
      have := hpOk.mpr ⟨hall.1, hall.2.1⟩
      rw [hp] at this; exact Bool.noConfusion this
  · have hdr : (!(decide (0 ≤ A.radius))) = true := by simp [hr]
    rw [hdr]
    dsimp only
    simp only [↓reduceIte, Bool.false_eq_true, iff_false]
    intro hall; exact hr hall.1

theorem checksBool_sound {A : Bank} (ok : checksBool A = true) : Checks A := by
  unfold checksBool at ok; exact of_decide_eq_true ok

noncomputable section
private theorem polar_upper (A : Bank) (ok : Checks A) (p : Fin 36) (b : Fin 4→Bool) :
    (∑ k : Fin 5,(Energy.Simplex.QuarticSimplex.cosineCoefficients (center A p:ℝ) (A.radius:ℝ) k /
      (Nat.choose 4 k.val:ℝ)*(A.radius:ℝ)^k.val)*(integerElementary (fun j => sign (b j)) k:ℝ))≤(polarHi A p b:ℝ) := by
  rw [polarHi,Rat.cast_sum]
  apply Finset.sum_le_sum
  intro k _
  have hc : Contains (cosBox A p) (Real.cos (center A p:ℝ)) := Exact.Interval.RationalTrig.cosRadian_enclosed _ ((ok.2.1 p).1)
  have hs : Contains (sinBox A p) (Real.sin (center A p:ℝ)) := Exact.Interval.RationalTrig.sinRadian_enclosed _ ((ok.2.1 p).1)
  have h := polynomialBox_contains hc hs A.radius k
  have B := (scaleBounds_contains (show Contains (polynomialBox (cosBox A p) (sinBox A p) A.radius k)
    (Energy.Simplex.QuarticSimplex.cosineCoefficients (center A p:ℝ) (A.radius:ℝ) k) from h)
    (A.radius^k.val*(integerElementary (fun j => sign (b j)) k:ℚ)/Nat.choose 4 k.val)).2
  push_cast at B
  convert B using 1; ring

theorem chord_lower (A : Bank) (ok : Checks A) (σ : ℝ) (close : |σ-2*(A.radius:ℝ)|≤(eps:ℝ)) (p : Fin 36) (x : Fin 9→ℝ) (hx : ∀ i,0≤x i) (one : ∑ i,x i=1) :
    average x (fun t => (entry A p t:ℝ)/10000000) ≤
      (A.amp p:ℝ)*(1-Real.cos ((A.cap p:ℝ)-σ*share p x)) := by
  let z (i : Fin 9) : ℝ := (A.radius:ℝ)*(sign (flags p i):ℝ)
  let c : ℝ := center A p
  let low (t : Fin 4→Fin 9) : ℝ := scalar A p (flags p ∘ t)
  have hp : 0≤(A.amp p:ℝ) := by exact_mod_cast (ok.2.1 p).2
  have he : 0≤(A.radius:ℝ) := by exact_mod_cast ok.1
  have hc : Contains (cosBox A p) (Real.cos c) := Exact.Interval.RationalTrig.cosRadian_enclosed _ ((ok.2.1 p).1)
  have hs : Contains (sinBox A p) (Real.sin c) := Exact.Interval.RationalTrig.sinRadian_enclosed _ ((ok.2.1 p).1)
  have err := errorUpper_sound hc hs (show 0≤A.radius by exact_mod_cast ok.1)
  have mode (t : Fin 4→Fin 9) :
      low t+(eps:ℝ) ≤ 1-cosinePolar z c (A.radius:ℝ) t-Energy.Analytic.TrigonometricQuartic.error c (A.radius:ℝ) := by
    let b := flags p ∘ t
    have safe : (scalar A p b:ℝ)≤1-(polarHi A p b:ℝ)-(errorUpper (cosBox A p) (sinBox A p) A.radius:ℝ)-(eps:ℝ) := by exact_mod_cast (ok.2.2.1 p b).1
    have upper := polar_upper A ok p b
    change low t+(eps:ℝ)≤1-polar z (cosineCoefficients c (A.radius:ℝ)) t-_ 
    rw [show z=fun j => (A.radius:ℝ)*(sign (flags p j):ℝ) from rfl,polar_scaled_integer]
    change (scalar A p b:ℝ)+_≤_
    change (∑ k : Fin 5, cosineCoefficients c (A.radius:ℝ) k /
      (Nat.choose 4 k.val:ℝ) * (A.radius:ℝ)^k.val *
        (integerElementary (fun j => sign (flags p (t j))) k:ℝ)) ≤ (polarHi A p b:ℝ) at upper
    linarith only [upper,safe,err]
  have bounded (i) : |z i|≤(A.radius:ℝ) := by
    cases b : flags p i <;> simp [z,b,sign,abs_of_nonneg he]
  have polynomial := energy_lower x z hx one c (A.radius:ℝ) (fun t => low t+(eps:ℝ)) bounded mode
  rw [average_add,average_const x one] at polynomial
  have sum : (∑ i,x i*z i)=(A.radius:ℝ)*(1-2*share p x) := by
    have v (i) : x i*z i=(A.radius:ℝ)*x i-2*(A.radius:ℝ)*(if i∈mask p then x i else 0) := by
      by_cases h : i∈mask p <;> simp [z,flags,h,sign] <;> ring
    simp_rw [v]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,one,←Finset.sum_filter]
    rw [share,Finset.filter_mem_eq_of_subset (Finset.subset_univ (mask p))]
    ring
  have midpoint : c=(A.cap p:ℝ)-(A.radius:ℝ) := by simp [c,center]
  have phase : c+∑ i,x i*z i=(A.cap p:ℝ)-(2*(A.radius:ℝ))*share p x := by
    rw [sum,midpoint]; ring
  rw [phase] at polynomial
  have sh : 0≤share p x ∧ share p x≤1 :=
    ⟨Finset.sum_nonneg (fun i _ => hx i),one ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (mask p)) (fun i _ _ => hx i)⟩
  have phase_error : |((A.cap p:ℝ)-σ*share p x)-((A.cap p:ℝ)-(2*(A.radius:ℝ))*share p x)|≤(eps:ℝ) := by
    rw [show ((A.cap p:ℝ)-σ*share p x)-((A.cap p:ℝ)-(2*(A.radius:ℝ))*share p x)=
      -((σ-(2*(A.radius:ℝ)))*share p x) by ring,abs_neg,abs_mul,abs_of_nonneg sh.1]
    simpa only [mul_one] using mul_le_mul close sh.2 sh.1 (by norm_num [eps] : 0≤(eps:ℝ))
  have lip := (Real.abs_cos_sub_cos_le ((A.cap p:ℝ)-σ*share p x)
    ((A.cap p:ℝ)-(2*(A.radius:ℝ))*share p x)).trans phase_error
  have final : average x low≤1-Real.cos ((A.cap p:ℝ)-σ*share p x) := by
    linarith only [polynomial,(abs_le.mp lip).2]
  have le (t : Fin 4→Fin 9) : (entry A p t:ℝ)/10000000≤(A.amp p:ℝ)*low t := by
    have rational := (ok.2.2.1 p (flags p ∘ t)).2
    change ((entry A p t : ℤ) : ℚ) / 10000000 ≤ A.amp p * scalar A p (flags p ∘ t) at rational
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_mul,low] using (Rat.cast_le.mpr rational : (↑(_ : ℚ) : ℝ) ≤ ↑(_ : ℚ))
  have avg := average_mono x hx _ _ le
  rw [average_smul] at avg
  exact avg.trans (mul_le_mul_of_nonneg_left final hp)

theorem angular (A : Bank) (ok : Checks A) (σ : ℝ) (close : |σ-2*(A.radius:ℝ)|≤(eps:ℝ)) (x : Fin 9→ℝ) (hx : ∀ i,0≤x i) (one : ∑ i,x i=1) :
    (A.cut:ℝ)/10000000≤∑ p : Fin 36,(A.amp p:ℝ)*(1-Real.cos ((A.cap p:ℝ)-σ*share p x)) := by
  have floor (t : Fin 4→Fin 9) : ((A.cut:ℝ)/10000000:ℝ)≤∑ p,(entry A p t:ℝ)/10000000 := by
    rw [←Finset.sum_div]
    have h : (A.cut:ℝ)≤∑ p,(entry A p t:ℝ) := by exact_mod_cast ok.2.2.2 t
    linarith
  have h := average_mono x hx _ _ floor
  rw [average_const x one,average_sum] at h
  exact h.trans (Finset.sum_le_sum (fun p _ => chord_lower A ok σ close p x hx one))

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic
