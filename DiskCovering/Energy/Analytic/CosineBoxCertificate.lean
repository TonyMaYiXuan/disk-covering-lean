module

public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.Exact.Interval.GapAngleBox
public import DiskCovering.Exact.Interval.BoxSlabLinear
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Energy.Analytic.RadianCosineEnvelope

@[expose] public section

/-! A finite, closed-domain certificate for positive cosine energies.

The input is one shared vector in a rational box and sum slab. Each cosine
phase is an affine function of a contiguous coordinate sum. Rational Taylor
certificates supply the anchor sine and cosine, and a proved curvature bound
supplies an affine lower envelope. A scalar dual multiplier preserves the
single shared sum constraint. A decoded finite binary tree covers the whole
closed domain, including all split planes. No numerical optimizer, externally
verified Boolean, or continuous assertion is stored in the certificate.
-/

namespace DiskCovering.Energy.Analytic.Exact.CosineBoxCertificate
open DiskCovering.Exact.Interval (GapAngleBox boxSlabDualBound boxSlabLinearLower)

open scoped BigOperators
open DiskCovering.Exact.Interval.GapAngleBox

structure TrigRow where
  argument : ℚ
  sine : ℚ
  cosine : ℚ
  deriving DecidableEq, Repr

def epsilon : ℚ := 2 / 10^12

def TrigRow.check (a : TrigRow) : Bool :=
  DiskCovering.Exact.Interval.RationalTrig.checkSinRadian a.argument (a.sine-epsilon) (a.sine+epsilon) &&
  DiskCovering.Exact.Interval.RationalTrig.checkCosRadian a.argument (a.cosine-epsilon) (a.cosine+epsilon)

def tableCheck (table : List TrigRow) : Bool := table.all TrigRow.check

/-- A failed lookup is harmless: a leaf separately checks both membership
in the validated table and equality of the returned argument to its anchor. -/
def rowAt (table : List TrigRow) (q : ℚ) : TrigRow :=
  (table.find? (fun a => a.argument == q)).getD ⟨0,0,0⟩

structure Term where
  first : ℕ
  last : ℕ
  offset : ℚ
  weight : ℚ
  curvature : ℚ
  domainLo : ℚ
  domainHi : ℚ
  deriving DecidableEq, Repr

noncomputable def Term.phase {n : ℕ} (t : Term) (x : Fin n → ℝ) : ℝ :=
  (t.offset : ℝ) - segmentSumR x t.first t.last

noncomputable def energy {n m : ℕ} (terms : Fin m → Term) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (terms j).weight * (1 - Real.cos ((terms j).phase x))

structure Envelope where
  lo : ℚ
  hi : ℚ
  anchor : ℚ
  radius : ℚ
  row : TrigRow
  base : ℚ
  deriving DecidableEq, Repr

def envelope {n : ℕ} (table : List TrigRow) (t : Term)
    (b : GapAngleBox n) (sumLo sumHi : ℚ) : Envelope :=
  let p := pairSegmentBounds b sumLo sumHi t.first t.last
  let lo := t.offset-p.2
  let hi := t.offset-p.1
  let a := (lo+hi)/2
  let h := (hi-lo)/2
  let row := rowAt table a
  ⟨lo, hi, a, h, row,
    1-row.cosine-epsilon-row.sine*a-epsilon*h+t.curvature*h^2/2⟩

def Term.checked {n : ℕ} (table : List TrigRow) (t : Term)
    (b : GapAngleBox n) (sumLo sumHi : ℚ) : Prop :=
  let e := envelope table t b sumLo sumHi
  0 ≤ t.weight ∧ t.curvature ≤ 0 ∧ e.lo ≤ e.hi ∧
  t.domainLo ≤ e.lo ∧ e.hi ≤ t.domainHi ∧
  e.row.argument = e.anchor ∧ e.row ∈ table

instance {n : ℕ} (table : List TrigRow) (t : Term)
    (b : GapAngleBox n) (sumLo sumHi : ℚ) :
    Decidable (t.checked table b sumLo sumHi) := by
  unfold Term.checked
  infer_instance

def constant {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (b : GapAngleBox n) (sumLo sumHi : ℚ) : ℚ :=
  ∑ j, let t := terms j; let e := envelope table t b sumLo sumHi
    t.weight * (e.row.sine*t.offset+e.base)

def coefficient {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (b : GapAngleBox n) (sumLo sumHi : ℚ) (k : Fin n) : ℚ :=
  ∑ j, if (terms j).first ≤ k.val ∧ k.val < (terms j).last then
    -(terms j).weight * (envelope table (terms j) b sumLo sumHi).row.sine else 0

def maxList : List ℚ → ℚ
  | [] => 0
  | a :: tail => max a (maxList tail)

def dualBounds {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (b : GapAngleBox n) (sumLo sumHi : ℚ) : List ℚ :=
  let c := constant table terms b sumLo sumHi
  let g := coefficient table terms b sumLo sumHi
  (0 :: List.ofFn g).map fun lam =>
    boxSlabDualBound c lam sumLo sumHi b.lo b.hi g

def leafBound {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (b : GapAngleBox n) (sumLo sumHi : ℚ) : ℚ :=
  maxList (dualBounds table terms b sumLo sumHi)

def leafCheck {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (b : GapAngleBox n) (sumLo sumHi target : ℚ) : Bool :=
  decide ((∀ j, (terms j).checked table b sumLo sumHi) ∧
    target < leafBound table terms b sumLo sumHi)

/-- Eager endpoint arrays prevent nested interval contractions from
recomputing all ancestor coordinates at every access. -/
def materializeBox {n : ℕ} (b : GapAngleBox n) : GapAngleBox n :=
  let lower := Array.ofFn b.lo
  let upper := Array.ofFn b.hi
  ⟨fun i => lower[i.val]'(by simp [lower]),
   fun i => upper[i.val]'(by simp [upper])⟩

theorem materializeBox_eq {n : ℕ} (b : GapAngleBox n) : materializeBox b = b := by
  cases b
  simp [materializeBox]

def leafCheckCached {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (b : GapAngleBox n) (sumLo sumHi target : ℚ) : Bool :=
  let envelopes := Array.ofFn (fun j : Fin m =>
    envelope table (terms j) b sumLo sumHi)
  let e (j : Fin m) : Envelope := envelopes[j.val]'(by simp [envelopes])
  let c : ℚ := ∑ j, let t := terms j
    t.weight * ((e j).row.sine*t.offset+(e j).base)
  let coefficients := Array.ofFn (fun k : Fin n =>
    ∑ j, if (terms j).first ≤ k.val ∧ k.val < (terms j).last then
      -(terms j).weight * (e j).row.sine else 0)
  let g (k : Fin n) : ℚ := coefficients[k.val]'(by simp [coefficients])
  let bound := maxList ((0 :: List.ofFn g).map fun lam =>
    boxSlabDualBound c lam sumLo sumHi b.lo b.hi g)
  let valid : Prop := ∀ j : Fin m,
    let t := terms j
    let v := e j
    0 ≤ t.weight ∧ t.curvature ≤ 0 ∧ v.lo ≤ v.hi ∧
    t.domainLo ≤ v.lo ∧ v.hi ≤ t.domainHi ∧
    v.row.argument = v.anchor ∧ v.row ∈ table
  decide (valid ∧ target < bound)

theorem leafCheckCached_eq {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (b : GapAngleBox n) (sumLo sumHi target : ℚ) :
    leafCheckCached table terms b sumLo sumHi target =
      leafCheck table terms b sumLo sumHi target := by
  have hcoeff : coefficient table terms b sumLo sumHi = (fun k : Fin n =>
      ∑ j, if (terms j).first ≤ k.val ∧ k.val < (terms j).last then
        -(terms j).weight * (envelope table (terms j) b sumLo sumHi).row.sine else 0) := by
    funext k
    rfl
  simp [leafCheckCached, leafCheck, Term.checked, leafBound, dualBounds, constant, hcoeff]

@[csimp] theorem leafCheck_eq_cached : @leafCheck = @leafCheckCached := by
  funext n m table terms b sumLo sumHi target
  exact (leafCheckCached_eq table terms b sumLo sumHi target).symm

private theorem table_sound {table : List TrigRow} (h : tableCheck table = true)
    {a : TrigRow} (ha : a ∈ table) :
    (a.sine-epsilon : ℚ) ≤ Real.sin a.argument ∧
      Real.sin a.argument ≤ (a.sine+epsilon : ℚ) ∧
    (a.cosine-epsilon : ℚ) ≤ Real.cos a.argument ∧
      Real.cos a.argument ≤ (a.cosine+epsilon : ℚ) := by
  have ha' : a.check = true := (List.all_eq_true.mp h) a ha
  have hs := DiskCovering.Exact.Interval.RationalTrig.sinRadianBounds_sound a.argument
    (a.sine-epsilon) (a.sine+epsilon) ((Bool.and_eq_true_iff).mp ha').1
  have hc := DiskCovering.Exact.Interval.RationalTrig.cosRadianBounds_sound a.argument
    (a.cosine-epsilon) (a.cosine+epsilon) ((Bool.and_eq_true_iff).mp ha').2
  exact ⟨hs.1,hs.2,hc.1,hc.2⟩

private theorem phase_bounds {n : ℕ} (table : List TrigRow) (t : Term)
    (b : GapAngleBox n) (sumLo sumHi : ℚ) {x : Fin n → ℝ}
    (hbox : b.Contains x) (hlo : (sumLo : ℝ) ≤ ∑ k, x k)
    (hhi : (∑ k, x k) ≤ (sumHi : ℝ)) :
    ((envelope table t b sumLo sumHi).lo : ℝ) ≤ t.phase x ∧
      t.phase x ≤ ((envelope table t b sumLo sumHi).hi : ℝ) := by
  have hp := segment_bounds_of_box_sum b sumLo sumHi x t.first t.last
    hbox hlo hhi
  dsimp [envelope, Term.phase]
  push_cast
  constructor <;> linarith [hp.1,hp.2]

private theorem term_envelope_sound {n : ℕ} (table : List TrigRow)
    (t : Term) (b : GapAngleBox n) (sumLo sumHi : ℚ)
    (htable : tableCheck table = true)
    (hcheck : t.checked table b sumLo sumHi)
    (hcurv : ∀ y ∈ Set.Icc (t.domainLo : ℝ) t.domainHi,
      (t.curvature : ℝ) ≤ Real.cos y)
    {x : Fin n → ℝ} (hbox : b.Contains x)
    (hlo : (sumLo : ℝ) ≤ ∑ k, x k) (hhi : (∑ k, x k) ≤ (sumHi : ℝ)) :
    let e := envelope table t b sumLo sumHi
    (e.row.sine : ℝ) * t.phase x + e.base ≤ 1 - Real.cos (t.phase x) := by
  let e := envelope table t b sumLo sumHi
  change (e.row.sine : ℝ) * t.phase x + (e.base : ℝ) ≤ _
  rcases hcheck with ⟨hw,hm,heord,hdlo,hdhi,harg,hmem⟩
  have hp := phase_bounds table t b sumLo sumHi hbox hlo hhi
  change (e.lo : ℝ) ≤ t.phase x ∧ t.phase x ≤ (e.hi : ℝ) at hp
  have hs := table_sound htable hmem
  have hargR : (e.row.argument : ℝ) = (e.anchor : ℝ) := by exact_mod_cast harg
  rw [hargR] at hs
  have hloR : (e.lo : ℝ) ≤ (e.hi : ℝ) := by exact_mod_cast heord
  have hanchor : (e.anchor : ℝ) = ((e.lo : ℝ)+(e.hi : ℝ))/2 := by
    simp [e, envelope]
  have hradius : (e.radius : ℝ) = ((e.hi : ℝ)-(e.lo : ℝ))/2 := by
    simp [e, envelope]
  have ha0 : (e.lo : ℝ) ≤ e.anchor := by rw [hanchor]; linarith
  have ha1 : (e.anchor : ℝ) ≤ e.hi := by rw [hanchor]; linarith
  have hh0 : (0 : ℝ) ≤ e.radius := by rw [hradius]; linarith
  have hdist : |t.phase x - (e.anchor : ℝ)| ≤ e.radius := by
    rw [abs_le, hanchor, hradius]
    constructor <;> linarith [hp.1,hp.2]
  have hcurv' : ∀ y ∈ Set.Icc (e.lo : ℝ) e.hi,
      (t.curvature : ℝ) ≤ Real.cos y := by
    intro y hy
    apply hcurv y
    have hl : (t.domainLo : ℝ) ≤ e.lo := by exact_mod_cast hdlo
    have hh : (e.hi : ℝ) ≤ t.domainHi := by exact_mod_cast hdhi
    exact ⟨hl.trans hy.1,hy.2.trans hh⟩
  have heps : (0 : ℝ) ≤ epsilon := by norm_num [epsilon]
  have hslope : |Real.sin (e.anchor : ℝ)-(e.row.sine : ℝ)| ≤ epsilon := by
    rw [abs_le]
    push_cast at hs
    constructor <;> linarith [hs.1,hs.2.1]
  have hfl : (1-e.row.cosine-epsilon : ℚ) ≤
      1 - Real.cos (e.anchor : ℝ) := by
    push_cast at hs ⊢
    linarith [hs.2.2.2]
  have hmR : (t.curvature : ℝ) ≤ 0 := by exact_mod_cast hm
  have hb := DiskCovering.Energy.Analytic.RadianCosineEnvelope.affine_lower_bound
    ha0 ha1 hp.1 hp.2 hcurv' hh0 hdist hfl hslope heps hmR
  convert hb using 1
  simp [e, envelope]

private theorem segment_sum_explicit {n : ℕ} (x : Fin n → ℝ) (i j : ℕ) :
    segmentSumR x i j = ∑ k, if i ≤ k.val ∧ k.val < j then x k else 0 := rfl

private theorem affine_sum_identity {n m : ℕ} (table : List TrigRow)
    (terms : Fin m → Term) (b : GapAngleBox n) (sumLo sumHi : ℚ)
    (x : Fin n → ℝ) :
    (constant table terms b sumLo sumHi : ℝ) +
      (∑ k, (coefficient table terms b sumLo sumHi k : ℝ) * x k) =
    ∑ j, ((terms j).weight : ℝ) *
      (((envelope table (terms j) b sumLo sumHi).row.sine : ℝ) *
        (terms j).phase x + (envelope table (terms j) b sumLo sumHi).base) := by
  have hcoeff (k : Fin n) :
      (coefficient table terms b sumLo sumHi k : ℝ) =
      ∑ j, if (terms j).first ≤ k.val ∧ k.val < (terms j).last then
        -((terms j).weight : ℝ) *
          (envelope table (terms j) b sumLo sumHi).row.sine else 0 := by
    simp only [coefficient, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> push_cast <;> rfl
  have hconst : (constant table terms b sumLo sumHi : ℝ) =
      ∑ j, ((terms j).weight : ℝ) *
        (((envelope table (terms j) b sumLo sumHi).row.sine : ℝ) *
          (terms j).offset + (envelope table (terms j) b sumLo sumHi).base) := by
    simp [constant]
  rw [hconst]
  simp_rw [hcoeff, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hmasked :
      (∑ k, (if (terms j).first ≤ k.val ∧ k.val < (terms j).last then
        -((terms j).weight : ℝ) *
          (envelope table (terms j) b sumLo sumHi).row.sine else 0) * x k) =
      -((terms j).weight : ℝ) *
          (envelope table (terms j) b sumLo sumHi).row.sine *
        segmentSumR x (terms j).first (terms j).last := by
    rw [segment_sum_explicit, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs <;> ring
  rw [hmasked]
  simp only [Term.phase]
  ring

private theorem affine_sum_sound {n m : ℕ} (table : List TrigRow)
    (terms : Fin m → Term) (b : GapAngleBox n) (sumLo sumHi : ℚ)
    (htable : tableCheck table = true)
    (hcheck : ∀ j, (terms j).checked table b sumLo sumHi)
    (hcurv : ∀ j y, y ∈ Set.Icc ((terms j).domainLo : ℝ) (terms j).domainHi →
      ((terms j).curvature : ℝ) ≤ Real.cos y)
    {x : Fin n → ℝ} (hbox : b.Contains x)
    (hlo : (sumLo : ℝ) ≤ ∑ k, x k) (hhi : (∑ k, x k) ≤ (sumHi : ℝ)) :
    (constant table terms b sumLo sumHi : ℝ) +
      (∑ k, (coefficient table terms b sumLo sumHi k : ℝ) * x k) ≤ energy terms x := by
  rw [affine_sum_identity]
  apply Finset.sum_le_sum
  intro j hj
  have hw : (0 : ℝ) ≤ (terms j).weight := by
    exact_mod_cast (hcheck j).1
  exact mul_le_mul_of_nonneg_left
    (term_envelope_sound table (terms j) b sumLo sumHi htable
      (hcheck j) (hcurv j) hbox hlo hhi) hw

@[simp] private theorem cast_min_rat (a b : ℚ) :
    ((min a b : ℚ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (by exact_mod_cast h')]

private theorem cast_dualBound {n : ℕ}
    (c lam sumLo sumHi : ℚ) (lo hi coeff : Fin n → ℚ) :
    ((boxSlabDualBound c lam sumLo sumHi lo hi coeff : ℚ) : ℝ) =
    boxSlabDualBound (c : ℝ) (lam : ℝ) (sumLo : ℝ) (sumHi : ℝ)
      (fun i => (lo i : ℝ)) (fun i => (hi i : ℝ)) (fun i => (coeff i : ℝ)) := by
  unfold boxSlabDualBound
  by_cases h : 0 ≤ lam
  · have hr : (0 : ℝ) ≤ lam := by exact_mod_cast h
    simp [h,hr]
  · have hr : ¬ (0 : ℝ) ≤ lam := by exact_mod_cast h
    simp [h,hr]

private theorem maxList_sound (xs : List ℚ) {v : ℝ}
    (hzero : 0 ≤ v) (hall : ∀ a ∈ xs, (a : ℝ) ≤ v) : (maxList xs : ℝ) ≤ v := by
  induction xs with
  | nil => simpa [maxList] using hzero
  | cons a tail ih =>
      have ha : (a : ℝ) ≤ v := hall a (by simp)
      have ht : (maxList tail : ℝ) ≤ v := ih (fun z hz => hall z (by simp [hz]))
      have hcast : ((max a (maxList tail) : ℚ) : ℝ) =
          max (a : ℝ) (maxList tail : ℝ) := by
        by_cases h : a ≤ maxList tail
        · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
        · have h' : maxList tail ≤ a := le_of_not_ge h
          rw [max_eq_left h', max_eq_left (by exact_mod_cast h')]
      simpa [maxList,hcast] using max_le ha ht

theorem leaf_sound {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (b : GapAngleBox n) (sumLo sumHi target : ℚ)
    (htable : tableCheck table = true)
    (hcheck : leafCheck table terms b sumLo sumHi target = true)
    (hcurv : ∀ j y, y ∈ Set.Icc ((terms j).domainLo : ℝ) (terms j).domainHi →
      ((terms j).curvature : ℝ) ≤ Real.cos y)
    {x : Fin n → ℝ} (hbox : b.Contains x)
    (hlo : (sumLo : ℝ) ≤ ∑ k, x k) (hhi : (∑ k, x k) ≤ (sumHi : ℝ)) :
    (target : ℝ) < energy terms x := by
  obtain ⟨hterms,hlower⟩ := of_decide_eq_true hcheck
  have haff := affine_sum_sound table terms b sumLo sumHi htable hterms hcurv hbox hlo hhi
  have hnonneg : 0 ≤ energy terms x := by
    apply Finset.sum_nonneg
    intro j hj
    have hw : (0 : ℝ) ≤ (terms j).weight := by exact_mod_cast (hterms j).1
    exact mul_nonneg hw (sub_nonneg.mpr (Real.cos_le_one _))
  have hbound : (leafBound table terms b sumLo sumHi : ℝ) ≤ energy terms x := by
    apply maxList_sound _ hnonneg
    intro z hz
    rcases List.mem_map.mp hz with ⟨lam,hlam,rfl⟩
    rw [cast_dualBound]
    exact (boxSlabLinearLower _ _ _ _ _ _ _ x
      (fun k => (hbox k).1) (fun k => (hbox k).2) hlo hhi).trans haff
  exact (show (target : ℝ) < leafBound table terms b sumLo sumHi by
    exact_mod_cast hlower).trans_le hbound

inductive Tree (n : ℕ) where
  | leaf : Tree n
  | split : Fin n → Tree n → Tree n → Tree n
  deriving Repr

def leftBox {n : ℕ} (b : GapAngleBox n) (i : Fin n) : GapAngleBox n :=
  b.left i ((b.lo i + b.hi i) / 2)

def rightBox {n : ℕ} (b : GapAngleBox n) (i : Fin n) : GapAngleBox n :=
  b.right i ((b.lo i + b.hi i) / 2)

theorem split_covers {n : ℕ} (b : GapAngleBox n) (i : Fin n)
    {x : Fin n → ℝ} (hx : b.Contains x) :
    (leftBox b i).Contains x ∨ (rightBox b i).Contains x :=
  b.split_covers i ((b.lo i + b.hi i) / 2) hx

def Tree.check {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (sumLo sumHi target : ℚ) : Tree n → GapAngleBox n → Bool
  | .leaf,b => match tightenOnce? b sumLo sumHi with
    | none => true
    | some tight => leafCheck table terms tight sumLo sumHi target
  | .split i l r,b => match tightenOnce? b sumLo sumHi with
    | none => true
    | some tight =>
      l.check table terms sumLo sumHi target (leftBox tight i) &&
      r.check table terms sumLo sumHi target (rightBox tight i)

def Tree.checkCached {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (sumLo sumHi target : ℚ) : Tree n → GapAngleBox n → Bool
  | .leaf,b => match tightenOnce? b sumLo sumHi with
    | none => true
    | some tight => leafCheckCached table terms (materializeBox tight) sumLo sumHi target
  | .split i l r,b => match tightenOnce? b sumLo sumHi with
    | none => true
    | some tight =>
      let cached := materializeBox tight
      l.checkCached table terms sumLo sumHi target (leftBox cached i) &&
      r.checkCached table terms sumLo sumHi target (rightBox cached i)

theorem Tree.checkCached_eq {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (sumLo sumHi target : ℚ) (tree : Tree n) (b : GapAngleBox n) :
    tree.checkCached table terms sumLo sumHi target b =
      tree.check table terms sumLo sumHi target b := by
  induction tree generalizing b with
  | leaf =>
    cases ht : tightenOnce? b sumLo sumHi with
    | none => simp [Tree.checkCached, Tree.check, ht]
    | some tight => simp [Tree.checkCached, Tree.check, ht, materializeBox_eq, leafCheckCached_eq]
  | split i l r ihl ihr =>
    cases ht : tightenOnce? b sumLo sumHi with
    | none => simp [Tree.checkCached, Tree.check, ht]
    | some tight => simp [Tree.checkCached, Tree.check, ht, materializeBox_eq, ihl, ihr]

@[csimp] theorem Tree.check_eq_cached : @Tree.check = @Tree.checkCached := by
  funext n m table terms sumLo sumHi target tree b
  exact (Tree.checkCached_eq table terms sumLo sumHi target tree b).symm

/-- Every split keeps both closed children; a rejected box is used only
through the already proved box-and-slab emptiness theorem. -/
theorem Tree.sound {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (sumLo sumHi target : ℚ) (tree : Tree n)
    (htable : tableCheck table = true)
    (hcurv : ∀ j y, y ∈ Set.Icc ((terms j).domainLo : ℝ) (terms j).domainHi →
      ((terms j).curvature : ℝ) ≤ Real.cos y) :
    ∀ (b : GapAngleBox n), tree.check table terms sumLo sumHi target b = true →
      ∀ x : Fin n → ℝ, b.Contains x →
        (sumLo : ℝ) ≤ ∑ k, x k → (∑ k, x k) ≤ (sumHi : ℝ) →
        (target : ℝ) < energy terms x := by
  induction tree with
  | leaf =>
    intro b hc x hx hsl hsh
    cases ht : tightenOnce? b sumLo sumHi with
    | none => exact False.elim ((tightenOnce_none_empty ht) ⟨x,hx,hsl,hsh⟩)
    | some tight =>
      have hleaf : leafCheck table terms tight sumLo sumHi target = true := by
        simpa [Tree.check,ht] using hc
      exact leaf_sound table terms tight sumLo sumHi target htable hleaf hcurv
        (tightenOnce_sound ht hx hsl hsh) hsl hsh
  | split i l r ihl ihr =>
    intro b hc x hx hsl hsh
    cases ht : tightenOnce? b sumLo sumHi with
    | none => exact False.elim ((tightenOnce_none_empty ht) ⟨x,hx,hsl,hsh⟩)
    | some tight =>
      have hc' : l.check table terms sumLo sumHi target (leftBox tight i) = true ∧
          r.check table terms sumLo sumHi target (rightBox tight i) = true := by
        simpa [Tree.check,ht] using ((Bool.and_eq_true_iff).mp
          (show l.check table terms sumLo sumHi target (leftBox tight i) &&
            r.check table terms sumLo sumHi target (rightBox tight i) = true by
              simpa [Tree.check,ht] using hc))
      rcases split_covers tight i (tightenOnce_sound ht hx hsl hsh) with hl | hr
      · exact ihl (leftBox tight i) hc'.1 x hl hsl hsh
      · exact ihr (rightBox tight i) hc'.2 x hr hsl hsh

/-- Postorder stack decoder. `0` is a leaf; `k+1` joins two children along
axis `k`. Out-of-range symbols, underflow, and unused stack entries fail. -/
def decodeStep {n : ℕ} (state : Option (List (Tree n))) (c : Char) :
    Option (List (Tree n)) := do
  let stack ← state
  if c == '0' then return .leaf :: stack
  else
    let v := c.toNat
    if h : 49 ≤ v ∧ v < 49+n then
      match stack with
      | right :: left :: rest =>
        return .split ⟨v-49,by omega⟩ left right :: rest
      | _ => none
    else none

def decode {n : ℕ} (code : String) : Option (Tree n) :=
  match code.toList.foldl decodeStep (some []) with
  | some [tree] => some tree
  | _ => none

def check {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (initial : GapAngleBox n) (sumLo sumHi target : ℚ) (code : String) : Bool :=
  tableCheck table && match decode (n:=n) code with
    | none => false
    | some tree => tree.check table terms sumLo sumHi target initial

theorem sound {n m : ℕ} (table : List TrigRow) (terms : Fin m → Term)
    (initial : GapAngleBox n) (sumLo sumHi target : ℚ) (code : String)
    (hc : check table terms initial sumLo sumHi target code = true)
    (hcurv : ∀ j y, y ∈ Set.Icc ((terms j).domainLo : ℝ) (terms j).domainHi →
      ((terms j).curvature : ℝ) ≤ Real.cos y)
    {x : Fin n → ℝ} (hx : initial.Contains x)
    (hlo : (sumLo : ℝ) ≤ ∑ k, x k) (hhi : (∑ k, x k) ≤ (sumHi : ℝ)) :
    (target : ℝ) < energy terms x := by
  unfold check at hc
  have hc' := (Bool.and_eq_true_iff).mp hc
  cases hd : decode (n:=n) code with
  | none => simp [hd] at hc
  | some tree =>
    have ht : tree.check table terms sumLo sumHi target initial = true := by
      simpa [hd] using hc'.2
    exact tree.sound table terms sumLo sumHi target hc'.1 hcurv initial ht x hx hlo hhi

/-- Direct `O(1)` grid-indexed trigonometric row table. The small grid index
is derived, not an independent witness: a zero entry means absent, every
present entry is checked once by `Lookup.check`, and even a malformed index
cannot return a row at a different rational angle. -/
structure Lookup where
  rows : Array TrigRow
  index : Array Nat
  scale : ℕ

def Lookup.find? (t : Lookup) (q : ℚ) : Option TrigRow := do
  let key ← t.index[((q*t.scale).num.toNat)]?
  if key = 0 then none else do
    let row ← t.rows[key-1]?
    if row.argument = q then some row else none

def Lookup.check (t : Lookup) : Bool :=
  t.rows.toList.all (fun row => decide (t.find? row.argument = some row))

theorem Lookup.find?_some {t : Lookup} {q : ℚ} {row : TrigRow}
    (h : t.find? q = some row) : row ∈ t.rows.toList ∧ row.argument = q := by
  unfold Lookup.find? at h
  cases hk : t.index[((q*t.scale).num.toNat)]? with
  | none => simp [hk] at h
  | some key =>
      by_cases hz : key = 0
      · simp [hk,hz] at h
      · cases hr : t.rows[key-1]? with
        | none => simp [hk,hz,hr] at h
        | some found =>
            by_cases ha : found.argument = q
            · have he : found = row := by simpa [hk,hz,hr,ha] using h
              subst row
              exact ⟨by simpa using (Array.mem_of_getElem? hr),ha⟩
            · simp [hk,hz,hr,ha] at h

theorem Lookup.find?_iff {t : Lookup} (ht : t.check = true)
    (q : ℚ) (row : TrigRow) :
    t.find? q = some row ↔ row.argument = q ∧ row ∈ t.rows.toList := by
  constructor
  · intro h
    exact ⟨(Lookup.find?_some h).2,(Lookup.find?_some h).1⟩
  · rintro ⟨ha,hm⟩
    have hc : t.find? row.argument = some row :=
      of_decide_eq_true ((List.all_eq_true.mp ht) row hm)
    simpa only [ha] using hc

theorem Lookup.find?_eq {t : Lookup} (ht : t.check = true) (q : ℚ) :
    t.find? q = t.rows.toList.find? (fun row => row.argument == q) := by
  cases h : t.rows.toList.find? (fun row => row.argument == q) with
  | none =>
      cases hf : t.find? q with
      | none => rfl
      | some row =>
          have hs := Lookup.find?_some hf
          have hn := List.find?_eq_none.mp h row hs.1
          simp [hs.2] at hn
  | some row =>
      apply (Lookup.find?_iff ht q row).mpr
      exact ⟨by simpa using (List.find?_some h),List.mem_of_find?_eq_some h⟩

def Lookup.rowAt (t : Lookup) (q : ℚ) : TrigRow :=
  (t.find? q).getD ⟨0,0,0⟩

theorem Lookup.rowAt_eq {t : Lookup} (ht : t.check = true) (q : ℚ) :
    t.rowAt q = CosineBoxCertificate.rowAt t.rows.toList q := by
  unfold Lookup.rowAt CosineBoxCertificate.rowAt
  rw [Lookup.find?_eq ht]

def makeLookup (rows : Array TrigRow) (scale limit : Nat) : Lookup :=
  let index := (List.range rows.size).foldl (fun index i =>
    let key := ((rows.getD i ⟨0,0,0⟩).argument*scale).num.toNat
    index.set! key (i+1)) (Array.replicate limit 0)
  ⟨rows,index,scale⟩

def Lookup.envelope (lookup : Lookup) {n : ℕ} (t : Term)
    (b : GapAngleBox n) (sumLo sumHi : ℚ) : Envelope :=
  let p := pairSegmentBounds b sumLo sumHi t.first t.last
  let lo := t.offset-p.2
  let hi := t.offset-p.1
  let a := (lo+hi)/2
  let h := (hi-lo)/2
  let row := lookup.rowAt a
  ⟨lo,hi,a,h,row,
    1-row.cosine-epsilon-row.sine*a-epsilon*h+t.curvature*h^2/2⟩

theorem Lookup.envelope_eq (lookup : Lookup) (hc : lookup.check = true)
    {n : ℕ} (t : Term) (b : GapAngleBox n) (sumLo sumHi : ℚ) :
    lookup.envelope t b sumLo sumHi =
      CosineBoxCertificate.envelope lookup.rows.toList t b sumLo sumHi := by
  simp only [Lookup.envelope,CosineBoxCertificate.envelope,Lookup.rowAt_eq hc]

def Lookup.leafCheck (lookup : Lookup) {n m : ℕ} (terms : Fin m → Term)
    (b : GapAngleBox n) (sumLo sumHi target : ℚ) : Bool :=
  let envelopes := Array.ofFn (fun j : Fin m => lookup.envelope (terms j) b sumLo sumHi)
  let e (j : Fin m) : Envelope := envelopes[j.val]'(by simp [envelopes])
  let c : ℚ := ∑ j, let t := terms j
    t.weight*((e j).row.sine*t.offset+(e j).base)
  let coefficients := Array.ofFn (fun k : Fin n =>
    ∑ j, if (terms j).first ≤ k.val ∧ k.val < (terms j).last then
      -(terms j).weight*(e j).row.sine else 0)
  let g (k : Fin n) : ℚ := coefficients[k.val]'(by simp [coefficients])
  let bound := maxList ((0 :: List.ofFn g).map fun lam =>
    boxSlabDualBound c lam sumLo sumHi b.lo b.hi g)
  let valid : Prop := ∀ j : Fin m,
    let t := terms j
    let v := e j
    0 ≤ t.weight ∧ t.curvature ≤ 0 ∧ v.lo ≤ v.hi ∧
      t.domainLo ≤ v.lo ∧ v.hi ≤ t.domainHi ∧
      lookup.find? v.anchor = some v.row
  decide (valid ∧ target < bound)

theorem Lookup.leafCheck_eq_cached (lookup : Lookup) (hc : lookup.check = true)
    {n m : ℕ} (terms : Fin m → Term) (b : GapAngleBox n)
    (sumLo sumHi target : ℚ) :
    lookup.leafCheck terms b sumLo sumHi target =
      leafCheckCached lookup.rows.toList terms b sumLo sumHi target := by
  simp only [Lookup.leafCheck,leafCheckCached,Lookup.envelope_eq lookup hc,Lookup.find?_iff hc]

theorem Lookup.leafCheck_eq (lookup : Lookup) (hc : lookup.check = true)
    {n m : ℕ} (terms : Fin m → Term) (b : GapAngleBox n)
    (sumLo sumHi target : ℚ) :
    lookup.leafCheck terms b sumLo sumHi target =
      CosineBoxCertificate.leafCheck lookup.rows.toList terms b sumLo sumHi target :=
  (lookup.leafCheck_eq_cached hc terms b sumLo sumHi target).trans
    (leafCheckCached_eq lookup.rows.toList terms b sumLo sumHi target)

def Lookup.treeCheck (lookup : Lookup) {n m : ℕ} (terms : Fin m → Term)
    (sumLo sumHi target : ℚ) : Tree n → GapAngleBox n → Bool
  | .leaf,b => match tightenOnce? b sumLo sumHi with
    | none => true
    | some tight => lookup.leafCheck terms (materializeBox tight) sumLo sumHi target
  | .split i l r,b => match tightenOnce? b sumLo sumHi with
    | none => true
    | some tight =>
      let cached := materializeBox tight
      lookup.treeCheck terms sumLo sumHi target l (leftBox cached i) &&
      lookup.treeCheck terms sumLo sumHi target r (rightBox cached i)

theorem Lookup.treeCheck_eq_cached (lookup : Lookup) (hc : lookup.check = true)
    {n m : ℕ} (terms : Fin m → Term) (sumLo sumHi target : ℚ)
    (tree : Tree n) (b : GapAngleBox n) :
    lookup.treeCheck terms sumLo sumHi target tree b =
      tree.checkCached lookup.rows.toList terms sumLo sumHi target b := by
  induction tree generalizing b with
  | leaf =>
      cases ht : tightenOnce? b sumLo sumHi with
      | none => simp [Lookup.treeCheck,Tree.checkCached,ht]
      | some tight => simp [Lookup.treeCheck,Tree.checkCached,ht,Lookup.leafCheck_eq_cached lookup hc]
  | split i l r ihl ihr =>
      cases ht : tightenOnce? b sumLo sumHi with
      | none => simp [Lookup.treeCheck,Tree.checkCached,ht]
      | some tight => simp [Lookup.treeCheck,Tree.checkCached,ht,ihl,ihr]

theorem Lookup.treeCheck_eq (lookup : Lookup) (hc : lookup.check = true)
    {n m : ℕ} (terms : Fin m → Term) (sumLo sumHi target : ℚ)
    (tree : Tree n) (b : GapAngleBox n) :
    lookup.treeCheck terms sumLo sumHi target tree b =
      tree.check lookup.rows.toList terms sumLo sumHi target b :=
  (lookup.treeCheck_eq_cached hc terms sumLo sumHi target tree b).trans
    (tree.checkCached_eq lookup.rows.toList terms sumLo sumHi target b)

end DiskCovering.Energy.Analytic.Exact.CosineBoxCertificate
