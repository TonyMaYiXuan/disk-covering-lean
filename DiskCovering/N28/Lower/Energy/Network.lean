module

public import DiskCovering.N28.Lower.Energy.SignedFace
public import DiskCovering.N28.Lower.Energy.AnchorGaps
public import Mathlib.Data.List.OfFn
public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.N28.Lower.Energy.SupportedSchur
public import DiskCovering.N28.Lower.NativeKernel

@[expose] public section

/-! Signed polygon areas and original rod lengths are evaluated at one common
point assignment. A nonnegative Hermitian form and a negative total price exclude every
assignment satisfying these geometric inequalities. -/
namespace DiskCovering.N28.Lower.Energy.Area.Network
open Root (upperRadiusQ)
open Geometry.Basic (cross length sqNorm)

open DiskCovering.N28.Lower.Energy.Area.Forms DiskCovering.N28.Lower.Energy.Area.IntegerGram
open scoped BigOperators

abbrev U : ℚ := DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal

abbrev Site := Fin 86

structure Arc where
  i : Site
  j : Site
  sign : Int
  deriving DecidableEq

noncomputable def area (arcs : List Arc) (z : Site → Point) : ℝ :=
  (arcs.map fun a => (a.sign : ℝ)*cross (z a.i) (z a.j)).sum / 2

def turns (arcs : List Arc) (c : Int) : List (Term 86) :=
  arcs.map fun a => .turn a.i a.j (-c * a.sign)

noncomputable def energy (ts : List (Term 86)) (z : Site → Point) : ℝ :=
  (ts.map (Forms.Term.energy z)).sum

theorem turns_energy (arcs : List Arc) (c : Int) (z : Site → Point) :
    energy (turns arcs c) z = 4*(c : ℝ)*area arcs z := by
  induction arcs with
  | nil => simp [energy,turns,area]
  | cons a as ih =>
    change Forms.Term.energy z (.turn a.i a.j (-c*a.sign)) + energy (turns as c) z = _
    rw [ih]
    simp only [area, List.map_cons, List.sum_cons, Forms.Term.energy, Int.cast_mul, Int.cast_neg]
    ring

noncomputable def chordSum (arcs : List Arc) (z : Site → Point) : ℝ :=
  (arcs.map fun a => sqDist (z a.i) (z a.j)).sum

def chordTerms (arcs : List Arc) (w : Int) : List (Term 86) :=
  arcs.map fun a => .edge a.i a.j w

theorem chord_energy (arcs : List Arc) (w : Int) (z : Site → Point) :
    energy (chordTerms arcs w) z = (w:ℝ)*chordSum arcs z := by
  induction arcs with
  | nil => simp [energy,chordTerms,chordSum]
  | cons a as ih =>
    change Forms.Term.energy z (.edge a.i a.j w) + energy (chordTerms as w) z = _
    rw [ih]
    simp [Forms.Term.energy,chordSum,mul_add]

theorem energy_append (a b : List (Term 86)) (z : Site → Point) :
    energy (a++b) z = energy a z + energy b z := by simp [energy]

structure Adjustment where
  i : Site
  j : Site
  weight : ℚ
  allowance : ℚ
  part : Nat
  coefficient : Int

def Adjustment.term (a : Adjustment) : Term 86 := .edge a.i a.j a.coefficient
def Adjustment.price (a : Adjustment) : ℚ := (a.part:ℚ)*a.allowance
noncomputable def Adjustment.excess (a : Adjustment) (z : Site → Point) : ℝ :=
  max 0 ((a.weight:ℝ)*sqDist (z a.i) (z a.j) - (a.allowance:ℝ)*(U:ℝ)^2)
def Adjustment.ok (w : Nat) (a : Adjustment) : Bool := decide
  (a.part ≤ w ∧ (a.coefficient:ℚ) ≤ 4*a.weight*(a.part:ℚ))

private theorem adjustment_paid (w : Nat) (a : Adjustment) (z : Site → Point)
    (h : a.ok w = true) : Forms.Term.energy z a.term ≤
      4*((w:ℝ)*a.excess z + (a.price:ℝ)*(U:ℝ)^2) := by
  obtain ⟨ht,hc⟩ := of_decide_eq_true (p := a.part ≤ w ∧
    (a.coefficient:ℚ) ≤ 4*a.weight*(a.part:ℚ)) h
  have hcoef : (a.coefficient:ℝ) ≤ 4*(a.weight:ℝ)*(a.part:ℝ) := by exact_mod_cast hc
  have h0 : 0 ≤ sqDist (z a.i) (z a.j) := by unfold sqDist; positivity
  have h1 := mul_le_mul_of_nonneg_right hcoef h0
  have h2 := mul_le_mul_of_nonneg_left
    (le_max_right 0 ((a.weight:ℝ)*sqDist (z a.i) (z a.j)-(a.allowance:ℝ)*(U:ℝ)^2))
    (show 0 ≤ (a.part:ℝ) by positivity)
  have h3 := mul_le_mul_of_nonneg_right (show (a.part:ℝ) ≤ w by exact_mod_cast ht)
    (le_max_left 0 ((a.weight:ℝ)*sqDist (z a.i) (z a.j)-(a.allowance:ℝ)*(U:ℝ)^2))
  simp only [Adjustment.term,Forms.Term.energy,Adjustment.price,Rat.cast_mul,Rat.cast_natCast,Adjustment.excess]
  linarith only [h1,h2,h3]

private theorem adjustment_list (as : List Adjustment) (w : Nat) (z : Site → Point)
    (h : ∀ a ∈ as, a.ok w = true) : energy (as.map Adjustment.term) z ≤
    4*((w:ℝ)*(as.map (fun a => a.excess z)).sum + ((as.map Adjustment.price).sum:ℝ)*(U:ℝ)^2) := by
  induction as with
  | nil => simp [energy]
  | cons a as ih =>
    have hp := adjustment_paid w a z (h a List.mem_cons_self)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    change Forms.Term.energy z a.term + energy (as.map Adjustment.term) z ≤ _
    simp only [List.map_cons,List.sum_cons,Rat.cast_add]
    linarith

/-- A compulsory signed edge term of a polygon tangent inequality. -/
structure WeightedEdge where
  i : Site
  j : Site
  weight : ℚ
  coefficient : Int

def WeightedEdge.term (e : WeightedEdge) : Term 86 := .edge e.i e.j e.coefficient
noncomputable def WeightedEdge.value (z : Site → Point) (e : WeightedEdge) : ℝ :=
  (e.weight:ℝ)*sqDist (z e.i) (z e.j)
def WeightedEdge.ok (w : Nat) (e : WeightedEdge) : Bool :=
  decide ((e.coefficient:ℚ) ≤ 4*(w:ℚ)*e.weight)

theorem compulsory (es : List WeightedEdge) (w : Nat) (z : Site → Point)
    (ok : ∀ e ∈ es,e.ok w = true) : energy (es.map WeightedEdge.term) z ≤
    4*(w:ℝ)*(es.map (WeightedEdge.value z)).sum := by
  induction es with
  | nil => simp [energy]
  | cons e es ih =>
    have hc : (e.coefficient:ℚ) ≤ 4*(w:ℚ)*e.weight := of_decide_eq_true (ok e List.mem_cons_self)
    have hr : (e.coefficient:ℝ) ≤ 4*(w:ℝ)*(e.weight:ℝ) := by exact_mod_cast hc
    have hp := mul_le_mul_of_nonneg_right hr (show 0 ≤ sqDist (z e.i) (z e.j) by unfold sqDist; positivity)
    have ht := ih (fun j hj => ok j (List.mem_cons_of_mem e hj))
    change (e.coefficient:ℝ)*sqDist (z e.i) (z e.j) + energy (es.map WeightedEdge.term) z ≤ _
    simp only [List.map_cons,List.sum_cons,WeightedEdge.value]
    linarith only [hp,ht]

inductive Charge where
  | rod (i j : Site) (price : Nat) (cost : ℚ)
  | equalPair (h i j : Site) (x y : Int) (factor : Nat)
  | face (a b c : Site) (x y z : Int) (factor : Nat)
  | winding (arcs : List Arc) (fifth : Nat)
  | lowerNorm (i : Site) (price : Nat) (floor : ℚ)
  | upperNorm (i : Site) (price : Nat) (capacity : ℚ)
  | diagonal (i : Site) (price : Int)
  | upperArea (arcs : List Arc) (price : Nat) (capacity : ℚ)
  | mixedArea (arcs : List Arc) (price : Nat) (capacity : ℚ) (extras : List Adjustment)
  | weightedArea (arcs : List Arc) (price : Nat) (capacity : ℚ) (edges : List WeightedEdge)
  | lowerArea (arcs : List Arc) (price : Nat) (bound : ℚ)

def Charge.terms : Charge → List (Term 86)
  | .rod i j w _ => [.edge i j (4*(w : Int))]
  | .equalPair h i j x y f => [.edge h i (4*(f:Int)*x),.edge h j (4*(f:Int)*y)]
  | .face a b c x y z f =>
    let t := x+y+z
    [.edge a b ((4*(f:Int)*x*y)/t),.edge b c ((4*(f:Int)*y*z)/t),.edge a c ((4*(f:Int)*x*z)/t)]
  | .winding arcs w => turns arcs (-(5*(w:Int))) ++ chordTerms arcs (-(w:Int))
  | .lowerNorm i w _ => [.norm i (-(4*(w:Int)))]
  | .upperNorm i w _ => [.norm i (4*(w:Int))]
  | .diagonal i w => [.norm i (4*w)]
  | .upperArea arcs w _ => turns arcs (w : Int)
  | .mixedArea arcs w _ as => turns arcs (w : Int) ++ as.map Adjustment.term
  | .weightedArea arcs w _ es => turns arcs (w:Int) ++ es.map WeightedEdge.term
  | .lowerArea arcs w _ => turns arcs (-(w : Int))

def Charge.budget : Charge → ℚ
  | .rod _ _ w l => (w : ℚ)*(l*U)^2
  | .equalPair _ _ _ x y f => (f:ℚ)*((x+y : Int):ℚ)*U^2
  | .face _ _ _ x y z f => (f:ℚ)*((x+y+z : Int):ℚ)*U^2
  | .winding arcs w => -(5*(w:ℚ)*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.windingFloor arcs.length)
  | .lowerNorm _ w c => -((w:ℚ)*c)
  | .upperNorm _ w c => (w:ℚ)*(c*U^2)
  | .diagonal _ w => (w : ℚ)
  | .upperArea _ w c => (w : ℚ)*(c*U^2)
  | .mixedArea _ w c as => ((w:ℚ)*c+(as.map Adjustment.price).sum)*U^2
  | .weightedArea _ w c _ => (w:ℚ)*(c*U^2)
  | .lowerArea _ w l => -((w : ℚ)*l)

def Charge.Realized (z : Site → Point) : Charge → Prop
  | .rod i j _ l => sqDist (z i) (z j) ≤ ((l : ℝ)*(U : ℝ))^2
  | .equalPair h i j _ _ _ => sqDist (z h) (z i) = sqDist (z h) (z j) ∧ sqDist (z h) (z i) ≤ (U : ℝ)^2
  | .face a b c _ _ _ _ => ∃ p : Point, sqDist p (z a) = sqDist p (z b) ∧
      sqDist p (z a) = sqDist p (z c) ∧ sqDist p (z a) ≤ (U : ℝ)^2
  | .winding arcs _ => (DiskCovering.N28.Lower.Energy.Area.AnchorGaps.windingFloor arcs.length : ℝ) ≤ area arcs z + chordSum arcs z / 20
  | .lowerNorm i _ c => (c:ℝ) ≤ sqNorm (z i)
  | .upperNorm i _ c => sqNorm (z i) ≤ (c:ℝ)*(U:ℝ)^2
  | .diagonal i _ => sqNorm (z i) = 1
  | .upperArea arcs _ c => area arcs z ≤ (c : ℝ)*(U : ℝ)^2
  | .mixedArea arcs _ c as => area arcs z + (as.map (fun a => a.excess z)).sum ≤ (c:ℝ)*(U:ℝ)^2
  | .weightedArea arcs _ c es => area arcs z + (es.map (WeightedEdge.value z)).sum ≤ (c:ℝ)*(U:ℝ)^2
  | .lowerArea arcs _ l => (l : ℝ) ≤ area arcs z

/-- Ordered gaps attached to the actual arc endpoints. In the circle cycle
all signs are one; the signed-cross equation is invariant under relabeling. -/
def Ordered (arcs : List Arc) (z : Site → Point) : Prop :=
  ∃ g : Fin arcs.length → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 2*Real.arcsin (U : ℝ)) ∧
    (∑ i, g i) = 2*Real.pi ∧ ∀ i : Fin arcs.length,
      ((arcs[i.val]).sign : ℝ)*cross (z (arcs[i.val]).i) (z (arcs[i.val]).j) = Real.sin (g i)

theorem area_lower_of_ordered (arcs : List Arc) (z : Site → Point) (h : Ordered arcs z) :
    (DiskCovering.N28.Lower.Energy.Area.AnchorGaps.lower : ℝ) ≤ area arcs z := by
  obtain ⟨g,hg,hs,he⟩ := h
  have hl := DiskCovering.N28.Lower.Energy.Area.AnchorGaps.sine_sum g (fun i => ⟨(hg i).1, (hg i).2.trans DiskCovering.N28.Lower.Energy.Area.AnchorGaps.footprint_le_gapCap⟩) hs
  let f := fun a : Arc => (a.sign : ℝ)*cross (z a.i) (z a.j)
  have ha : area arcs z = (∑ i : Fin arcs.length, f arcs[i.val]) / 2 := by
    unfold area
    change (arcs.map f).sum / 2 = _
    rw [← List.ofFn_getElem_eq_map arcs f, List.sum_ofFn]
  rw [ha]
  have hh (i : Fin arcs.length) : f arcs[i.val] = Real.sin (g i) := he i
  simp_rw [hh]
  linarith

def OrderedWinding (arcs : List Arc) (z : Site → Point) : Prop :=
  ∃ g : Fin arcs.length → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 2*Real.arcsin (U : ℝ)) ∧
    (∑ i, g i) = 2*Real.pi ∧ ∀ i : Fin arcs.length,
      ((arcs[i.val]).sign : ℝ)*cross (z (arcs[i.val]).i) (z (arcs[i.val]).j) = Real.sin (g i) ∧
      sqDist (z (arcs[i.val]).i) (z (arcs[i.val]).j) = 2*(1-Real.cos (g i))

private theorem winding_lower (arcs : List Arc) (z : Site → Point)
    (h : OrderedWinding arcs z) : (DiskCovering.N28.Lower.Energy.Area.AnchorGaps.windingFloor arcs.length : ℝ) ≤ area arcs z + chordSum arcs z / 20 := by
  obtain ⟨g,hg,hs,he⟩ := h
  have hw := DiskCovering.N28.Lower.Energy.Area.AnchorGaps.winding_sum g hg hs
  let f := fun a : Arc => (a.sign : ℝ)*cross (z a.i) (z a.j)
  let d := fun a : Arc => sqDist (z a.i) (z a.j)
  change _ ≤ (arcs.map f).sum / 2 + (arcs.map d).sum / 20
  rw [← List.ofFn_getElem_eq_map arcs f, ← List.ofFn_getElem_eq_map arcs d,
    List.sum_ofFn,List.sum_ofFn]
  have hf (i : Fin arcs.length) : f arcs[i.val] = Real.sin (g i) := (he i).1
  have hd (i : Fin arcs.length) : d arcs[i.val] = 2*(1-Real.cos (g i)) := (he i).2
  simp_rw [hf,hd]
  rw [← Finset.mul_sum]
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div] at hw
  linarith

def Charge.Physical (z : Site → Point) (q : Charge) : Prop :=
  match q with
  | .winding arcs _ => OrderedWinding arcs z
  | .lowerArea arcs _ _ => Ordered arcs z
  | _ => q.Realized z

def Charge.lowerOK : Charge → Bool
  | .weightedArea _ w _ es => es.all (WeightedEdge.ok w)
  | .mixedArea _ w _ as => as.all (Adjustment.ok w)
  | .equalPair _ _ _ x y _ => decide (0 ≤ x+y)
  | .face _ _ _ x y z _ => decide (0 ≤ x+y+z)
  | .lowerArea _ _ b => decide (b ≤ DiskCovering.N28.Lower.Energy.Area.AnchorGaps.lower)
  | _ => true

theorem Charge.of_physical (q : Charge) (z : Site → Point) (h : q.Physical z)
    (ok : q.lowerOK = true) : q.Realized z := by
  cases q with
  | winding arcs w => exact winding_lower arcs z h
  | lowerArea arcs w l =>
    have hb : l ≤ DiskCovering.N28.Lower.Energy.Area.AnchorGaps.lower := of_decide_eq_true ok
    exact le_trans (by exact_mod_cast hb) (area_lower_of_ordered arcs z h)
  | _ => exact h

theorem Charge.paid (q : Charge) (z : Site → Point) (h : q.Realized z) (ok : q.lowerOK = true) :
    energy q.terms z ≤ 4*(q.budget : ℝ) := by
  cases q with
  | rod i j w l =>
    change sqDist (z i) (z j) ≤ _ at h
    have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ (w : ℝ) by positivity)
    simp only [Charge.terms,Charge.budget,energy,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,Forms.Term.energy,Int.cast_mul,Int.cast_natCast,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_natCast,Int.cast_ofNat]
    linarith
  | equalPair hub i j x y f =>
    obtain ⟨he,hu⟩ := h
    have ht : 0 ≤ x+y := of_decide_eq_true ok
    have hp : 0 ≤ ((x+y : Int):ℝ) := by exact_mod_cast ht
    have heq := mul_le_mul_of_nonneg_left hu (mul_nonneg (Nat.cast_nonneg f) hp)
    simp only [Charge.terms,Charge.budget,energy,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,Forms.Term.energy,Int.cast_mul,Int.cast_natCast,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_natCast,Rat.cast_intCast,Int.cast_ofNat]
    rw [← he]
    push_cast at heq ⊢
    linarith
  | face a b c x y t f =>
    obtain ⟨p,hab,hac,hu⟩ := h
    have hv := DiskCovering.N28.Lower.Energy.Area.SignedFace.upper (z a) (z b) (z c) p x y t f ((U:ℝ)^2)
      (of_decide_eq_true ok) hab hac hu
    simp only [Charge.terms,Charge.budget,energy,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,Forms.Term.energy,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_intCast]
    linarith only [hv]
  | winding arcs w =>
    change (DiskCovering.N28.Lower.Energy.Area.AnchorGaps.windingFloor arcs.length : ℝ) ≤ area arcs z + chordSum arcs z / 20 at h
    rw [Charge.terms,energy_append,turns_energy,chord_energy]
    simp only [Charge.budget,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
      Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
    have hw := mul_le_mul_of_nonneg_left h (show 0 ≤ (w:ℝ) by positivity)
    linarith
  | lowerNorm i w c =>
    change (c:ℝ) ≤ sqNorm (z i) at h
    have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ (w:ℝ) by positivity)
    simp only [Charge.terms,Charge.budget,energy,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,Forms.Term.energy,Int.cast_neg,Int.cast_mul,Int.cast_natCast,
      Int.cast_ofNat,Rat.cast_neg,Rat.cast_mul,Rat.cast_natCast]
    linarith only [hp]
  | upperNorm i w c =>
    change sqNorm (z i) ≤ _ at h
    have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ (w:ℝ) by positivity)
    simp only [Charge.terms,Charge.budget,energy,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,Forms.Term.energy,Int.cast_mul,Int.cast_natCast,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_natCast,Int.cast_ofNat]
    linarith
  | diagonal i w =>
    change sqNorm (z i) = 1 at h
    simp [Charge.terms,Charge.budget,energy,Forms.Term.energy,h]
  | weightedArea arcs w c es =>
    have hb := compulsory es w z (List.all_eq_true.mp ok)
    change area arcs z + (es.map (WeightedEdge.value z)).sum ≤ _ at h
    have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ (w:ℝ) by positivity)
    rw [Charge.terms,energy_append,turns_energy]
    simp only [Charge.budget,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Int.cast_natCast]
    linarith
  | mixedArea arcs w c as =>
    have hb := adjustment_list as w z (List.all_eq_true.mp ok)
    change area arcs z + (as.map (fun a => a.excess z)).sum ≤ _ at h
    have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ (w:ℝ) by positivity)
    rw [Charge.terms,energy_append,turns_energy]
    simp only [Charge.budget,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Int.cast_natCast]
    linarith
  | upperArea arcs w c =>
    change area arcs z ≤ _ at h
    rw [Charge.terms,turns_energy]
    simp only [Charge.budget,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Int.cast_natCast]
    have hp := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ w by positivity)
    linarith
  | lowerArea arcs w l =>
    change (l : ℝ) ≤ area arcs z at h
    rw [Charge.terms,turns_energy]
    simp only [Charge.budget,Rat.cast_neg,Rat.cast_mul,Rat.cast_natCast,Int.cast_natCast,Int.cast_neg]
    have hp := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ w by positivity)
    linarith

theorem paid (qs : List Charge) (z : Site → Point) (hs : ∀ q ∈ qs, q.Realized z) (ok : ∀ q ∈ qs, q.lowerOK = true) :
    energy (qs.flatMap Charge.terms) z ≤ 4*((qs.map Charge.budget).sum : ℝ) := by
  induction qs with
  | nil => simp [energy]
  | cons q qs ih =>
    have hq := q.paid z (hs q List.mem_cons_self) (ok q List.mem_cons_self)
    have ht := ih (fun p hp => hs p (List.mem_cons_of_mem q hp)) (fun p hp => ok p (List.mem_cons_of_mem q hp))
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,Rat.cast_add]
    have addE (a b : List (Term 86)) : energy (a++b) z = energy a z + energy b z := by
      simp [energy]
    rw [addE]
    linarith

inductive MatrixCertificate where
  | schur
  | gram (scaleSq : Int) (columns : List (DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector (86+86)))

structure Row where
  key : Nat
  charges : List Charge
  matrix : MatrixCertificate

def chargeForm (charges : List Charge) : Form (86+86) :=
  (charges.flatMap Charge.terms).flatMap Forms.Term.form

def schurTerm : Term 86 → ℚ × DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom 86
  | .edge i j w => (w, .rod i j)
  | .norm i w => (w, .norm i)
  | .turn i j w => (-2 * (w : ℚ), .cross i j)

def checkMatrix (r : Row) : Bool :=
  match r.matrix with
  | .schur => DiskCovering.N28.Lower.Energy.Area.SupportedSchur.check ((r.charges.flatMap Charge.terms).map schurTerm)
  | .gram scaleSq columns => DiskCovering.N28.Lower.Energy.Area.IntegerGram.check scaleSq (chargeForm r.charges) columns

def check (r : Row) : Bool :=
  (decide ((r.charges.map Charge.budget).sum < 0) && r.charges.all Charge.lowerOK) &&
    checkMatrix r

private theorem schur_energy (ts : List (Term 86)) (z : Site → Point) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (ts.map schurTerm) = energy ts z := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (schurTerm t).1 * (schurTerm t).2.eval z +
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (ts.map schurTerm) = Forms.Term.energy z t + energy ts z
    rw [ih]
    cases t <;> simp [schurTerm, DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, Forms.Term.energy]

private theorem form_nonneg (r : Row) (ok : checkMatrix r = true) (z : Site → Point) :
    0 ≤ energy (r.charges.flatMap Charge.terms) z := by
  cases h : r.matrix with
  | schur =>
    unfold checkMatrix at ok
    rw [h] at ok
    simpa only [schur_energy] using DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sound _ ok z
  | gram scaleSq columns =>
    unfold checkMatrix at ok
    rw [h] at ok
    simpa only [chargeForm, terms_value, energy] using
      DiskCovering.N28.Lower.Energy.Area.IntegerGram.check_sound _ _ _ ok (coords z)

/-- A zero upper-area multiplier makes both the signed Hermitian form and
its budget vanish, independently of the polygon coordinates. -/
theorem zero_area_paid (as : List Arc) (c : ℚ) (z : Site → Point) :
    energy (Charge.upperArea as 0 c).terms z≤4*((Charge.upperArea as 0 c).budget:ℝ) := by
  simp [Charge.terms,Charge.budget,turns_energy]

/-- Summed payments allow two authenticated charges to exchange an equal
and opposite term, for instance a radial moment and an area deficit. -/
theorem excludes_total (r : Row) (ok : check r=true) (z : Site → Point) :
    ¬energy (r.charges.flatMap Charge.terms) z≤4*((r.charges.map Charge.budget).sum:ℝ) :=by
  intro cost
  obtain ⟨hp,hm⟩:=Bool.and_eq_true_iff.mp ok
  have negQ : (r.charges.map Charge.budget).sum<0:=of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
  have neg : ((r.charges.map Charge.budget).sum:ℝ)<0 := by exact_mod_cast negQ
  have h := form_nonneg r hm z
  linarith only [h,neg,cost]

theorem excludes_paid (r : Row) (ok : check r=true) (z : Site → Point) :
    ¬(∀ q∈r.charges,energy q.terms z≤4*(q.budget:ℝ)) := by
  intro cost
  have sum (qs : List Charge) (paid : ∀ q∈qs,energy q.terms z≤4*(q.budget:ℝ)) :
      energy (qs.flatMap Charge.terms) z≤4*((qs.map Charge.budget).sum:ℝ) := by
    induction qs with
    | nil => simp [energy]
    | cons q rest ih =>
      have a:=paid q List.mem_cons_self
      have b:=ih (fun p hp=>paid p (List.mem_cons_of_mem q hp))
      simp only [List.flatMap_cons,List.map_cons,List.sum_cons,Rat.cast_add,energy_append]
      linarith only [a,b]
  exact excludes_total r ok z (sum _ cost)

theorem excludes (r : Row) (ok : check r = true) (z : Site → Point) :
    ¬ (∀ q ∈ r.charges, q.Physical z) := by
  intro hs
  obtain ⟨hbudget, _⟩ := Bool.and_eq_true_iff.mp ok
  have hlower := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hbudget).2
  exact excludes_total r ok z (paid r.charges z
    (fun q hq => q.of_physical z (hs q hq) (hlower q hq)) hlower)

abbrev Parser (α : Type) := StateT Exact.Certificate.CompactData.Cursor Option α
def liftOption {α : Type} (o : Option α) : Parser α := fun c => do return (← o,c)

def readSite : Parser Site := do
  let n ← Exact.Certificate.CompactData.readNat
  liftOption (if h : n < 86 then some ⟨n,h⟩ else none)

def rat : Parser ℚ := do
  let n ← Exact.Certificate.CompactData.readInt
  let d ← Exact.Certificate.CompactData.readNat
  if d = 0 then liftOption (none : Option Unit)
  return (n : ℚ)/(d : ℚ)

def arc : Parser Arc := do
  let i ← readSite
  let j ← readSite
  let s ← Exact.Certificate.CompactData.readInt
  return ⟨i,j,s⟩

def adjust : Parser Adjustment := do
  return ⟨← readSite,← readSite,← rat,← rat,← Exact.Certificate.CompactData.readNat,← Exact.Certificate.CompactData.readInt⟩

def weightedEdge : Parser WeightedEdge := do
  return ⟨← readSite,← readSite,← rat,← Exact.Certificate.CompactData.readInt⟩

def charge : Parser Charge := do
  match ← Exact.Certificate.CompactData.readNat with
  | 0 => return .rod (← readSite) (← readSite) (← Exact.Certificate.CompactData.readNat) (← rat)
  | 1 => return .diagonal (← readSite) (← Exact.Certificate.CompactData.readInt)
  | 2 => return .upperArea (← Exact.Certificate.CompactData.readList arc) (← Exact.Certificate.CompactData.readNat) (← rat)
  | 3 => return .lowerArea (← Exact.Certificate.CompactData.readList arc) (← Exact.Certificate.CompactData.readNat) (← rat)
  | 4 =>
    return .equalPair (← readSite) (← readSite) (← readSite)
      (← Exact.Certificate.CompactData.readInt) (← Exact.Certificate.CompactData.readInt) (← Exact.Certificate.CompactData.readNat)
  | 5 =>
    return .face (← readSite) (← readSite) (← readSite)
      (← Exact.Certificate.CompactData.readInt) (← Exact.Certificate.CompactData.readInt) (← Exact.Certificate.CompactData.readInt) (← Exact.Certificate.CompactData.readNat)
  | 6 => return .winding (← Exact.Certificate.CompactData.readList arc) (← Exact.Certificate.CompactData.readNat)
  | 7 => return .upperNorm (← readSite) (← Exact.Certificate.CompactData.readNat) (← rat)
  | 8 =>
    return .mixedArea (← Exact.Certificate.CompactData.readList arc) (← Exact.Certificate.CompactData.readNat) (← rat)
      (← Exact.Certificate.CompactData.readList adjust)
  | 9 =>
    return .weightedArea (← Exact.Certificate.CompactData.readList arc) (← Exact.Certificate.CompactData.readNat) (← rat)
      (← Exact.Certificate.CompactData.readList weightedEdge)
  | 10 => return .lowerNorm (← readSite) (← Exact.Certificate.CompactData.readNat) (← rat)
  | _ => liftOption none

def column : Parser (List (DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector (86+86))) := do
  let entries ← Exact.Certificate.CompactData.readList ((do
    let i ← readSite
    let x ← Exact.Certificate.CompactData.readInt
    let y ← Exact.Certificate.CompactData.readInt
    return (i,x,y)) : Parser (Site × Int × Int))
  return realColumns entries

def ledger : Parser (Nat × List Charge) := do
  let k ← Exact.Certificate.CompactData.readNat
  let cs ← Exact.Certificate.CompactData.readList charge
  return (k, cs)

def readStoredRow : Parser Row := do
  let (k, cs) ← ledger
  let s ← Exact.Certificate.CompactData.readInt
  let cols ← Exact.Certificate.CompactData.readList column
  return ⟨k,cs,.gram s cols.flatten⟩

def readPriceRow : Parser Row := do
  let (k, cs) ← ledger
  return ⟨k,cs,.schur⟩

/-- The reserved `-1` prefix selects price rows. The original representation
starts with its nonnegative row count and contains its Gram columns. -/
def readRows : Parser (List Row) := fun cursor =>
  match Exact.Certificate.CompactData.readInt cursor with
  | some (-1, rest) => Exact.Certificate.CompactData.readList readPriceRow rest
  | _ => Exact.Certificate.CompactData.readList readStoredRow cursor

def fromRawArc (a : Lower.NativeKernel.RawArc) : Arc := ⟨a.i, a.j, a.sign⟩

def fromRawAdj (a : Lower.NativeKernel.RawAdj) : Adjustment :=
  ⟨a.i, a.j, (a.wNum : ℚ) / a.wDen, (a.aNum : ℚ) / a.aDen, a.part, a.coef⟩

def fromRawWeighted (e : Lower.NativeKernel.RawWeighted) : WeightedEdge :=
  ⟨e.i, e.j, (e.wNum : ℚ) / e.wDen, e.coef⟩

def fromRawCharge : Lower.NativeKernel.RawCharge → Charge
  | .rod i j w cn cd => .rod i j w ((cn : ℚ) / cd)
  | .equalPair h i j x y f => .equalPair h i j x y f
  | .face a b c x y z f => .face a b c x y z f
  | .winding arcs w => .winding (arcs.map fromRawArc) w
  | .lowerNorm i w fn fd => .lowerNorm i w ((fn : ℚ) / fd)
  | .upperNorm i w cn cd => .upperNorm i w ((cn : ℚ) / cd)
  | .diagonal i w => .diagonal i w
  | .upperArea arcs w cn cd => .upperArea (arcs.map fromRawArc) w ((cn : ℚ) / cd)
  | .mixedArea arcs w cn cd ex =>
      .mixedArea (arcs.map fromRawArc) w ((cn : ℚ) / cd) (ex.map fromRawAdj)
  | .weightedArea arcs w cn cd es =>
      .weightedArea (arcs.map fromRawArc) w ((cn : ℚ) / cd) (es.map fromRawWeighted)
  | .lowerArea arcs w bn bd => .lowerArea (arcs.map fromRawArc) w ((bn : ℚ) / bd)

def fromRawPriceRow (r : Lower.NativeKernel.RawPriceRow) : Row :=
  ⟨r.key, r.charges.map fromRawCharge, .schur⟩

@[no_expose] def decode (p : Exact.Certificate.CompactData.Payload) : Option (List Row) := do
  let values ← Lower.NativeKernel.decodeCompact p.size p.encoded
  if values.getD 0 0 == -1 then
    (Lower.NativeKernel.decodeRawPriceRows values).map (·.map fromRawPriceRow)
  else
    let (v, c) ← Exact.Certificate.CompactData.readList readStoredRow ⟨values, 0⟩
    if c.offset = values.size then some v else none

theorem decode_raw_of_decoded {p : Exact.Certificate.CompactData.Payload} {rs : List Row}
    (hd : decode p = some rs)
    {values : Array Int} (hv : Lower.NativeKernel.decodeCompact p.size p.encoded = some values)
    (hneg : values.getD 0 0 = -1) :
    ∃ rawRows, Lower.NativeKernel.decodeRawPriceRows values = some rawRows ∧
      rs = rawRows.map fromRawPriceRow := by
  unfold decode at hd
  rw [hv] at hd
  dsimp only [bind, Option.bind] at hd
  rw [hneg] at hd
  simp only [beq_self_eq_true, ↓reduceIte] at hd
  cases hraw : Lower.NativeKernel.decodeRawPriceRows values with
  | none => simp [hraw] at hd
  | some rawRows =>
    rw [hraw] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    exact ⟨rawRows, rfl, hd.symm⟩

def accepts (p : Exact.Certificate.CompactData.Payload) (ks : List Nat) : Bool :=
  match decode p with
  | none => false
  | some rs => decide (rs.map Row.key = ks) && rs.all check

private def qToRat (q : Lower.NativeKernel.Q) : ℚ := (q.num : ℚ) / q.den

private theorem mkNorm_den_pos (n : Int) (d : Nat) :
    0 < (Lower.NativeKernel.Q.mkNorm n d).den := by
  unfold Lower.NativeKernel.Q.mkNorm
  split
  · exact Nat.zero_lt_one
  · split
    · exact Nat.zero_lt_one
    · rename_i hd hn
      have hd0 : d ≠ 0 := by simpa using hd
      have hpos : 0 < d := Nat.pos_of_ne_zero hd0
      dsimp only
      split
      · exact hpos
      · have hdvd : Nat.gcd n.natAbs d ∣ d := Nat.gcd_dvd_right _ _
        have hle : Nat.gcd n.natAbs d ≤ d := Nat.le_of_dvd hpos hdvd
        exact Nat.div_pos hle (Nat.gcd_pos_of_pos_right _ hpos)

private theorem mkNorm_toRat (n : Int) (d : Nat) :
    qToRat (Lower.NativeKernel.Q.mkNorm n d) = (n : ℚ) / d := by
  unfold Lower.NativeKernel.Q.mkNorm qToRat
  split
  · rename_i hd
    have hd0 : d = 0 := by simpa using hd
    subst hd0
    simp
  · split
    · rename_i hn
      have hn0 : n = 0 := by simpa using hn
      subst hn0
      simp
    · rename_i hd hn
      have hd0 : d ≠ 0 := by simpa using hd
      dsimp only
      split
      · rfl
      · set g := Nat.gcd n.natAbs d
        have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd0)
        have hgdvd_n : (g : Int) ∣ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left n.natAbs d)
        have hgdvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
        have hgn : n.tdiv (g : Int) * (g : Int) = n := Int.tdiv_mul_cancel hgdvd_n
        have hgd : d / g * g = d := Nat.div_mul_cancel hgdvd_d
        have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
        have hdgq : ((d / g : Nat) : ℚ) ≠ 0 := by
          intro h0
          have : ((d / g * g : Nat) : ℚ) = 0 := by rw [Nat.cast_mul, h0, zero_mul]
          rw [hgd] at this
          exact hdq this
        rw [div_eq_div_iff hdgq hdq]
        have h1 : ((n.tdiv (g : Int) : Int) : ℚ) * (g : ℚ) = (n : ℚ) := by
          exact_mod_cast hgn
        have h2 : ((d / g : Nat) : ℚ) * (g : ℚ) = (d : ℚ) := by
          exact_mod_cast hgd
        calc ((n.tdiv (g : Int) : Int) : ℚ) * (d : ℚ)
            = ((n.tdiv (g : Int) : Int) : ℚ) * (((d / g : Nat) : ℚ) * (g : ℚ)) := by rw [h2]
          _ = (((n.tdiv (g : Int) : Int) : ℚ) * (g : ℚ)) * ((d / g : Nat) : ℚ) := by ring
          _ = (n : ℚ) * ((d / g : Nat) : ℚ) := by rw [h1]

private theorem qAdd_den_pos (a b : Lower.NativeKernel.Q) :
    0 < (Lower.NativeKernel.Q.add a b).den := by
  unfold Lower.NativeKernel.Q.add
  split <;> exact mkNorm_den_pos _ _

private theorem qAdd_toRat (a b : Lower.NativeKernel.Q) (ha : 0 < a.den) (hb : 0 < b.den) :
    qToRat (Lower.NativeKernel.Q.add a b) = qToRat a + qToRat b := by
  unfold Lower.NativeKernel.Q.add
  have ha0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hb0 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  split
  · rename_i heq
    have hdeq : a.den = b.den := by simpa using heq
    rw [mkNorm_toRat, qToRat, qToRat, hdeq]
    push_cast
    ring
  · rw [mkNorm_toRat, qToRat, qToRat]
    push_cast
    field_simp [ha0, hb0]

private theorem qMul_den_pos (a b : Lower.NativeKernel.Q) :
    0 < (Lower.NativeKernel.Q.mul a b).den := by
  unfold Lower.NativeKernel.Q.mul
  split
  · decide
  · exact mkNorm_den_pos _ _

private theorem qMul_toRat (a b : Lower.NativeKernel.Q) :
    qToRat (Lower.NativeKernel.Q.mul a b) = qToRat a * qToRat b := by
  unfold Lower.NativeKernel.Q.mul
  split
  · rename_i hz
    rcases Bool.or_eq_true_iff.mp hz with h1 | h2
    · have h1' : a.num = 0 := by simpa using h1
      simp [qToRat, Lower.NativeKernel.Q.zero, h1']
    · have h2' : b.num = 0 := by simpa using h2
      simp [qToRat, Lower.NativeKernel.Q.zero, h2']
  · rw [mkNorm_toRat, qToRat, qToRat]
    push_cast
    ring

private theorem rawAdjPriceSum_spec (as : List Lower.NativeKernel.RawAdj) :
    0 < (Lower.NativeKernel.rawAdjPriceSum as).den ∧
      qToRat (Lower.NativeKernel.rawAdjPriceSum as) =
        ((as.map fromRawAdj).map Adjustment.price).sum := by
  induction as with
  | nil =>
    exact ⟨by decide, by simp [Lower.NativeKernel.rawAdjPriceSum, qToRat, Lower.NativeKernel.Q.zero]⟩
  | cons a rest ih =>
    refine ⟨qAdd_den_pos _ _, ?_⟩
    unfold Lower.NativeKernel.rawAdjPriceSum
    rw [qAdd_toRat _ _ (mkNorm_den_pos _ _) ih.1, mkNorm_toRat, ih.2]
    simp only [List.map_cons, List.sum_cons, fromRawAdj, Adjustment.price]
    push_cast
    ring

private theorem rawBudgetSplit_spec (qs : List Lower.NativeKernel.RawCharge) :
    0 < (Lower.NativeKernel.rawBudgetSplit qs).1.den ∧
    0 < (Lower.NativeKernel.rawBudgetSplit qs).2.den ∧
    qToRat (Lower.NativeKernel.rawBudgetSplit qs).1 +
      qToRat (Lower.NativeKernel.rawBudgetSplit qs).2 * U ^ 2 =
      ((qs.map fromRawCharge).map Charge.budget).sum := by
  induction qs with
  | nil =>
    exact ⟨by decide, by decide, by
      simp [Lower.NativeKernel.rawBudgetSplit, qToRat, Lower.NativeKernel.Q.zero]⟩
  | cons q rest ih =>
    rcases ih with ⟨hd1, hd2, hsum⟩
    unfold Lower.NativeKernel.rawBudgetSplit
    cases q with
    | rod i j w cn cd =>
      refine ⟨hd1, qAdd_den_pos _ _, ?_⟩
      dsimp only
      rw [qAdd_toRat _ _ (mkNorm_den_pos _ _) hd2, mkNorm_toRat]
      simp only [List.map_cons, List.sum_cons, fromRawCharge, Charge.budget, ← hsum]
      push_cast
      ring
    | equalPair h i j x y f =>
      refine ⟨hd1, qAdd_den_pos _ _, ?_⟩
      dsimp only
      rw [qAdd_toRat _ _ Nat.zero_lt_one hd2]
      simp only [qToRat, List.map_cons, List.sum_cons, fromRawCharge, Charge.budget, ← hsum]
      push_cast
      ring
    | face a b c x y z f =>
      refine ⟨hd1, qAdd_den_pos _ _, ?_⟩
      dsimp only
      rw [qAdd_toRat _ _ Nat.zero_lt_one hd2]
      simp only [qToRat, List.map_cons, List.sum_cons, fromRawCharge, Charge.budget, ← hsum]
      push_cast
      ring
    | winding arcs w =>
      refine ⟨qAdd_den_pos _ _, hd2, ?_⟩
      dsimp only
      rw [qAdd_toRat _ _ (mkNorm_den_pos _ _) hd1, mkNorm_toRat]
      simp only [List.map_cons, List.sum_cons, fromRawCharge, Charge.budget,
        DiskCovering.N28.Lower.Energy.Area.AnchorGaps.windingFloor, List.length_map, ← hsum]
      push_cast
      ring
    | lowerNorm i w fn fd =>
      refine ⟨qAdd_den_pos _ _, hd2, ?_⟩
      dsimp only
      rw [qAdd_toRat _ _ (mkNorm_den_pos _ _) hd1, mkNorm_toRat]
      simp only [List.map_cons, List.sum_cons, fromRawCharge, Charge.budget, ← hsum]
      push_cast
      ring
    | upperNorm i w cn cd =>
      refine ⟨hd1, qAdd_den_pos _ _, ?_⟩
      dsimp only
      rw [qAdd_toRat _ _ (mkNorm_den_pos _ _) hd2, mkNorm_toRat]
      simp only [List.map_cons, List.sum_cons, fromRawCharge, Charge.budget, ← hsum]
      push_cast
      ring
    | diagonal i w =>
      refine ⟨qAdd_den_pos _ _, hd2, ?_⟩
      dsimp only
      rw [qAdd_toRat _ _ Nat.zero_lt_one hd1]
      simp only [qToRat, List.map_cons, List.sum_cons, fromRawCharge, Charge.budget, ← hsum]
      push_cast
      ring
    | upperArea arcs w cn cd =>
      refine ⟨hd1, qAdd_den_pos _ _, ?_⟩
      dsimp only
      rw [qAdd_toRat _ _ (mkNorm_den_pos _ _) hd2, mkNorm_toRat]
      simp only [List.map_cons, List.sum_cons, fromRawCharge, Charge.budget, ← hsum]
      push_cast
      ring
    | mixedArea arcs w cn cd as =>
      have hadj := rawAdjPriceSum_spec as
      refine ⟨hd1, qAdd_den_pos _ _, ?_⟩
      dsimp only
      rw [qAdd_toRat _ _ (qAdd_den_pos _ _) hd2,
        qAdd_toRat _ _ (mkNorm_den_pos _ _) hadj.1, mkNorm_toRat, hadj.2]
      simp only [List.map_cons, List.sum_cons, fromRawCharge, Charge.budget, ← hsum]
      push_cast
      ring
    | weightedArea arcs w cn cd es =>
      refine ⟨hd1, qAdd_den_pos _ _, ?_⟩
      dsimp only
      rw [qAdd_toRat _ _ (mkNorm_den_pos _ _) hd2, mkNorm_toRat]
      simp only [List.map_cons, List.sum_cons, fromRawCharge, Charge.budget, ← hsum]
      push_cast
      ring
    | lowerArea arcs w bn bd =>
      refine ⟨qAdd_den_pos _ _, hd2, ?_⟩
      dsimp only
      rw [qAdd_toRat _ _ (mkNorm_den_pos _ _) hd1, mkNorm_toRat]
      simp only [List.map_cons, List.sum_cons, fromRawCharge, Charge.budget, ← hsum]
      push_cast
      ring

private theorem uSqQ_toRat : qToRat Lower.NativeKernel.uSqQ = U ^ 2 := by
  norm_num [qToRat, Lower.NativeKernel.uSqQ, Lower.NativeKernel.uSqNum,
    Lower.NativeKernel.uSqDen, U, DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal, upperRadiusQ]

private theorem rawBudgetTotal_neg (qs : List Lower.NativeKernel.RawCharge) :
    decide ((Lower.NativeKernel.rawBudgetTotal qs).num < 0) =
      decide (((qs.map fromRawCharge).map Charge.budget).sum < 0) := by
  have hsp := rawBudgetSplit_spec qs
  have hden : 0 < (Lower.NativeKernel.rawBudgetTotal qs).den := qAdd_den_pos _ _
  have hval : qToRat (Lower.NativeKernel.rawBudgetTotal qs) =
      ((qs.map fromRawCharge).map Charge.budget).sum := by
    unfold Lower.NativeKernel.rawBudgetTotal
    rw [qAdd_toRat _ _ hsp.1 (qMul_den_pos _ _), qMul_toRat, uSqQ_toRat, hsp.2.2]
  rw [← hval, decide_eq_decide]
  unfold qToRat
  have hdq : (0 : ℚ) < ((Lower.NativeKernel.rawBudgetTotal qs).den : ℚ) := by
    exact_mod_cast hden
  rw [div_lt_iff₀ hdq, zero_mul]
  exact_mod_cast Iff.rfl

private theorem rawLowerOK_eq (q : Lower.NativeKernel.RawCharge) :
    Lower.NativeKernel.rawLowerOK q = (fromRawCharge q).lowerOK := by
  cases q with
  | weightedArea arcs w cn cd es =>
    simp only [Lower.NativeKernel.rawLowerOK, fromRawCharge, Charge.lowerOK, List.all_map]
    congr 1
    funext e
    simp only [Function.comp_apply, WeightedEdge.ok]
    by_cases hd : e.wDen = 0
    · simp only [hd, beq_self_eq_true, ↓reduceIte]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      simp only [fromRawWeighted, hd, Nat.cast_zero, div_zero, mul_zero]
      exact_mod_cast Iff.rfl
    · have hdpos : (0 : ℚ) < (e.wDen : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hd
      simp only [beq_iff_eq, hd, ↓reduceIte]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      simp only [fromRawWeighted]
      rw [mul_div_assoc', le_div_iff₀ hdpos]
      exact_mod_cast Iff.rfl
  | mixedArea arcs w cn cd as =>
    simp only [Lower.NativeKernel.rawLowerOK, fromRawCharge, Charge.lowerOK, List.all_map]
    congr 1
    funext a
    simp only [Function.comp_apply, Adjustment.ok]
    by_cases hd : a.wDen = 0
    · simp only [hd, beq_self_eq_true, ↓reduceIte]
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      simp only [fromRawAdj, hd, Nat.cast_zero, div_zero, mul_zero, zero_mul]
      exact and_congr Iff.rfl (by exact_mod_cast Iff.rfl)
    · have hdpos : (0 : ℚ) < (a.wDen : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hd
      simp only [beq_iff_eq, hd, ↓reduceIte]
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      simp only [fromRawAdj]
      apply and_congr Iff.rfl
      rw [show 4 * ((a.wNum : ℚ) / (a.wDen : ℚ)) * (a.part : ℚ) =
        (4 * (a.wNum : ℚ) * (a.part : ℚ)) / (a.wDen : ℚ) by ring, le_div_iff₀ hdpos]
      exact_mod_cast Iff.rfl
  | equalPair h i j x y f => rfl
  | face a b c x y z f => rfl
  | lowerArea arcs w bn bd =>
    simp only [Lower.NativeKernel.rawLowerOK, fromRawCharge, Charge.lowerOK]
    by_cases hd : bd = 0
    · simp only [hd, beq_self_eq_true, ↓reduceIte, Nat.cast_zero, div_zero]
      symm
      exact decide_eq_true (by norm_num [DiskCovering.N28.Lower.Energy.Area.AnchorGaps.lower])
    · have hdpos : (0 : ℚ) < (bd : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hd
      simp only [beq_iff_eq, hd, ↓reduceIte]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, DiskCovering.N28.Lower.Energy.Area.AnchorGaps.lower,
        div_le_div_iff₀ hdpos (by norm_num)]
      exact_mod_cast Iff.rfl
  | rod _ _ _ _ _ | winding _ _ | lowerNorm _ _ _ _ | upperNorm _ _ _ _
  | diagonal _ _ | upperArea _ _ _ _ => rfl

private def encodeIntTerm (item : ℚ × DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom 86) : UInt8 × Nat × Nat × Int :=
  match item.2 with
  | .norm a => (0, a.val, 0, item.1.num)
  | .rod a b => (1, a.val, b.val, item.1.num)
  | .cross a b => (2, a.val, b.val, item.1.num)

private theorem rawTurns_eq (arcs : List Lower.NativeKernel.RawArc) (c : Int) :
    Lower.NativeKernel.rawTurns arcs c =
      ((turns (arcs.map fromRawArc) c).map schurTerm).map encodeIntTerm := by
  induction arcs with
  | nil => rfl
  | cons a rest ih =>
    simp only [Lower.NativeKernel.rawTurns, List.map_cons, turns, fromRawArc, schurTerm,
      encodeIntTerm]
    refine congrArg₂ List.cons ?_ ih
    have hnum : (-2 * ((-c * a.sign : Int) : ℚ)).num = -2 * (-c * a.sign) := by
      rw [show (-2 * ((-c * a.sign : Int) : ℚ)) = ((-2 * (-c * a.sign) : Int) : ℚ) by push_cast; ring,
        Rat.num_intCast]
    rw [hnum]

private theorem rawTurns_den (arcs : List Lower.NativeKernel.RawArc) (c : Int) :
    ∀ x ∈ (turns (arcs.map fromRawArc) c).map schurTerm, x.1.den = 1 := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
  simp only [schurTerm]
  rw [show (-2 * ((-c * a.sign : Int) : ℚ)) = ((-2 * (-c * a.sign) : Int) : ℚ) by push_cast; ring,
    Rat.den_intCast]

private theorem int_rat_num (k : Int) : (k : ℚ).num = k := Rat.num_intCast k
private theorem int_rat_den (k : Int) : (k : ℚ).den = 1 := Rat.den_intCast k

private theorem rawChargeTerms_eq (q : Lower.NativeKernel.RawCharge) :
    Lower.NativeKernel.rawChargeTerms q =
      ((fromRawCharge q).terms.map schurTerm).map encodeIntTerm := by
  cases q with
  | rod i j w cn cd =>
    simp only [Lower.NativeKernel.rawChargeTerms, fromRawCharge, Charge.terms, List.map_cons,
      List.map_nil, schurTerm, encodeIntTerm, int_rat_num]
  | equalPair h i j x y f =>
    simp only [Lower.NativeKernel.rawChargeTerms, fromRawCharge, Charge.terms, List.map_cons,
      List.map_nil, schurTerm, encodeIntTerm, int_rat_num]
  | face a b c x y z f =>
    simp only [Lower.NativeKernel.rawChargeTerms, fromRawCharge, Charge.terms, List.map_cons,
      List.map_nil, schurTerm, encodeIntTerm, int_rat_num]
  | winding arcs w =>
    simp only [Lower.NativeKernel.rawChargeTerms, fromRawCharge, Charge.terms, List.map_append,
      rawTurns_eq]
    congr 1
    induction arcs with
    | nil => rfl
    | cons a rest ih =>
      simp only [Lower.NativeKernel.rawChords, chordTerms, fromRawArc, List.map_cons, schurTerm,
        encodeIntTerm, int_rat_num]
      exact congrArg (List.cons _) ih
  | lowerNorm i w fn fd =>
    simp only [Lower.NativeKernel.rawChargeTerms, fromRawCharge, Charge.terms, List.map_cons,
      List.map_nil, schurTerm, encodeIntTerm, int_rat_num]
  | upperNorm i w cn cd =>
    simp only [Lower.NativeKernel.rawChargeTerms, fromRawCharge, Charge.terms, List.map_cons,
      List.map_nil, schurTerm, encodeIntTerm, int_rat_num]
  | diagonal i w =>
    simp only [Lower.NativeKernel.rawChargeTerms, fromRawCharge, Charge.terms, List.map_cons,
      List.map_nil, schurTerm, encodeIntTerm, int_rat_num]
  | upperArea arcs w cn cd =>
    exact rawTurns_eq arcs (w : Int)
  | mixedArea arcs w cn cd as =>
    simp only [Lower.NativeKernel.rawChargeTerms, fromRawCharge, Charge.terms, List.map_append,
      rawTurns_eq]
    congr 1
    induction as with
    | nil => rfl
    | cons a rest ih =>
      simp only [fromRawAdj, Adjustment.term, List.map_cons, schurTerm, encodeIntTerm, int_rat_num, ih]
  | weightedArea arcs w cn cd es =>
    simp only [Lower.NativeKernel.rawChargeTerms, fromRawCharge, Charge.terms, List.map_append,
      rawTurns_eq]
    congr 1
    induction es with
    | nil => rfl
    | cons e rest ih =>
      simp only [fromRawWeighted, WeightedEdge.term, List.map_cons, schurTerm, encodeIntTerm, int_rat_num, ih]
  | lowerArea arcs w bn bd =>
    exact rawTurns_eq arcs (-(w : Int))

private theorem rawChargeTerms_den (q : Lower.NativeKernel.RawCharge) :
    ∀ x ∈ (fromRawCharge q).terms.map schurTerm, x.1.den = 1 := by
  cases q with
  | rod i j w cn cd =>
    intro x hx
    simp only [fromRawCharge, Charge.terms, List.map_cons, List.map_nil, List.mem_singleton] at hx
    rcases hx with rfl; exact int_rat_den _
  | equalPair h i j x y f =>
    intro x hx
    simp only [fromRawCharge, Charge.terms, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact int_rat_den _
  | face a b c x y z f =>
    intro x hx
    simp only [fromRawCharge, Charge.terms, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact int_rat_den _
  | winding arcs w =>
    intro x hx
    simp only [fromRawCharge, Charge.terms, List.map_append, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact rawTurns_den arcs _ x h1
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
      exact int_rat_den _
  | lowerNorm i w fn fd =>
    intro x hx
    simp only [fromRawCharge, Charge.terms, List.map_cons, List.map_nil, List.mem_singleton] at hx
    rcases hx with rfl; exact int_rat_den _
  | upperNorm i w cn cd =>
    intro x hx
    simp only [fromRawCharge, Charge.terms, List.map_cons, List.map_nil, List.mem_singleton] at hx
    rcases hx with rfl; exact int_rat_den _
  | diagonal i w =>
    intro x hx
    simp only [fromRawCharge, Charge.terms, List.map_cons, List.map_nil, List.mem_singleton] at hx
    rcases hx with rfl; exact int_rat_den _
  | upperArea arcs w cn cd => exact rawTurns_den arcs _
  | mixedArea arcs w cn cd as =>
    intro x hx
    simp only [fromRawCharge, Charge.terms, List.map_append, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact rawTurns_den arcs _ x h1
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
      exact int_rat_den _
  | weightedArea arcs w cn cd es =>
    intro x hx
    simp only [fromRawCharge, Charge.terms, List.map_append, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact rawTurns_den arcs _ x h1
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht
      exact int_rat_den _
  | lowerArea arcs w bn bd => exact rawTurns_den arcs _

private theorem array_getD_set_eq {α : Type} (arr : Array α) (idx i : Nat) (v d : α)
    (hidx : idx < arr.size) :
    (arr.set idx v).getD i d = if i = idx then v else arr.getD i d := by
  by_cases hi : i = idx
  · subst hi
    simp [Array.getD_eq_getD_getElem?, hidx]
  · simp [Array.getD_eq_getD_getElem?, hi, Array.getElem?_set_ne hidx (Ne.symm hi)]

private theorem markUsedSites_getD (ts : DiskCovering.Energy.Schur.Exact.HermitianSchur.Terms 86) (acc : Array Bool)
    (hsz : acc.size = 86) (s : Site) :
    (Lower.NativeKernel.markUsedSites (ts.map encodeIntTerm) acc).getD s.val false =
      (acc.getD s.val false || (ts.flatMap fun (_, a) => DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites a).contains s) := by
  induction ts generalizing acc with
  | nil => simp [Lower.NativeKernel.markUsedSites]
  | cons item rest ih =>
    rcases item with ⟨q, atom⟩
    cases atom with
    | norm a =>
      have ha : a.val < acc.size := by rw [hsz]; exact a.isLt
      simp only [List.map_cons, encodeIntTerm, Lower.NativeKernel.markUsedSites, ha, ↓reduceDIte,
        beq_self_eq_true, ↓reduceIte]
      rw [ih _ (by simpa using hsz), array_getD_set_eq acc a.val s.val true false ha]
      simp only [List.flatMap_cons, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites, List.cons_append, List.nil_append,
        List.contains_cons]
      by_cases h : s = a
      · subst h; simp
      · have hv : s.val ≠ a.val := fun heq => h (Fin.ext heq)
        simp [hv, beq_false_of_ne h]
    | rod a b =>
      have ha : a.val < acc.size := by rw [hsz]; exact a.isLt
      have hb : b.val < (acc.set a.val true).size := by simp [hsz]
      simp only [List.map_cons, encodeIntTerm, Lower.NativeKernel.markUsedSites, ha, ↓reduceDIte,
        show ((1 : UInt8) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, hb]
      rw [ih _ (by simpa using hsz), array_getD_set_eq _ b.val s.val true false hb,
        array_getD_set_eq acc a.val s.val true false ha]
      simp only [List.flatMap_cons, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites, List.cons_append, List.nil_append,
        List.contains_cons]
      by_cases h1 : s = a
      · subst h1
        by_cases h2 : s = b <;> simp [h2]
      · have hv1 : s.val ≠ a.val := fun heq => h1 (Fin.ext heq)
        by_cases h2 : s = b
        · subst h2; simp
        · have hv2 : s.val ≠ b.val := fun heq => h2 (Fin.ext heq)
          simp [hv1, hv2, beq_false_of_ne h1, beq_false_of_ne h2]
    | cross a b =>
      have ha : a.val < acc.size := by rw [hsz]; exact a.isLt
      have hb : b.val < (acc.set a.val true).size := by simp [hsz]
      simp only [List.map_cons, encodeIntTerm, Lower.NativeKernel.markUsedSites, ha, ↓reduceDIte,
        show ((2 : UInt8) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, hb]
      rw [ih _ (by simpa using hsz), array_getD_set_eq _ b.val s.val true false hb,
        array_getD_set_eq acc a.val s.val true false ha]
      simp only [List.flatMap_cons, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites, List.cons_append, List.nil_append,
        List.contains_cons]
      by_cases h1 : s = a
      · subst h1
        by_cases h2 : s = b <;> simp [h2]
      · have hv1 : s.val ≠ a.val := fun heq => h1 (Fin.ext heq)
        by_cases h2 : s = b
        · subst h2; simp
        · have hv2 : s.val ≠ b.val := fun heq => h2 (Fin.ext heq)
          simp [hv1, hv2, beq_false_of_ne h1, beq_false_of_ne h2]

private theorem support_eq_usedSites_map (ts : DiskCovering.Energy.Schur.Exact.HermitianSchur.Terms 86) :
    (List.range 86).filter
      (fun i => (Lower.NativeKernel.markUsedSites (ts.map encodeIntTerm)
        (Array.replicate 86 false)).getD i false) =
      (DiskCovering.N28.Lower.Energy.Area.SupportedSchur.usedSites ts).map Fin.val := by
  unfold DiskCovering.N28.Lower.Energy.Area.SupportedSchur.usedSites
  have hrange : List.range 86 = (List.finRange 86).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hrange, List.filter_map]
  congr 1
  apply List.filter_congr
  intro s _
  have hget := markUsedSites_getD ts (Array.replicate 86 false) (by simp) s
  have hrep : (Array.replicate 86 false).getD s.val false = false := by
    simp [Array.getD_eq_getD_getElem?, s.isLt]
  simpa [hrep] using hget

private theorem buildIdxMap_getD (l : List Nat) (pos : Nat) (acc : Array Nat)
    (hsz : acc.size = 86) (hlt : ∀ x ∈ l, x < 86) (hnd : l.Nodup) (x : Nat) (hx : x ∈ l) :
    (Lower.NativeKernel.buildIdxMap l pos acc).getD x 0 = pos + l.idxOf x := by
  induction l generalizing pos acc with
  | nil => cases hx
  | cons a rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have ha : a < acc.size := by rw [hsz]; exact hlt a List.mem_cons_self
    unfold Lower.NativeKernel.buildIdxMap
    simp only [ha, ↓reduceDIte]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hnot : ∀ (m : List Nat) (p : Nat) (arr : Array Nat),
          x ∉ m → (Lower.NativeKernel.buildIdxMap m p arr).getD x 0 = arr.getD x 0 := by
        intro m
        induction m with
        | nil => intros; rfl
        | cons b bs ihb =>
          intro p arr hxm
          have hxb : x ≠ b := fun h => hxm (h ▸ List.mem_cons_self)
          have hxm' : x ∉ bs := fun h => hxm (List.mem_cons_of_mem b h)
          unfold Lower.NativeKernel.buildIdxMap
          split
          · rename_i hb
            rw [ihb _ _ hxm', array_getD_set_eq arr b x p 0 hb, ite_eq_right hxb]
          · exact ihb _ _ hxm'
      rw [hnot rest (pos + 1) _ hnd'.1, array_getD_set_eq acc x x pos 0 ha]
      simp
    · have hne : x ≠ a := fun h => hnd'.1 (h ▸ hmem)
      rw [ih (pos + 1) (acc.set a pos) (by simpa using hsz)
        (fun y hy => hlt y (List.mem_cons_of_mem a hy)) hnd'.2 hmem]
      rw [List.idxOf_cons_ne rest (Ne.symm hne)]
      omega

private theorem restrictTerms_of_used (support : List Site) (ts : DiskCovering.Energy.Schur.Exact.HermitianSchur.Terms 86)
    (hcov : ∀ x ∈ ts, ∀ s ∈ DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites x.2, s ∈ support) :
    ∃ compressed,
      DiskCovering.N28.Lower.Energy.Area.SupportedSchur.restrictTerms support ts = some compressed ∧
      DiskCovering.Energy.Schur.SharedSchurKernel.relabel support.get compressed = ts ∧
      ((∀ x ∈ ts, x.1.den = 1) →
        DiskCovering.Energy.Schur.Exact.HermitianSchur.commonDen compressed = 1 ∧
        compressed.map DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm =
          (ts.map encodeIntTerm).map fun (tag, a, b, w) =>
            if tag == 0 then (0, (support.map Fin.val).idxOf a, 0, w, 1)
            else (tag, (support.map Fin.val).idxOf a, (support.map Fin.val).idxOf b, w, 1)) := by
  induction ts with
  | nil =>
    refine ⟨[], rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | cons item rest ih =>
    rcases item with ⟨q, atom⟩
    have hcov_r : ∀ x ∈ rest, ∀ s ∈ DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites x.2, s ∈ support :=
      fun x hx => hcov x (List.mem_cons_of_mem _ hx)
    obtain ⟨comp, hcomp, hrel, htail⟩ := ih hcov_r
    have hidx_val (s : Site) (hs : s ∈ support) :
        (support.map Fin.val).idxOf s.val = support.idxOf s := by
      clear ih hcov hcov_r comp hcomp hrel htail
      induction support with
      | nil => cases hs
      | cons u us ihu =>
        rcases List.mem_cons.mp hs with rfl | hs'
        · simp
        · by_cases heq : u = s
          · subst heq; simp
          · have hveq : u.val ≠ s.val := fun h => heq (Fin.ext h)
            simp [List.idxOf_cons_ne, heq, hveq, ihu hs']
    cases atom with
    | norm a =>
      have ha : a ∈ support := hcov _ List.mem_cons_self a (by simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites])
      have hlt : support.idxOf a < support.length := List.idxOf_lt_length_of_mem ha
      refine ⟨(q, .norm ⟨support.idxOf a, hlt⟩) :: comp, ?_, ?_, ?_⟩
      · simp only [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.restrictTerms, List.mapM_cons, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.restrict,
          DiskCovering.N28.Lower.Energy.Area.SupportedSchur.index, hlt, ↓reduceDIte, bind, Option.bind, pure]
        change (Option.bind (DiskCovering.N28.Lower.Energy.Area.SupportedSchur.restrictTerms support rest) fun x =>
          some ((q, DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.norm ⟨support.idxOf a, hlt⟩) :: x)) = _
        rw [hcomp]; rfl
      · simp only [DiskCovering.Energy.Schur.SharedSchurKernel.relabel, List.map_cons, DiskCovering.Energy.Schur.SharedSchurKernel.mapAtom]
        exact congrArg₂ List.cons (by simp) hrel
      · intro hden
        have hq1 : q.den = 1 := hden _ List.mem_cons_self
        have ht := htail (fun x hx => hden x (List.mem_cons_of_mem _ hx))
        refine ⟨?_, ?_⟩
        · change Nat.lcm q.den (DiskCovering.Energy.Schur.Exact.HermitianSchur.commonDen comp) = 1
          rw [hq1, ht.1]; rfl
        · simp only [List.map_cons, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm, encodeIntTerm, hq1,
            beq_self_eq_true, ↓reduceIte, hidx_val a ha, ht.2]
    | rod a b =>
      have ha : a ∈ support := hcov _ List.mem_cons_self a (by simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites])
      have hb : b ∈ support := hcov _ List.mem_cons_self b (by simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites])
      have hlta : support.idxOf a < support.length := List.idxOf_lt_length_of_mem ha
      have hltb : support.idxOf b < support.length := List.idxOf_lt_length_of_mem hb
      refine ⟨(q, .rod ⟨support.idxOf a, hlta⟩ ⟨support.idxOf b, hltb⟩) :: comp, ?_, ?_, ?_⟩
      · simp only [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.restrictTerms, List.mapM_cons, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.restrict,
          DiskCovering.N28.Lower.Energy.Area.SupportedSchur.index, hlta, hltb, ↓reduceDIte, bind, Option.bind, pure]
        change (Option.bind (DiskCovering.N28.Lower.Energy.Area.SupportedSchur.restrictTerms support rest) fun x =>
          some ((q, DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.rod ⟨support.idxOf a, hlta⟩ ⟨support.idxOf b, hltb⟩) :: x)) = _
        rw [hcomp]; rfl
      · simp only [DiskCovering.Energy.Schur.SharedSchurKernel.relabel, List.map_cons, DiskCovering.Energy.Schur.SharedSchurKernel.mapAtom]
        exact congrArg₂ List.cons (by simp) hrel
      · intro hden
        have hq1 : q.den = 1 := hden _ List.mem_cons_self
        have ht := htail (fun x hx => hden x (List.mem_cons_of_mem _ hx))
        refine ⟨?_, ?_⟩
        · change Nat.lcm q.den (DiskCovering.Energy.Schur.Exact.HermitianSchur.commonDen comp) = 1
          rw [hq1, ht.1]; rfl
        · simp only [List.map_cons, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm, encodeIntTerm, hq1,
            show ((1 : UInt8) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
            hidx_val a ha, hidx_val b hb, ht.2]
    | cross a b =>
      have ha : a ∈ support := hcov _ List.mem_cons_self a (by simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites])
      have hb : b ∈ support := hcov _ List.mem_cons_self b (by simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites])
      have hlta : support.idxOf a < support.length := List.idxOf_lt_length_of_mem ha
      have hltb : support.idxOf b < support.length := List.idxOf_lt_length_of_mem hb
      refine ⟨(q, .cross ⟨support.idxOf a, hlta⟩ ⟨support.idxOf b, hltb⟩) :: comp, ?_, ?_, ?_⟩
      · simp only [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.restrictTerms, List.mapM_cons, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.restrict,
          DiskCovering.N28.Lower.Energy.Area.SupportedSchur.index, hlta, hltb, ↓reduceDIte, bind, Option.bind, pure]
        change (Option.bind (DiskCovering.N28.Lower.Energy.Area.SupportedSchur.restrictTerms support rest) fun x =>
          some ((q, DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.cross ⟨support.idxOf a, hlta⟩ ⟨support.idxOf b, hltb⟩) :: x)) = _
        rw [hcomp]; rfl
      · simp only [DiskCovering.Energy.Schur.SharedSchurKernel.relabel, List.map_cons, DiskCovering.Energy.Schur.SharedSchurKernel.mapAtom]
        exact congrArg₂ List.cons (by simp) hrel
      · intro hden
        have hq1 : q.den = 1 := hden _ List.mem_cons_self
        have ht := htail (fun x hx => hden x (List.mem_cons_of_mem _ hx))
        refine ⟨?_, ?_⟩
        · change Nat.lcm q.den (DiskCovering.Energy.Schur.Exact.HermitianSchur.commonDen comp) = 1
          rw [hq1, ht.1]; rfl
        · simp only [List.map_cons, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm, encodeIntTerm, hq1,
            show ((2 : UInt8) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
            hidx_val a ha, hidx_val b hb, ht.2]

private theorem checkRawSchurWithOrder_eq (support : List Site) (ts : DiskCovering.Energy.Schur.Exact.HermitianSchur.Terms 86)
    (hnd : (support.map Fin.val).Nodup)
    (hcov : ∀ x ∈ ts, ∀ s ∈ DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites x.2, s ∈ support)
    (hden : ∀ x ∈ ts, x.1.den = 1) :
    Lower.NativeKernel.checkRawSchurWithOrder (support.map Fin.val) (ts.map encodeIntTerm) =
      DiskCovering.N28.Lower.Energy.Area.SupportedSchur.checkWithOrder support ts := by
  obtain ⟨comp, hcomp, hrel, htail⟩ := restrictTerms_of_used support ts hcov
  obtain ⟨hcd, hmap⟩ := htail hden
  unfold Lower.NativeKernel.checkRawSchurWithOrder DiskCovering.N28.Lower.Energy.Area.SupportedSchur.checkWithOrder
  dsimp only
  rw [hcomp]
  have hlen : (support.map Fin.val).length = support.length := List.length_map _
  have hlt : ∀ x ∈ support.map Fin.val, x < 86 := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact s.isLt
  have hcompress :
      Lower.NativeKernel.compressRawTerms
        (Lower.NativeKernel.buildIdxMap (support.map Fin.val) 0 (Array.replicate 86 0))
        (ts.map encodeIntTerm) =
      comp.map DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm := by
    rw [hmap]
    unfold Lower.NativeKernel.compressRawTerms
    apply List.map_congr_left
    intro item hitem
    obtain ⟨⟨q, atom⟩, hmem, rfl⟩ := List.mem_map.mp hitem
    cases atom with
    | norm a =>
      have ha : a.val ∈ support.map Fin.val :=
        List.mem_map.mpr ⟨a, hcov _ hmem a (by simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites]), rfl⟩
      simp only [encodeIntTerm, beq_self_eq_true, ↓reduceIte]
      rw [buildIdxMap_getD _ 0 _ (by simp) hlt hnd a.val ha, Nat.zero_add]
    | rod a b =>
      have ha : a.val ∈ support.map Fin.val :=
        List.mem_map.mpr ⟨a, hcov _ hmem a (by simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites]), rfl⟩
      have hb : b.val ∈ support.map Fin.val :=
        List.mem_map.mpr ⟨b, hcov _ hmem b (by simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites]), rfl⟩
      simp only [encodeIntTerm, show ((1 : UInt8) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [buildIdxMap_getD _ 0 _ (by simp) hlt hnd a.val ha,
        buildIdxMap_getD _ 0 _ (by simp) hlt hnd b.val hb, Nat.zero_add, Nat.zero_add]
    | cross a b =>
      have ha : a.val ∈ support.map Fin.val :=
        List.mem_map.mpr ⟨a, hcov _ hmem a (by simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites]), rfl⟩
      have hb : b.val ∈ support.map Fin.val :=
        List.mem_map.mpr ⟨b, hcov _ hmem b (by simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites]), rfl⟩
      simp only [encodeIntTerm, show ((2 : UInt8) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [buildIdxMap_getD _ 0 _ (by simp) hlt hnd a.val ha,
        buildIdxMap_getD _ 0 _ (by simp) hlt hnd b.val hb, Nat.zero_add, Nat.zero_add]
  simp only [hrel, decide_true, Bool.true_and, hcd, Nat.one_mul, hlen, hcompress]

private theorem buildAdjMaskInt_eq (n : Nat) (ts : DiskCovering.Energy.Schur.Exact.HermitianSchur.Terms 86)
    (adj : Array Nat) (mask : Nat) :
    Lower.NativeKernel.buildAdjMaskInt n (ts.map encodeIntTerm) adj mask =
      Lower.NativeKernel.buildAdjMask n (ts.map DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm) adj mask := by
  induction ts generalizing adj mask with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨q, atom⟩
    cases atom <;>
      simp only [List.map_cons, encodeIntTerm, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm,
        Lower.NativeKernel.buildAdjMaskInt, Lower.NativeKernel.buildAdjMask, ih]

private theorem testBit_one_shiftLeft (v x : Nat) :
    (1 <<< v).testBit x = decide (x = v) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases h : x = v
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem buildAdjMask_usedMask (ts : DiskCovering.Energy.Schur.Exact.HermitianSchur.Terms 86)
    (adj : Array Nat) (mask : Nat) (x : Nat) :
    (Lower.NativeKernel.buildAdjMask 86 (ts.map DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm) adj mask).2.testBit x =
      (mask.testBit x ||
        decide (∃ t ∈ ts, ∃ s ∈ DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites t.2, s.val = x)) := by
  induction ts generalizing adj mask with
  | nil =>
    simp [Lower.NativeKernel.buildAdjMask]
  | cons item rest ih =>
    rcases item with ⟨q, atom⟩
    cases atom with
    | norm a =>
      simp only [List.map_cons, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm, Lower.NativeKernel.buildAdjMask,
        a.isLt, ↓reduceIte, show ((0 : UInt8) != 0) = false by decide, Bool.false_and,
        Bool.false_eq_true]
      rw [ih]
      simp only [Nat.testBit_or, testBit_one_shiftLeft]
      by_cases hxa : x = a.val
      · subst hxa
        simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites]
      · simp only [hxa, decide_false, Bool.or_false]
        rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · rintro (h | ⟨t, ht, s, hs, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, s, hs, rfl⟩
        · rintro (h | ⟨t, ht, s, hs, hseq⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp ht with rfl | ht'
            · simp only [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites, List.mem_singleton] at hs
              subst hs
              exact absurd hseq.symm hxa
            · exact Or.inr ⟨t, ht', s, hs, hseq⟩
    | rod a b =>
      simp only [List.map_cons, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm, Lower.NativeKernel.buildAdjMask,
        a.isLt, b.isLt, ↓reduceIte, show ((1 : UInt8) != 0) = true by decide, decide_true,
        Bool.and_self]
      have hbody : ∀ adj',
          (Lower.NativeKernel.buildAdjMask 86 (rest.map DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm) adj'
            ((mask ||| (1 <<< a.val)) ||| (1 <<< b.val))).2.testBit x =
          (mask.testBit x ||
            decide (∃ t ∈ (q, DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.rod a b) :: rest,
              ∃ s ∈ DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites t.2, s.val = x)) := by
        intro adj'
        rw [ih]
        simp only [Nat.testBit_or, testBit_one_shiftLeft]
        by_cases hxa : x = a.val
        · subst hxa; simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites]
        · by_cases hxb : x = b.val
          · subst hxb; simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites]
          · simp only [hxa, hxb, decide_false, Bool.or_false]
            rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            constructor
            · rintro (h | ⟨t, ht, s, hs, rfl⟩)
              · exact Or.inl h
              · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, s, hs, rfl⟩
            · rintro (h | ⟨t, ht, s, hs, hseq⟩)
              · exact Or.inl h
              · rcases List.mem_cons.mp ht with rfl | ht'
                · simp only [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites, List.mem_cons, List.not_mem_nil, or_false] at hs
                  rcases hs with rfl | rfl
                  · exact absurd hseq.symm hxa
                  · exact absurd hseq.symm hxb
                · exact Or.inr ⟨t, ht', s, hs, hseq⟩
      split <;> exact hbody _
    | cross a b =>
      simp only [List.map_cons, DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm, Lower.NativeKernel.buildAdjMask,
        a.isLt, b.isLt, ↓reduceIte, show ((2 : UInt8) != 0) = true by decide, decide_true,
        Bool.and_self]
      have hbody : ∀ adj',
          (Lower.NativeKernel.buildAdjMask 86 (rest.map DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm) adj'
            ((mask ||| (1 <<< a.val)) ||| (1 <<< b.val))).2.testBit x =
          (mask.testBit x ||
            decide (∃ t ∈ (q, DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.cross a b) :: rest,
              ∃ s ∈ DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites t.2, s.val = x)) := by
        intro adj'
        rw [ih]
        simp only [Nat.testBit_or, testBit_one_shiftLeft]
        by_cases hxa : x = a.val
        · subst hxa; simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites]
        · by_cases hxb : x = b.val
          · subst hxb; simp [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites]
          · simp only [hxa, hxb, decide_false, Bool.or_false]
            rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            constructor
            · rintro (h | ⟨t, ht, s, hs, rfl⟩)
              · exact Or.inl h
              · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, s, hs, rfl⟩
            · rintro (h | ⟨t, ht, s, hs, hseq⟩)
              · exact Or.inl h
              · rcases List.mem_cons.mp ht with rfl | ht'
                · simp only [DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites, List.mem_cons, List.not_mem_nil, or_false] at hs
                  rcases hs with rfl | rfl
                  · exact absurd hseq.symm hxa
                  · exact absurd hseq.symm hxb
                · exact Or.inr ⟨t, ht', s, hs, hseq⟩
      split <;> exact hbody _

private theorem testBit_log2_of_ne_zero {m : Nat} (hm : m ≠ 0) : m.testBit m.log2 = true := by
  have hlt : 2 ^ m.log2 ≤ m := Nat.log2_self_le hm
  have hgt : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv : m / 2 ^ m.log2 = 1 := by
    have hpow : 2 ^ (m.log2 + 1) = 2 * 2 ^ m.log2 := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 1 ≤ m / 2 ^ m.log2 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
    have h2 : m / 2 ^ m.log2 < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
    omega
  rw [hdiv]
  rfl

private theorem testBit_dropHigh {m x : Nat} (hm : m ≠ 0) :
    (Lower.NativeKernel.dropHigh m).testBit x = (m.testBit x && decide (x ≠ m.log2)) := by
  unfold Lower.NativeKernel.dropHigh
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hx : x = m.log2
  · subst hx
    simp [testBit_log2_of_ne_zero hm]
  · simp [hx, Ne.symm hx]

private theorem pickMinDeg_testBit (adj : Array Nat) (rem fuel scan bestV bestDeg : Nat)
    (hsub : ∀ x, scan.testBit x = true → rem.testBit x = true)
    (hbest : rem.testBit bestV = true) :
    rem.testBit (Lower.NativeKernel.pickMinDeg adj rem fuel scan bestV bestDeg) = true := by
  induction fuel generalizing scan bestV bestDeg with
  | zero => exact hbest
  | succ fuel ih =>
    unfold Lower.NativeKernel.pickMinDeg
    split
    · exact hbest
    · rename_i hne
      have hsc : scan ≠ 0 := by
        intro h0
        apply hne
        simp [h0]
      have hsub' : ∀ x, (Lower.NativeKernel.dropHigh scan).testBit x = true → rem.testBit x = true := by
        intro x hx
        rw [testBit_dropHigh hsc, Bool.and_eq_true] at hx
        exact hsub x hx.1
      have hlog : rem.testBit scan.log2 = true := hsub scan.log2 (testBit_log2_of_ne_zero hsc)
      dsimp only
      split
      · exact ih _ _ _ hsub' hlog
      · exact ih _ _ _ hsub' hbest

private theorem clearBits_testBit (rem v x : Nat) :
    (Lower.NativeKernel.clearBits rem (1 <<< v)).testBit x =
      (rem.testBit x && decide (x ≠ v)) := by
  unfold Lower.NativeKernel.clearBits
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_one_shiftLeft]
  by_cases hx : x = v
  · subst hx
    cases rem.testBit x <;> simp
  · simp [hx]

private theorem testBit_and_shiftLeft_one (rem v : Nat) :
    ((rem &&& (1 <<< v)) == 0) = !(rem.testBit v) := by
  by_cases hb : rem.testBit v = true
  · simp only [hb, Bool.not_true, beq_eq_false_iff_ne]
    intro h0
    have htb : (rem &&& (1 <<< v)).testBit v = false := by rw [h0]; simp
    rw [Nat.testBit_and, hb, testBit_one_shiftLeft] at htb
    simp at htb
  · have hbf : rem.testBit v = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.not_false, beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
    by_cases hi : i = v
    · subst hi; simp [hbf]
    · simp [hi]

private theorem filter_clearBit_lt (n rem v : Nat) (hvn : v < n) (hb : rem.testBit v = true) :
    ((List.range n).filter fun x => (Lower.NativeKernel.clearBits rem (1 <<< v)).testBit x).length <
      ((List.range n).filter fun x => rem.testBit x).length := by
  have haux : ∀ (l : List Nat), l.Nodup → v ∈ l →
      (l.filter fun x => (Lower.NativeKernel.clearBits rem (1 <<< v)).testBit x).length + 1 =
        (l.filter fun x => rem.testBit x).length := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a as ih =>
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hfilt : as.filter (fun x => (Lower.NativeKernel.clearBits rem (1 <<< v)).testBit x) =
            as.filter (fun x => rem.testBit x) := by
          apply List.filter_congr
          intro x hx
          have hxv : x ≠ v := fun h => hnd'.1 (h ▸ hx)
          simp [clearBits_testBit, hxv]
        rw [List.filter_cons, List.filter_cons, clearBits_testBit, hb, hfilt]
        simp
      · have hav : a ≠ v := fun h => hnd'.1 (h ▸ hmem')
        have hstep : (Lower.NativeKernel.clearBits rem (1 <<< v)).testBit a = rem.testBit a := by
          rw [clearBits_testBit]; simp [hav]
        rw [List.filter_cons, List.filter_cons, hstep]
        have hih := ih hnd'.2 hmem'
        cases rem.testBit a
        · simpa using hih
        · simp only [↓reduceIte, List.length_cons]; omega
  have heq := haux (List.range n) List.nodup_range (List.mem_range.mpr hvn)
  omega

private theorem minDegLoop_spec (n : Nat) (adj : Array Nat) (rem fuel : Nat) (acc : List Nat)
    (hdom : ∀ x, rem.testBit x = true → x < n)
    (hfuel : ((List.range n).filter fun x => rem.testBit x).length ≤ fuel)
    (hnd : acc.Nodup)
    (hacc : ∀ x ∈ acc, x < n ∧ rem.testBit x = false) :
    let out := Lower.NativeKernel.minDegLoop n adj rem fuel acc
    out.Nodup ∧ (∀ x ∈ out, x < n) ∧
      ∀ x, x ∈ out ↔ x ∈ acc ∨ rem.testBit x = true := by
  induction fuel generalizing adj rem acc with
  | zero =>
    unfold Lower.NativeKernel.minDegLoop
    dsimp only
    have hrem0 : ∀ x, rem.testBit x = false := by
      intro x
      cases hx : rem.testBit x
      · rfl
      · have hxn : x < n := hdom x hx
        have hmem : x ∈ (List.range n).filter (fun y => rem.testBit y) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hxn, hx⟩
        have hpos : 0 < ((List.range n).filter (fun y => rem.testBit y)).length :=
          List.length_pos_of_mem hmem
        omega
    refine ⟨List.nodup_reverse.mpr hnd, fun x hx => (hacc x (List.mem_reverse.mp hx)).1, ?_⟩
    intro x
    simp [List.mem_reverse, hrem0 x]
  | succ fuel ih =>
    unfold Lower.NativeKernel.minDegLoop
    dsimp only
    by_cases hrem : rem = 0
    · subst hrem
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨List.nodup_reverse.mpr hnd, fun x hx => (hacc x (List.mem_reverse.mp hx)).1, ?_⟩
      intro x
      simp [List.mem_reverse]
    · set v := Lower.NativeKernel.pickMinDeg adj rem n rem rem.log2 (n + 1)
      have hv : rem.testBit v = true :=
        pickMinDeg_testBit adj rem n rem rem.log2 (n + 1) (fun _ h => h) (testBit_log2_of_ne_zero hrem)
      have hvn : v < n := hdom v hv
      have hbit : ((rem &&& (1 <<< v)) == 0) = false := by
        rw [testBit_and_shiftLeft_one, hv]; rfl
      simp only [hbit, Bool.false_eq_true, beq_iff_eq, hrem, ↓reduceIte]
      set rem' := Lower.NativeKernel.clearBits rem (1 <<< v)
      have hdom' : ∀ x, rem'.testBit x = true → x < n := by
        intro x hx
        rw [clearBits_testBit, Bool.and_eq_true] at hx
        exact hdom x hx.1
      have hfuel' : ((List.range n).filter fun x => rem'.testBit x).length ≤ fuel := by
        have hlt := filter_clearBit_lt n rem v hvn hv
        dsimp only [rem']
        omega
      have hv_not : v ∉ acc := fun hmem =>
        Bool.false_ne_true ((hacc v hmem).2.symm.trans hv)
      have hnd' : (v :: acc).Nodup := List.nodup_cons.mpr ⟨hv_not, hnd⟩
      have hacc' : ∀ x ∈ v :: acc, x < n ∧ rem'.testBit x = false := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hvn, by simp [rem', clearBits_testBit]⟩
        · exact ⟨(hacc x hx').1, by simp [rem', clearBits_testBit, (hacc x hx').2]⟩
      have hrec := ih (Lower.NativeKernel.fillInMask adj (adj.getD v 0 &&& rem) n (adj.getD v 0 &&& rem))
        rem' (v :: acc) hdom' hfuel' hnd' hacc'
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      intro x
      rw [hrec.2.2 x]
      simp only [List.mem_cons, rem', clearBits_testBit, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hxv : x = v
      · subst hxv; simp [hv]
      · tauto

private theorem checkRawSchur_eq (qs : List Lower.NativeKernel.RawCharge) :
    Lower.NativeKernel.checkRawSchur qs =
      DiskCovering.N28.Lower.Energy.Area.SupportedSchur.check (((qs.map fromRawCharge).flatMap Charge.terms).map schurTerm) := by
  set ts := ((qs.map fromRawCharge).flatMap Charge.terms).map schurTerm
  have hflat : qs.flatMap Lower.NativeKernel.rawChargeTerms = ts.map encodeIntTerm := by
    simp only [ts, List.map_flatMap, List.flatMap_map]
    induction qs with
    | nil => rfl
    | cons q rest ih =>
      simp only [List.flatMap_cons, rawChargeTerms_eq, ih]
  have hden : ∀ x ∈ ts, x.1.den = 1 := by
    intro x hx
    simp only [ts, List.map_flatMap, List.flatMap_map, List.mem_flatMap] at hx
    obtain ⟨q, _, hqx⟩ := hx
    exact rawChargeTerms_den q x hqx
  have hcov_used : ∀ x ∈ ts, ∀ s ∈ DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites x.2, s ∈ DiskCovering.N28.Lower.Energy.Area.SupportedSchur.usedSites ts := by
    intro x hx s hs
    unfold DiskCovering.N28.Lower.Energy.Area.SupportedSchur.usedSites
    rw [List.mem_filter]
    refine ⟨List.mem_finRange s, List.contains_iff_mem.mpr ?_⟩
    exact List.mem_flatMap.mpr ⟨x, hx, hs⟩
  have hnd_used : ((DiskCovering.N28.Lower.Energy.Area.SupportedSchur.usedSites ts).map Fin.val).Nodup := by
    rw [List.nodup_map_iff Fin.val_injective]
    exact (List.nodup_finRange 86).filter _
  -- Properties of minDegOrder
  set adjMask := Lower.NativeKernel.buildAdjMask 86 (ts.map DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm) (Array.replicate 86 0) 0
  have hdom : ∀ x, adjMask.2.testBit x = true → x < 86 := by
    intro x hx
    rw [buildAdjMask_usedMask] at hx
    simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hx
    obtain ⟨_, _, s, _, rfl⟩ := hx
    exact s.isLt
  have hfuel : ((List.range 86).filter fun x => adjMask.2.testBit x).length ≤ 86 := by
    have h1 := List.length_filter_le (fun x => adjMask.2.testBit x) (List.range 86)
    simpa using h1
  have hord_spec := minDegLoop_spec 86 adjMask.1 adjMask.2 86 [] hdom hfuel List.nodup_nil (by simp)
  have hord_eq : Lower.NativeKernel.minDegOrderInt 86 (ts.map encodeIntTerm) =
      Lower.NativeKernel.minDegOrder 86 (ts.map DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm) := by
    unfold Lower.NativeKernel.minDegOrderInt Lower.NativeKernel.minDegOrder
    rw [buildAdjMaskInt_eq]
  have hord_map : (DiskCovering.N28.Lower.Energy.Area.SupportedSchur.orderedSites ts).map Fin.val =
      Lower.NativeKernel.minDegOrder 86 (ts.map DiskCovering.N28.Lower.Energy.Area.SupportedSchur.encodeTerm) := by
    unfold DiskCovering.N28.Lower.Energy.Area.SupportedSchur.orderedSites
    have haux : ∀ (l : List Nat), (∀ x ∈ l, x < 86) →
        (l.filterMap fun i => if h : i < 86 then some (⟨i, h⟩ : Site) else none).map Fin.val = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a as ih =>
        have ha : a < 86 := hl a List.mem_cons_self
        simp [ha, ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
    exact haux _ hord_spec.2.1
  have hcov_ord : ∀ x ∈ ts, ∀ s ∈ DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sites x.2, s ∈ DiskCovering.N28.Lower.Energy.Area.SupportedSchur.orderedSites ts := by
    intro x hx s hs
    unfold DiskCovering.N28.Lower.Energy.Area.SupportedSchur.orderedSites
    rw [List.mem_filterMap]
    refine ⟨s.val, ?_, by simp [s.isLt]⟩
    change s.val ∈ Lower.NativeKernel.minDegLoop 86 adjMask.1 adjMask.2 86 []
    rw [hord_spec.2.2]
    right
    rw [buildAdjMask_usedMask]
    simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq]
    exact ⟨x, hx, s, hs, rfl⟩
  have hnd_ord : ((DiskCovering.N28.Lower.Energy.Area.SupportedSchur.orderedSites ts).map Fin.val).Nodup := by
    rw [hord_map]
    exact hord_spec.1
  unfold Lower.NativeKernel.checkRawSchur DiskCovering.N28.Lower.Energy.Area.SupportedSchur.check
  dsimp only
  rw [hflat, hord_eq, ← hord_map, support_eq_usedSites_map ts]
  rw [checkRawSchurWithOrder_eq (DiskCovering.N28.Lower.Energy.Area.SupportedSchur.orderedSites ts) ts hnd_ord hcov_ord hden,
    checkRawSchurWithOrder_eq (DiskCovering.N28.Lower.Energy.Area.SupportedSchur.usedSites ts) ts hnd_used hcov_used hden]
  cases DiskCovering.N28.Lower.Energy.Area.SupportedSchur.checkWithOrder (DiskCovering.N28.Lower.Energy.Area.SupportedSchur.orderedSites ts) ts <;> rfl

theorem checkRawPriceRow_eq (r : Lower.NativeKernel.RawPriceRow) :
    Lower.NativeKernel.checkRawPriceRow r = check (fromRawPriceRow r) := by
  unfold Lower.NativeKernel.checkRawPriceRow check checkMatrix fromRawPriceRow
  dsimp only
  rw [rawBudgetTotal_neg, List.all_map]
  have hlow : r.charges.all Lower.NativeKernel.rawLowerOK =
      r.charges.all (Charge.lowerOK ∘ fromRawCharge) := by
    congr 1
    funext q
    exact rawLowerOK_eq q
  rw [hlow, checkRawSchur_eq]

@[no_expose] def acceptsFast (p : Exact.Certificate.CompactData.Payload) (ks : List Nat) : Bool :=
  match Lower.NativeKernel.decodeCompact p.size p.encoded with
  | none => false
  | some values =>
    if values.getD 0 0 == -1 then
      Lower.NativeKernel.acceptsRawPriceValues values ks
    else
      match Exact.Certificate.CompactData.readList readStoredRow ⟨values, 0⟩ with
      | none => false
      | some (v, c) =>
        if c.offset = values.size then
          decide (v.map Row.key = ks) && v.all check
        else false

private theorem acceptsFast_eq (p : Exact.Certificate.CompactData.Payload) (ks : List Nat) :
    acceptsFast p ks = accepts p ks := by
  unfold acceptsFast accepts decode
  cases hdc : Lower.NativeKernel.decodeCompact p.size p.encoded with
  | none => rfl
  | some values =>
    dsimp only [bind, Option.bind]
    by_cases hneg : (values.getD 0 0 == -1) = true
    · simp only [hneg, ↓reduceIte, Lower.NativeKernel.acceptsRawPriceValues]
      cases hraw : Lower.NativeKernel.decodeRawPriceRows values with
      | none => rfl
      | some rows =>
        simp only [Option.map_some, List.map_map, List.all_map]
        have hkeys : (Row.key ∘ fromRawPriceRow) = Lower.NativeKernel.RawPriceRow.key := rfl
        have hchk : rows.all Lower.NativeKernel.checkRawPriceRow =
            rows.all (check ∘ fromRawPriceRow) := by
          congr 1
          funext r
          exact checkRawPriceRow_eq r
        rw [hkeys, hchk]
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
      cases hread : Exact.Certificate.CompactData.readList readStoredRow ⟨values, 0⟩ with
      | none => rfl
      | some vc =>
        rcases vc with ⟨v, c⟩
        dsimp only
        by_cases hoff : c.offset = values.size <;> simp [hoff]

@[csimp] theorem accepts_eq_fast : accepts = acceptsFast :=
  funext fun p => funext fun ks => (acceptsFast_eq p ks).symm

structure Block (ks : List Nat) extends Exact.Certificate.IndexedBlocks.DecodedBlock decode where
  keys_eq : rows.map Row.key = ks
  checked_rows : ∀ r ∈ rows, check r = true

def checked (p : Exact.Certificate.CompactData.Payload) (ks : List Nat) (ok : accepts p ks = true) : Block ks := by
  cases hd : decode p with
  | none => simp [accepts,hd] at ok
  | some rs =>
    rw [accepts,hd] at ok
    obtain ⟨hk,hr⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨⟨p,rs,by simp [hd],by simp [hd]⟩,of_decide_eq_true hk,List.all_eq_true.mp hr⟩

end DiskCovering.N28.Lower.Energy.Area.Network
