module

public import DiskCovering.N18.Lower.Classification.PhysicalAngleLift
public import DiskCovering.Geometry.Rod.RodAngleCertificate
public import DiskCovering.N18.Lower.Classification.Transport
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency

@[expose] public section

/-!
Every angular window is certified by a path in the SAME auxiliary graph.

The finite computation only locates four or six actual rods. Its soundness
uses arbitrary real positions satisfying those rods and the actual cyclic
anchor gaps. In particular, no angle realization is assumed in order to
enter the finite check: it runs on the complete 103731-parameter domain,
before angular pruning. Both extreme owners' full responsibilities are
included in the span `w.span + 1`.
-/

namespace DiskCovering.N18.Lower.Classification.Census
open Root (arcCapA fourRodCap sine_fourRodCap_gt sine_sixRodCap_gt sixRodCap thresholdU)
open Geometry.Basic (length length_le_of_sq_le)

open scoped BigOperators
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.Census.PhysicalAngleBase

abbrev rodPathCheck := Geometry.Rod.RodAngleCertificate.pathCheck

/-- The sentinel is deliberately outside the face table. A missing witness
therefore cannot pass the subsequent literal rod check. -/
def firstCoface (fs : Faces) (u v : Nat) : Nat :=
  ((List.range fs.length).find? (fun j =>
    (fs.getD j []).contains u && (fs.getD j []).contains v)).getD fs.length

/-- Cache the small discrete search once per model, rather than repeating
the face search for every window and every possible middle centre. -/
def cofaceTable (fs : Faces) : Array (Array Nat) :=
  Array.ofFn (fun u : Fin 18 => Array.ofFn
    (fun v : Fin 18 => firstCoface fs u.val v.val))

def lookupCoface (table : Array (Array Nat)) (fallback u v : Nat) : Nat :=
  (table.getD u #[]).getD v fallback

def middleCenter (table : Array (Array Nat)) (faceCount u v : Nat) : Nat :=
  ((List.range 18).find? (fun x =>
    decide (lookupCoface table faceCount u x < faceCount) &&
    decide (lookupCoface table faceCount x v < faceCount))).getD 0

def windowIndex (B : Nat) (z : Int) : Nat := (z%(B : Int)).toNat

def fourRodPath (B : Nat) (fs : Faces) (table : Array (Array Nat))
    (w : CyclicWindow) : List Nat :=
  let u := windowIndex B w.first
  let v := windowIndex B (w.first+(w.span : Int))
  [windowIndex B (w.first-1), B+u,
    B+18+lookupCoface table fs.length u v, B+v, v]

def sixRodPath (B : Nat) (fs : Faces) (table : Array (Array Nat))
    (w : CyclicWindow) : List Nat :=
  let u := windowIndex B w.first
  let v := windowIndex B (w.first+(w.span : Int))
  let x := middleCenter table fs.length u v
  [windowIndex B (w.first-1), B+u,
    B+18+lookupCoface table fs.length u x, B+x,
    B+18+lookupCoface table fs.length x v, B+v, v]

def windowRodCheck (B : Nat) (fs : Faces) (rods : List Rod)
    (table : Array (Array Nat)) (w : CyclicWindow) : Bool :=
  let a := windowIndex B (w.first-1)
  let b := windowIndex B (w.first+(w.span : Int))
  if w.cap=19708 then
    decide (w.span+1≤8) && rodPathCheck rods 4 a b (fourRodPath B fs table w)
  else if w.cap=33621 then
    decide (w.span+1≤7) && rodPathCheck rods 6 a b (sixRodPath B fs table w)
  else false

def modelRodCheck (m : NormalForm) : Bool :=
  let fs := modelFaces m
  let rods := auxiliaryRods m.kernel.branch.B fs
  let table := cofaceTable fs
  (modelWindows m).all (windowRodCheck m.kernel.branch.B fs rods table)

def allWindowRodsCheck : Bool := fullDomain.all modelRodCheck

theorem admissible_window_rods_of_check (hchecked : allWindowRodsCheck=true) {m : NormalForm} (hm : Admissible m)
    {w : CyclicWindow} (hw : w∈modelWindows m) :
    windowRodCheck m.kernel.branch.B (modelFaces m)
      (auxiliaryRods m.kernel.branch.B (modelFaces m))
      (cofaceTable (modelFaces m)) w=true := by
  have hall := List.all_eq_true.mp hchecked m
    (admissible_mem_fullDomain hm)
  exact List.all_eq_true.mp hall w hw

noncomputable section

theorem actual_window_span_of_check (hchecked : allWindowRodsCheck=true) {m : NormalForm} (hm : Admissible m)
    (hB : 0<m.kernel.branch.B) {r : ℝ} (hr : 0≤r) (hrU : r≤(thresholdU : ℝ))
    (z : Nat → Point) (theta : Fin m.kernel.branch.B → ℝ)
    (ha : ∀ i, z i.val=boundaryPoint (theta i))
    (hz : RodsSatisfied m.kernel.branch.B (modelFaces m) z r)
    (hgap : ∀ i, 0≤successorGap hB theta i ∧ successorGap hB theta i≤9372/100000)
    {w : CyclicWindow} (hw : w∈modelWindows m) :
    liftTurn hB theta (w.first+(w.span : Int))-liftTurn hB theta (w.first-1)≤
      (w.cap : ℝ)/100000 := by
  have hcheck := admissible_window_rods_of_check hchecked hm hw
  let B := m.kernel.branch.B
  let fs := modelFaces m
  let table := cofaceTable fs
  have window (steps bound : Nat) (cap : ℚ) (path : List Nat)
      (hsize : w.span + 1 ≤ bound)
      (hpath : rodPathCheck (auxiliaryRods B fs) steps
        (windowIndex B (w.first-1)) (windowIndex B (w.first+(w.span : Int))) path = true)
      (hcap : 0 ≤ cap ∧ cap ≤ 1/2) (hbudget : (bound : ℚ) * arcCapA < 1-cap)
      (hmargin : (steps : ℝ) * (thresholdU : ℝ) < 2 * Real.sin (Real.pi * (cap : ℝ))) :
      liftTurn hB theta (w.first+(w.span : Int))-liftTurn hB theta (w.first-1) ≤ (cap : ℝ) := by
    let row : Geometry.Rod.RodAngleCertificate.Window := ⟨w.first-1, w.span+1, steps, path, cap⟩
    have stop : row.stop = w.first + (w.span : Int) := by
      simp only [row, Geometry.Rod.RodAngleCertificate.Window.stop, Nat.cast_add, Nat.cast_one]
      ring
    have budget : ((w.span+1 : Nat) : ℚ) * arcCapA < 1-cap := by
      have hn : 0 ≤ arcCapA := by norm_num [arcCapA]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hn).trans_lt hbudget
    have gate : row.check (auxiliaryRods B fs) (windowIndex B) arcCapA = true := by
      unfold Geometry.Rod.RodAngleCertificate.Window.check
      rw [stop]
      exact Bool.and_eq_true_iff.mpr ⟨hpath, decide_eq_true ⟨hcap.1,hcap.2,budget⟩⟩
    have anchors (i : Int) : z (windowIndex B i) = boundaryPoint (liftTurn hB theta i) := by
      rw [boundaryPoint_liftTurn]
      exact ha (cyclicIndex B hB i)
    have gaps (i : Int) : 0 ≤ liftTurn hB theta (i+1)-liftTurn hB theta i ∧
        liftTurn hB theta (i+1)-liftTurn hB theta i ≤ (arcCapA : ℝ) := by
      rw [liftTurn_step]
      have cap_eq : (arcCapA : ℝ) = 9372 / 100000 := by norm_num [arcCapA]
      rw [cap_eq]
      exact hgap (cyclicIndex B hB i)
    have sound := Geometry.Rod.RodAngleCertificate.window_sound gate hr hrU
      (fun e he => length_le_of_sq_le hr (hz e he)) anchors gaps hmargin
    rw [stop] at sound
    exact sound
  by_cases hc4 : w.cap=19708
  · simp only [windowRodCheck,hc4,ite_true,Bool.and_eq_true,decide_eq_true_eq] at hcheck
    have h := window 4 8 fourRodCap (fourRodPath B fs table w) hcheck.1 hcheck.2
      (by norm_num [fourRodCap]) (by norm_num [arcCapA, fourRodCap]) (by
        norm_num
        linarith [sine_fourRodCap_gt])
    norm_num [hc4, fourRodCap] at h ⊢
    exact h
  · by_cases hc6 : w.cap=33621
    · unfold windowRodCheck at hcheck
      rw [ite_eq_right hc4, ite_eq_left hc6] at hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      have h := window 6 7 sixRodCap (sixRodPath B fs table w) hcheck.1 hcheck.2
        (by norm_num [sixRodCap]) (by norm_num [arcCapA, sixRodCap]) (by
          norm_num
          linarith [sine_sixRodCap_gt])
      norm_num [hc6, sixRodCap] at h ⊢
      exact h
    · simp [windowRodCheck,hc4,hc6] at hcheck

/-- The complete angular realization is produced from the real physical
anchors and rods; its angle vector is literally their scaled theta. -/
def angleRealizationOfPhysicalModel_of_check (hchecked : allWindowRodsCheck=true) {m : NormalForm} (hm : Admissible m)
    (hB : 0<m.kernel.branch.B) {r : ℝ} (hr : 0≤r) (hrU : r≤(thresholdU : ℝ))
    (z : Nat → Point) (theta : Fin m.kernel.branch.B → ℝ)
    (ha : ∀ i, z i.val=boundaryPoint (theta i))
    (hz : RodsSatisfied m.kernel.branch.B (modelFaces m) z r)
    (hgap : ∀ i, 0≤successorGap hB theta i ∧ successorGap hB theta i≤9372/100000) :
    AngleRealization m :=
  angleRealizationOfAnchors m hB theta hgap
    (fun _ hw => actual_window_span_of_check hchecked hm hB hr hrU z theta ha hz hgap hw)

@[simp] theorem angleRealizationOfPhysicalModel_of_check_x (hchecked : allWindowRodsCheck=true) {m : NormalForm} (hm : Admissible m)
    (hB : 0<m.kernel.branch.B) {r : ℝ} (hr : 0≤r) (hrU : r≤(thresholdU : ℝ))
    (z : Nat → Point) (theta : Fin m.kernel.branch.B → ℝ)
    (ha : ∀ i, z i.val=boundaryPoint (theta i))
    (hz : RodsSatisfied m.kernel.branch.B (modelFaces m) z r) (hgap) (i) :
    (angleRealizationOfPhysicalModel_of_check hchecked hm hB hr hrU z theta ha hz hgap).x i=
      100000*theta i := rfl


end
end DiskCovering.N18.Lower.Classification.Census
