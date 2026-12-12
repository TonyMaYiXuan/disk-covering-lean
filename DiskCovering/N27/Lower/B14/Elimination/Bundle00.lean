module

public import DiskCovering.N27.Lower.Residual.B14Angle
public import DiskCovering.N27.Lower.Residual.PhysicalPositions
public import DiskCovering.Energy.Harmonic.RationalHarmonicCertificate
public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.Energy.Harmonic.HarmonicReplay
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic
public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N27.Lower.Residual.FullTransport
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

section
/-! The harmonic and angle certificates consume the same ordered rods,
the same boundary pair table, and the same exact rational conductances.
Actual support-word classification is not part of this certificate. -/
namespace DiskCovering.N27.Lower.B14.Elimination.Residual.B14Family
open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius)
open DiskCovering.N27.Lower.Residual (Geometry Hub Placement)
open Energy.Graph (weightedEnergy)
open Geometry.Basic (length)

open scoped BigOperators

abbrev Network := Energy.Harmonic.RationalHarmonicCertificate.Certificate 14 32 55 91

structure Certificate where
  geometry : Geometry
  network : Network
  angle : DiskCovering.N27.Lower.Residual.B14Angle.Certificate

def vertexLabel (v : Fin 46) : Hub ⊕ ℕ :=
  if v.val < 14 then .inl (.anchor v.val)
  else if v.val < 37 then .inr (v.val - 14)
  else .inl (.face (v.val - 37))

def rod (g : Geometry) (h : g.rods.length = 55) (e : Fin 55) : g.Rod :=
  ⟨e.val, by rw [h]; exact e.isLt⟩

def bindingCheck (d : Certificate) : Bool :=
  if h : d.geometry.rods.length = 55 then
    decide ((∀ e : Fin 55,
      (vertexLabel (d.network.edges e).1, vertexLabel (d.network.edges e).2) =
        d.geometry.endpoints (rod d.geometry h e)) ∧
      (∀ e : Fin 91, d.network.pairs e = ((d.angle.pairs e).left, (d.angle.pairs e).right) ∧
        d.network.coefficients e = (d.angle.pairs e).weight))
  else false

def check (d : Certificate) : Bool :=
  Energy.Harmonic.RationalHarmonicCertificate.check d.network && DiskCovering.N27.Lower.Residual.B14Angle.check d.angle && bindingCheck d

theorem bindings (d : Certificate) (h : bindingCheck d = true) :
    ∃ hl : d.geometry.rods.length = 55,
      (∀ e : Fin 55,
        (vertexLabel (d.network.edges e).1, vertexLabel (d.network.edges e).2) =
          d.geometry.endpoints (rod d.geometry hl e)) ∧
      (∀ e : Fin 91, d.network.pairs e = ((d.angle.pairs e).left, (d.angle.pairs e).right) ∧
        d.network.coefficients e = (d.angle.pairs e).weight) := by
  unfold bindingCheck at h
  split at h
  next hl => exact ⟨hl, of_decide_eq_true h⟩
  next hl => simp at h

theorem circle_chord (a b : ℝ) :
    sqDist (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) =
      2*(1-Real.cos (b-a)) := by
  rw [Real.cos_sub]
  dsimp [sqDist]
  nlinarith [Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq b]

theorem energy_binding (d : Certificate) (h : bindingCheck d = true)
    (g : Fin 14 → ℝ) (_hg : DiskCovering.N27.Lower.Residual.B14Angle.Domain g) (φ : ℝ)
    (hvalid : ∀ e, (d.angle.pairs e).Valid) :
    weightedEnergy d.network.pairs (fun e => (d.network.coefficients e : ℝ))
      (fun i => (Real.cos (φ+DiskCovering.N27.Lower.Residual.B14Angle.angles g i), Real.sin (φ+DiskCovering.N27.Lower.Residual.B14Angle.angles g i))) =
      DiskCovering.N27.Lower.Residual.B14Angle.energy d.angle g := by
  obtain ⟨_, _, hpairs⟩ := bindings d h
  unfold weightedEnergy DiskCovering.N27.Lower.Residual.B14Angle.energy
  apply Finset.sum_congr rfl
  intro e _
  rw [(hpairs e).1]
  dsimp only
  rw [(hpairs e).2, circle_chord]
  have hφ : (φ+DiskCovering.N27.Lower.Residual.B14Angle.angles g (d.angle.pairs e).right) -
      (φ+DiskCovering.N27.Lower.Residual.B14Angle.angles g (d.angle.pairs e).left) =
      DiskCovering.N27.Lower.Residual.B14Angle.angles g (d.angle.pairs e).right - DiskCovering.N27.Lower.Residual.B14Angle.angles g (d.angle.pairs e).left := by ring
  rw [hφ, DiskCovering.N27.Lower.Residual.B14Angle.angles_sub (hvalid e).1]
  ring

/-- All free positions come from one placement.  No center or witness can
be chosen again when changing a coefficient, a pair, or an angle bound. -/
theorem excluded (d : Certificate) (hd : check d = true)
    {n : ℕ} (p : Placement n) (centers : Fin n → Point) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ upperRadius)
    (g : Fin 14 → ℝ) (hg : DiskCovering.N27.Lower.Residual.B14Angle.Domain g) (φ : ℝ)
    (ha : ∀ i : Fin 14, p.anchors i.val =
      (Real.cos (φ+DiskCovering.N27.Lower.Residual.B14Angle.angles g i), Real.sin (φ+DiskCovering.N27.Lower.Residual.B14Angle.angles g i)))
    (hrods : p.FullPremises d.geometry centers s) : False := by
  have hh : Energy.Harmonic.RationalHarmonicCertificate.check d.network = true ∧
      DiskCovering.N27.Lower.Residual.B14Angle.check d.angle = true ∧ bindingCheck d = true := by
    simpa only [check, Bool.and_eq_true, and_assoc] using hd
  obtain ⟨hlen, hedges, _⟩ := bindings d hh.2.2
  have hupper := Energy.Harmonic.RationalHarmonicCertificate.sound d.network hh.1
    (fun i => φ+DiskCovering.N27.Lower.Residual.B14Angle.angles g i)
    (fun v => p.position centers (vertexLabel v)) (s^2)
    (by
      intro i
      simpa [vertexLabel, DiskCovering.N27.Lower.Residual.Placement.position_roles, Fin.val_castAdd, i.isLt] using ha i)
    (by
      intro e
      have h := hrods (rod d.geometry hlen e)
      rw [← hedges e] at h
      exact h)
  have hvalid : ∀ e, (d.angle.pairs e).Valid := by
    have hcheck : (∀ e, (d.angle.pairs e).Valid) ∧
        (∀ i, d.angle.price ≤ (DiskCovering.N27.Lower.Residual.B14Angle.deficitCoefficientBounds d.angle i).lo) ∧
        upperRadiusQ^2 < DiskCovering.N27.Lower.Residual.B14Angle.lower d.angle := of_decide_eq_true hh.2.1
    exact hcheck.1
  rw [energy_binding d hh.2.2 g hg φ hvalid] at hupper
  have hlower := DiskCovering.N27.Lower.Residual.B14Angle.check_sound d.angle hh.2.1 g hg
  nlinarith [upperRadius_pos]

end DiskCovering.N27.Lower.B14.Elimination.Residual.B14Family
end

section
/-! The actual ten B14 support words and four folded support cycles.
This generated data is tied to the two case inputs by the source adapter. -/
namespace DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus

def representatives : Fin 14 → Fin 9 → Fin 14 := ![
  ![0, 1, 2, 3, 4, 6, 8, 10, 12],
  ![0, 1, 2, 3, 5, 6, 8, 10, 12],
  ![0, 1, 2, 3, 5, 7, 8, 10, 12],
  ![0, 1, 2, 4, 5, 6, 8, 10, 12],
  ![0, 1, 2, 4, 5, 7, 8, 10, 12],
  ![0, 1, 2, 4, 5, 7, 9, 10, 12],
  ![0, 1, 2, 4, 5, 7, 9, 11, 12],
  ![0, 1, 2, 4, 6, 7, 8, 10, 12],
  ![0, 1, 2, 4, 6, 7, 9, 10, 12],
  ![0, 1, 3, 4, 6, 7, 9, 10, 12],
  ![0, 1, 3, 2, 4, 6, 8, 10, 12],
  ![0, 1, 3, 5, 4, 6, 8, 10, 12],
  ![0, 1, 3, 5, 7, 6, 8, 10, 12],
  ![0, 1, 3, 5, 7, 8, 6, 4, 2]]

end DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus
end

section
namespace DiskCovering.N27.Lower.B14.Elimination.Residual.B14Network
open DiskCovering.N27.Lower.Residual (Geometry)
open scoped Matrix

def edgeList : Array (Fin 46 × Fin 46) := #[(37, 29), (37, 28), (37, 14), (38, 30), (38, 29), (38, 15), (39, 31), (39, 30), (39, 16), (40, 32), (40, 31), (40, 17), (41, 33), (41, 32), (41, 18), (42, 34), (42, 33), (42, 20), (43, 35), (43, 34), (43, 22), (44, 36), (44, 35), (44, 24), (45, 28), (45, 36), (45, 26), (0, 14), (0, 15), (1, 15), (1, 16), (2, 16), (2, 17), (3, 17), (3, 18), (4, 18), (4, 19), (5, 19), (5, 20), (6, 20), (6, 21), (7, 21), (7, 22), (8, 22), (8, 23), (9, 23), (9, 24), (10, 24), (10, 25), (11, 25), (11, 26), (12, 26), (12, 27), (13, 27), (13, 14)]

def edges : Fin 55 → Fin 46 × Fin 46 := fun e => edgeList.getD e.val (0, 0)

def weights : Array ℚ := #[(5/499999999908), (18596008675/499999999908), (37191994217/999999999816), (5/499999999908), (5/499999999908), (5/499999999908), (5/499999999908), (5/499999999908), (5/499999999908), (5/499999999908), (5/499999999908), (5/499999999908), (37192007299/999999999816), (5/499999999908), (18596003981/499999999908), (45525658475/999999999816), (37192008175/999999999816), (26052791119/999999999816), (5829444793/124999999977), (15175219471/333333333272), (17727611107/499999999908), (45525676189/999999999816), (11658888101/249999999954), (5909211859/166666666636), (18596021137/499999999908), (3793807317/83333333318), (8684282087/333333333272), (4388368005/83333333318), (5/499999999908), (5/499999999908), (5/499999999908), (5/499999999908), (5/499999999908), (5/499999999908), (26330162873/499999999908), (25426133441/999999999816), (5/499999999908), (5/499999999908), (9415055867/333333333272), (12584606099/499999999908), (5/499999999908), (5/499999999908), (4799874815/166666666636), (28928720935/999999999816), (5/499999999908), (5/499999999908), (4821460229/166666666636), (28799294789/999999999816), (5/499999999908), (5/499999999908), (2097437951/83333333318), (28245214861/999999999816), (5/499999999908), (5/499999999908), (8475416195/333333333272)]

def pairList : Array (Fin 14 × Fin 14) := #[(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (3, 11), (3, 12), (3, 13), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 12), (4, 13), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (5, 13), (6, 7), (6, 8), (6, 9), (6, 10), (6, 11), (6, 12), (6, 13), (7, 8), (7, 9), (7, 10), (7, 11), (7, 12), (7, 13), (8, 9), (8, 10), (8, 11), (8, 12), (8, 13), (9, 10), (9, 11), (9, 12), (9, 13), (10, 11), (10, 12), (10, 13), (11, 12), (11, 13), (12, 13)]

def pairs : Fin 91 → Fin 14 × Fin 14 := fun e => pairList.getD e.val (0, 0)

def geometry : Geometry := ⟨14, 23, [[15, 14, 0], [16, 15, 1], [17, 16, 2], [18, 17, 3], [19, 18, 4], [20, 19, 6], [21, 20, 8], [22, 21, 10], [14, 22, 12]]⟩

def actual : DiskCovering.N27.Lower.B14.Elimination.Residual.B14Family.Network :=
  Energy.Harmonic.Exact.HarmonicReplay.propose edges (fun e => weights.getD e.val 0) pairs
    (Energy.Harmonic.Exact.HarmonicReplay.faceFirstOrder 14 32)

end DiskCovering.N27.Lower.B14.Elimination.Residual.B14Network
end

section
/-!
The finite support language for fourteen owners and nine shell edges.
Both directions and folded walks are retained.  The relation to actual
owner indices and to the fourteen physical networks is supplied separately.
-/
namespace DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus

open scoped BigOperators

abbrev Support := Fin 9 → Fin 14
abbrev Walk := Fin 8 → Fin 4

def shellNext (j : Fin 9) : Fin 9 := j + 1

/-- The only nonzero steps of cyclic span at most two. -/
def step : Fin 4 → Fin 14 := ![1, 2, 12, 13]

def stepNext (a : Fin 14) (d : Fin 4) : Fin 14 := a + step d

def Valid (u : Support) : Prop :=
  Function.Injective u ∧ ∀ j, ∃ d, stepNext (u j) d = u (shellNext j)

instance (u : Support) : Decidable (Valid u) := by
  unfold Valid
  infer_instance

def support (base : Fin 14) (w : Walk) (j : Fin 9) : Fin 14 :=
  Fin.induction (motive := fun _ : Fin 9 => Fin 14)
    base (fun i previous => stepNext previous (w i)) j

theorem support_zero (base : Fin 14) (w : Walk) : support base w 0 = base := by
  rfl

theorem support_succ (base : Fin 14) (w : Walk) (i : Fin 8) :
    support base w i.succ = stepNext (support base w i.castSucc) (w i) := by
  rfl

theorem shellNext_castSucc (i : Fin 8) : shellNext i.castSucc = i.succ := by
  fin_cases i <;> rfl

/-- The eight steps are chosen from the given support itself. The final
closing edge remains part of `Valid`; it is not assumed by the encoding. -/
theorem exists_walk (u : Support) (hu : Valid u) :
    ∃ base : Fin 14, ∃ w : Walk, support base w = u := by
  classical
  have hs (i : Fin 8) : ∃ d : Fin 4, stepNext (u i.castSucc) d = u i.succ := by
    simpa only [shellNext_castSucc] using hu.2 i.castSucc
  let w : Walk := fun i => (hs i).choose
  have hw (i : Fin 8) : stepNext (u i.castSucc) (w i) = u i.succ := (hs i).choose_spec
  refine ⟨u 0, w, ?_⟩
  funext j
  induction j using Fin.induction with
  | zero => exact support_zero _ _
  | succ i ih => rw [support_succ, ih, hw]

/-- Translating all owner labels preserves the complete finite condition. -/
theorem valid_translate_iff (base : Fin 14) (u : Support) :
    Valid (fun j => base + u j) ↔ Valid u := by
  constructor
  · intro h
    constructor
    · intro i j hij
      exact h.1 (congrArg (fun a : Fin 14 => base + a) hij)
    · intro j
      obtain ⟨d, hd⟩ := h.2 j
      refine ⟨d, ?_⟩
      apply add_left_cancel (a := base)
      simpa only [stepNext, add_assoc] using hd
  · intro h
    constructor
    · intro i j hij
      exact h.1 (add_left_cancel hij)
    · intro j
      obtain ⟨d, hd⟩ := h.2 j
      refine ⟨d, ?_⟩
      simpa only [stepNext, add_assoc] using congrArg (fun a : Fin 14 => base + a) hd

theorem support_translate (base : Fin 14) (w : Walk) :
    support base w = fun j => base + support 0 w j := by
  funext j
  induction j using Fin.induction with
  | zero => simp only [support_zero, add_zero]
  | succ i ih =>
      rw [support_succ, support_succ, ih]
      simp only [stepNext, add_assoc]

def shellRelabel (shift : Fin 9) (reverse : Bool) (j : Fin 9) : Fin 9 :=
  if reverse then shift - j else shift + j

/-- Reindex the nine shell edges, then use one rotation or reflection of
the owner cycle. The first owner index is normalized to zero. -/
def normalized (source : Fin 14) (shift : Fin 9)
    (reverseShell reverseOwner : Bool) (j : Fin 9) : Fin 14 :=
  let v := representatives source (shellRelabel shift reverseShell j) -
    representatives source shift
  if reverseOwner then -v else v

def Classified (u : Support) : Prop :=
  ∃ source : Fin 14, ∃ shift : Fin 9, ∃ reverseShell reverseOwner : Bool,
    u = normalized source shift reverseShell reverseOwner

instance (u : Support) : Decidable (Classified u) := by
  unfold Classified
  infer_instance

/-- Only one common owner-cycle translation is used for every shell edge. -/
def Represented (u : Support) : Prop :=
  ∃ base : Fin 14, ∃ source : Fin 14, ∃ shift : Fin 9,
    ∃ reverseShell reverseOwner : Bool,
      u = fun j => base + normalized source shift reverseShell reverseOwner j

/-- A complete check of zero-based walks extends to every actual starting
owner without repeating the finite census fourteen times. -/
theorem represented_of_normalized_census
    (hcomplete : ∀ w : Walk, Valid (support 0 w) → Classified (support 0 w))
    {u : Support} (hu : Valid u) : Represented u := by
  obtain ⟨base, w, he⟩ := exists_walk u hu
  have ht : Valid (support 0 w) := by
    have hb : Valid (fun j => base + support 0 w j) := by
      rw [← support_translate, he]
      exact hu
    exact (valid_translate_iff base _).mp hb
  obtain ⟨source, shift, reverseShell, reverseOwner, hc⟩ := hcomplete w ht
  refine ⟨base, source, shift, reverseShell, reverseOwner, ?_⟩
  rw [← he, support_translate, hc]

/-- Mathlib's explicit radix equivalence enumerates every eight-step walk,
including all folded ones, without enumerating arbitrary support functions. -/
def walkOfCode (code : Fin (4 ^ 8)) : Walk :=
  finFunctionFinEquiv.symm code

def checkCode (code : Fin (4 ^ 8)) : Bool :=
  let u := support 0 (walkOfCode code)
  decide (Valid u → Classified u)

def checkBlock (block : Fin 16) : Bool :=
  Exact.Certificate.FiniteRangeCheck.check checkCode (block.val * 4096) 4096

/-- The complete range of blocks checks every original radix code. -/
theorem normalized_of_blocks (h : ∀ block, checkBlock block = true)
    (w : Walk) (hw : Valid (support 0 w)) : Classified (support 0 w) := by
  have checked := Exact.Certificate.FiniteRangeCheck.all_of_blocks checkCode 4096 16
    (by decide) (by decide) h (finFunctionFinEquiv w)
  have row : Valid (support 0 (walkOfCode (finFunctionFinEquiv w))) →
      Classified (support 0 (walkOfCode (finFunctionFinEquiv w))) :=
    of_decide_eq_true checked
  exact (by simpa only [walkOfCode, Equiv.symm_apply_apply] using row :
    Valid (support 0 w) → Classified (support 0 w)) hw

theorem represented_of_blocks (h : ∀ block, checkBlock block = true)
    {u : Support} (hu : Valid u) : Represented u :=
  represented_of_normalized_census (normalized_of_blocks h) hu

end DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus
end

section
/-!
The nine-shell graph and its uniform relabeling. The maps act on the same
center, anchor and face labels for every rod. Reversing shell edges shifts
the shell-vertex map by one; reversing owner edges likewise shifts anchors.
-/
namespace DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph
open DiskCovering.N27.Lower.Residual (FullTransport Geometry)
open Geometry.Basic (length)
open DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus

def ownerLabel (i : Fin 14) : Fin 23 := i.castAdd 9
def shellLabel (j : Fin 9) : Fin 23 := Fin.natAdd 14 j

def corner (u : Support) (j : Fin 9) : Fin 3 → Fin 23 :=
  ![shellLabel (shellNext j), shellLabel j, ownerLabel (u j)]

def geometry (u : Support) : Geometry where
  B := 14
  N := 23
  faces := (List.finRange 9).map fun j =>
    [(corner u j 0).val, (corner u j 1).val, (corner u j 2).val]

theorem rods_length (u : Support) : (geometry u).rods.length = 55 := by rfl

def rod (u : Support) (e : Fin 55) : (geometry u).Rod :=
  ⟨e.val, by rw [rods_length]; exact e.isLt⟩

def faceRod (j : Fin 9) (k : Fin 3) : Fin 55 := ⟨3*j.val+k.val, by omega⟩
def anchorRod (i : Fin 14) (k : Fin 2) : Fin 55 := ⟨27+2*i.val+k.val, by omega⟩

theorem faceRod_get (u : Support) (j : Fin 9) (k : Fin 3) :
    (geometry u).rods.get (rod u (faceRod j k)) = (.face j.val, (corner u j k).val) := by
  fin_cases j <;> fin_cases k <;> rfl

theorem anchorRod_zero_get (u : Support) (i : Fin 14) :
    (geometry u).rods.get (rod u (anchorRod i 0)) = (.anchor i.val, (ownerLabel i).val) := by
  fin_cases i <;> rfl

theorem anchorRod_one_get (u : Support) (i : Fin 14) :
    (geometry u).rods.get (rod u (anchorRod i 1)) = (.anchor i.val, (ownerLabel (i+1)).val) := by
  fin_cases i <;> rfl

theorem rod_exhaustive : ∀ e : Fin 55,
    (∃ j k, e = faceRod j k) ∨ (∃ i k, e = anchorRod i k) := by
  decide +kernel

def targetSupport (source : Fin 14) (base : Fin 14) (shift : Fin 9)
    (reverseShell reverseOwner : Bool) : Support :=
  fun j => base + normalized source shift reverseShell reverseOwner j

def targetEdge (shift : Fin 9) (reverse : Bool) (k : Fin 9) : Fin 9 :=
  if reverse then shift - k else k - shift

def targetShell (shift : Fin 9) (reverse : Bool) (k : Fin 9) : Fin 9 :=
  if reverse then targetEdge shift reverse k + 1 else targetEdge shift reverse k

def targetOwner (source : Fin 14) (base : Fin 14) (shift : Fin 9)
    (reverse : Bool) (i : Fin 14) : Fin 14 :=
  let v := i - representatives source shift
  base + if reverse then -v else v

def targetAnchor (source : Fin 14) (base : Fin 14) (shift : Fin 9)
    (reverse : Bool) (i : Fin 14) : Fin 14 :=
  targetOwner source base shift reverse (if reverse then i + 1 else i)

def swapFace (reverse : Bool) (k : Fin 3) : Fin 3 :=
  if reverse then (![1, 0, 2] : Fin 3 → Fin 3) k else k

def swapAnchor (reverse : Bool) (k : Fin 2) : Fin 2 :=
  if reverse then (![1, 0] : Fin 2 → Fin 2) k else k

def targetRod (source : Fin 14) (base : Fin 14) (shift : Fin 9)
    (reverseShell reverseOwner : Bool) (e : Fin 55) : Fin 55 :=
  if h : e.val < 27 then
    let j : Fin 9 := ⟨e.val / 3, by omega⟩
    let k : Fin 3 := ⟨e.val % 3, Nat.mod_lt _ (by decide)⟩
    faceRod (targetEdge shift reverseShell j) (swapFace reverseShell k)
  else
    let i : Fin 14 := ⟨(e.val - 27) / 2, by have he := e.isLt; omega⟩
    let k : Fin 2 := ⟨(e.val - 27) % 2, Nat.mod_lt _ (by decide)⟩
    anchorRod (targetAnchor source base shift reverseOwner i) (swapAnchor reverseOwner k)

def transport (source : Fin 14) (base : Fin 14) (shift : Fin 9)
    (reverseShell reverseOwner : Bool) :
    FullTransport (geometry (representatives source))
      (geometry (targetSupport source base shift reverseShell reverseOwner)) where
  center := fun n =>
    if n < 14 then
      (targetOwner source base shift reverseOwner ⟨n % 14, Nat.mod_lt _ (by decide)⟩).val
    else
      14 + (targetShell shift reverseShell ⟨(n - 14) % 9, Nat.mod_lt _ (by decide)⟩).val
  anchor := fun n =>
    (targetAnchor source base shift reverseOwner ⟨n % 14, Nat.mod_lt _ (by decide)⟩).val
  face := fun n => (targetEdge shift reverseShell ⟨n % 9, Nat.mod_lt _ (by decide)⟩).val
  rod := fun e =>
    rod (targetSupport source base shift reverseShell reverseOwner)
      (targetRod source base shift reverseShell reverseOwner
        ⟨e.val, by simpa only [rods_length] using e.isLt⟩)

end DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph
end

section
/-! The first original B14 energy certificate uses the same ordered graph
as the first support representative, including all face and anchor rods. -/
namespace DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph

theorem first_source_geometry :
    geometry (DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus.representatives 0) = DiskCovering.N27.Lower.B14.Elimination.Residual.B14Network.geometry := by
  decide +kernel

end DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph
end

section
namespace DiskCovering.N27.Lower.B14.Elimination.Residual.B14SourcesData
open DiskCovering.Exact Exact.Certificate Exact.Interval
open DiskCovering.Exact.Certificate

def payload : CompactStream.Payload := ⟨4088, r"3-^O?2k0O8siJ=jfC1;0x_ojp(!@uPfCJIg?uycGx1fLmfCcG;bhVVxfxe)CkbnV^fJ(sMC7[d!sila3sK5uK1v-9@BOx6dXecHmRy0#ae.KHjQir6)ml^^x!6KtXMuuBSlszLw0H:o-XW#)K6&fGVMxg-S5,K!6#Wl5=;:MDQNT^?PZw05IE/&?$P1fC!/+vbTh&Pb*+!SLt9BDRiEQA!iF-)^&I#fARm8)*Z(Wy!v2JKpBZVEE&9EzJb$0DOfh/ZS0hTx,Hpyx=mnW6/sg2.ObP!PWig@)Y/0l[3+5KZfZT(kC!$)&@%.#!D1js9i.:QX!~*NG;uf^,DM9FMTlq:_0;/3owW51=-m7mXUNm--;B$z,$]Jg4]1jY;4x*DbPsWZ-!w:c6g,0U!Wxr6$9W(cqKW!2kdR@GvA2s6rSdqXe3?li8)qyCPy:f_9ZkB_Ufxwy%B^&gTT02^kOX03J,vubdM%B_Ufy-hNS?3l0g^6FdhI06tV4SU4tbNhH0/*AMb/IN+6EGr(~pOW(wSvT#m1JhR,kzdCR&!4OiOX0QJ&D9i!OBa?+vQSaoKBWDD739nlZo.kgDD8MY~;wZsy-&1]4U/DNFXnZh~KiL9w2Rz3*L4,-$w1G0,o?e~C%xxG0-F+F,x%VtDkfqWctq~_kjY;4IiH*]J4w%srDd?Ot,~dPfR7GsrOh7ci/IuL&hi,kvfGTx#9Wz7jozbaE1w:l-C,:0gGzj?ONPxN&07KJ)lLUv^Y:D,mH7P=.P?GiF(+rKKi4YgHw_;DpDX0-wM4(*BOr$m?UgkL)*C+=9N+/t7?pl1_1fX2X3):/!3K@vF#M,P^bT6I2Q6,OmKHYH~ucH97QjIHa5cq-.QGhw2rJvh[Xgp?q3F#oVLcopEA@zH:L#Dc%7J4,)$EBt~bj2;!%[9Zhu):T1Gs(w:7k-rNq5yNbcH?i4or(N%bcb$&QW^FuqBHu-aQzyTEX5(L]s0O/)^3DRlzJTQ@fv/gbh8wMl/i*nSI!Bt63kK)GNmyHCuaoj39?*tZR?h@.OOcw0:;+A88UwMQW)_%.D3%ACdyNpWar([v*ZchU$6%iKmvRQjpT$5#-J3@N!9/-vlNkngel]h:L9G3e+a,F6!6^pH.Ljk6krZ~Y9N=3l:gZZFb6(4fBg~q=0,OnLD%b,)1y+9i8flIr6@_zrj%DkgN*=?H%6r:dqFBagK*]uAmN@5AJM5wpO)sKMx[i&-9H,c4zm:eV2895ZeYDKXvxe@MFwofkIn^s3g&_F+n6E(Tv!7eF[UD;IP_9CnI~j=g2v#0G81!bH%Enl.C[o!Y:h)WP=qWCkp+$hKKXO#vF8lb2^!E;n:3^Pu@zKW1iwZ=Y@R[lzfK7f5[dT=K5)xuhUx?W*A%.;vL/SCiolp-S@G53KiGAd?nt:GSM^lV/Ai%*a%LvE-,-G=4igMibBB~F1g-7)L-+.p5k2S^9vIPPbP3JpL7gkL#JAlF3n7zZCvRFHB7qg*nU1fOgM_CaLXuV4GK=]5l8gb(NkpAcatWO/D2oi5GN(qR8]e5[8kC^euTJq=#h51%%M(U$(Wy!zoQ4+7zvqr7L^Tyt:bf-4$kw?4XF%~WSo8=r0z8QKAyo54ItM@H&;IYJp*DYat#ece8G;T&!?l,=DP@:40!/Y/hCqPL.n[$(DMVPmN/CXhqDc=HHux+Totx+qIwXMsF7n*!P=:X.$S_wu2qSNS8[V5D50wTl.DUG:g+jB-v$_yGa7WGF.163hy7FL:y:P/[@$o4!H7P@[hDH4P!q6fgIfE&k0#OS70)&(R?$K8Rnx*B$x?.I4Q&1.IvnO&/$vvY0/n*scnE8[C+^htJ2$hO1.Jvu=+,jjZqE5Z8M_x(_dS(G-l0VJ6ZQ#ME5COkQREEid%[wR2y.;SljY;4mh/71T?zzO???a@cf(@:q9II4eW.oJbh6!Vp5*ba(AvH3AQ7_l:31gL(77]-1/^KWJK#t;9YY:wMA8nW.M;=2y4Rv0Du3-1zIRZP5nQn$28x(Zl5y2)@LtR%&s]9!OY~Yt4A+D[1Hs6[SkpfJtmmjM5:wexq3OFOUNNcM=(8:BBGDs6G1dU/A$5_@_1;a&YJD]BDi$s1TEi*94W(j&1FGA%l8Qh7%O#(z(nERw]03_c0ad6l^L/YxA3A$ib$MI+m]s.BQS(g5^(p;dNgb7tR%byHxiip4*1eZP)rx]JEL^@hTOMhkj0$*c,(gc8VH%t&n.YJbA7zLbk[:8)IvS47C40y^d]Th?@Nz9XUPT^2Lf.)ucHYOyIeO2&7Bw(5h5Ma6Lgq#B$-20z~1T$h-x..*TPL2r%5*xxxgqExvO%NnE2)*)x*qMPw8R=^cf.t&oT@0kznUe&AV1[=@&54k.NWshy!,5PKjVCe%3~NIKIN*j]B5~-j6nu%ngMw0ejVCef7!:LRiNPuZMw6K#D9FQtDg:nTDgziqYsWdkA%a+$Lr-QqfpI7:VNM8W61K$FK)lyTDt[o#gF+Aifg=]h+T1X_MHmB?k^,F-O;0r_2*E3CA)*Ic@*)y8PG.x(31VfmN2XY$sK7kSr~A~w)b1(,U/C!QIjXYsxwQgG2Q:eB(^j5*w815#=gbD+XAQwHl^G)6ha~TJ4RmT!odp5!Uq]wpz6/qvf-LO)h%m=G8FQdROcUMZ5*bZ!03+/hSmB)oAXN/^l*?ETiZD,iIXx1xet8h)+F8LY3P7qEHmce^M_^O[P$k.v3ij%E;WIHsDFQw-kgsiUJxYK-M$jeO2:8;kQ2ohHx+oF@1ciHKZDnP-dVqm0pig&^Sm37W8JWqEG7NU,8M8YC$WctgvzTPQ1ee(jW_q)8?hOCZ$1X]o07zn/*XJOB[XET=]xKb@bO/BOM,y2P@F.g=%twjTX1qD%cQZ@w8GxDS/yy8#=)u$hlz^cTMCyDWn*UXxMgrzIVmw+nI!zEH0COEXbINrismu~9lT=+?HgMb$:N#U+C~s!:U!O*$%TJ@bo$JsTi%o4QlsC3m(wn1F9I0d$5a::,:MX^]z1zjcT?f^3h@wNq:^xMlrU:Mr$*V@1dh[Y]X$vXm$ui0hdA$9KY2q(tDT.Q~GD@gED5$iDP?_a:*=jq)PZu4Ep@lA3lcuQT$0_J0h@w3fiHMkG:I8H]J?GI8v9OMda4.*kDQ07:-[4U~UVz4i1d6QhOjF-fTlKk9OA[GaK^!1[CS+SnJQr*jg;_uidH;^_DI3r4eM~Zkub=oh=e$fKr55vO5CgwbWRa.Yv#i9IF[CC1H;LdhtwS[.7c[CJejJ)G)WH-^/44sp6q)qUrW9GjT%trs9gOI_3LK6ABY+3)CO]5BEwErTDEMFJc7LHDRr8$_J=XRK7jvTU0zd&tkV:Bb2=re:o&W_Yf1MXS?AgY(6^.l=qUn::kY^Q,PYgEYJ]j=P9L!5e+9W&x1=d;V/iKos5C.&yKbNQPIud+kv[z6@zyZv_Hi,?.FGSuchy#~8ZOb30Vp-]C.ehoG;/Ueiq&X)t6?UYaF)c-#H_C*c(2xqgP_tQ!G0u1+2b#.Urg3MGOK*Hx1.d1l$/cJ*r1y;30Os7CZ#M1b;oSk)b4g~I$JX)yw~jCr.[Rd7#2MxRU&SjD0]H,w-#/O8@V7u538njo[A]#A)GEeT01jBye*go1uAx;9AOPgX0672!Pc&QkvdWUyK/Hr--f$#*Z0B%gcmO#J5XCL+;PFuZyg(e#i)29R/WK/Gcz[).7RZ62asXOGwFdA2cZNe0];CAc0[dSpw4eZy0^mSQVda*5T1n@F#UlP7q,OYQxs9F_.?m@,BP~*)B_co:?8wR?VM#~EwMJ)(NPxMFv7?8M7m6uo.w(uEFHz.KGsg+&f(rcy:.?~rYU&kZk2J09SC3So9w.7s5Lf6ocWu8sG_;HhEbvP6.%d;M1&x$Z*W]zeSSNxC&m6BavS*?+)@m~+IpUB*!61jUU27@P5b*.3/Z/pcCp5[%UH_e3#91/cX^ta3035a@UM7pY04*by4tM_L=y0Z=Wci,.Jzb_c0Z$Yz1d/69KJH_m&^&10V3Jc&p5zpsFTgx-n^a[?(,D@XFz;foRoo^n+fO7L,Z(U8%I0Y0(F5Z0yueJNh?2[sbXK9_USLLIM6vr?kVOXYJit7z&7W;l$Nazm,+ZVS]Ihb-?r#odGjh-EEAzjG!~jSD%mK.D126z=S-lVw0Lx_:mUCOcW2PCKuf$OYE#QCv98rkcQ3qhJzyZi4qCg1S1OO^4XLtZP!zjdOt&I&E=&VEaW(2N$MjwPcJw.%H5YOR;@m(aE6Uq,=P.z3/Kma%XH,H3;GLKP,ljVuLe,JM=Jo(]^d&4VZ68P$s=Botp=zo;(=$Bpob?VTL,OXhH/8qoDpa,AWAlJF9+RG=Q2B3y=NzkwXH3YS1f*9x!s370G6JS7rK@+qegW3cQ3I42EN,z*/Nzw*iS?.MoQ0NG**&.&Cp.V^-dp!aM6c6fr19%WMB=DGB62U:JDsLnm5BC0tWQ_-OfFRTW[v5DbH4qso;$DqR21%L3!C32rQg3a#bR&U,1^6W~29Xt486n+t-0QGUyF3LL!2zh@%Thph0AfcFrs*TL3Gm_zD2t#ws;/wLYDm-G/Fp%JP]EnRfj5BzT(*%N6eajT67,5xg%B7uqK&Iifq;.29Yd~$HUKU[w[VJuR)hske4^]s)BseEalk,8rGWB&fj0pLBsY-APDl@nWGuGX4L_7*.xesOY8W2/(9kd,JM*x0]MaA;nh&#UV3tE;8tOk^0AgGOc#-/p99~050tTXx,DtC25H$.~Wq~$OdT/94D7B@zL3d[-*f+R[0+jS0?AHg?/cO~)=YDdSBBS_)1RBmkG/&4i03QBz5Fly=b8Cy,fP+v%=jr_9I6#Es(@F7KLPKJh;o7jr),(hfFn#wlIv[Lu2Ca-wWV2lY8w]ys$^kGz:N~(*3^c3hYnA4XL8-:!VQ[250dMYm@ou*sG,Go(9^s8/52sVfbOFD:&Mae1W*lE7;!et*t(kF$ivt1%G-e#xJp,V/,*6()F]ZizR00h@Lbz]AkN_bi(H8&_5up1m2Y;]do,X?^C#-iWFD5btLH1jswIUNI00F-1c:$L,HI%dH7zi5oZUkL6ARyFJF$L=o0^ug$/_-q5=_3Okr+qCj!9YQ(B-&!?-VCA-s5j/%0Qi9cM+3@WcTNNiS$Dc@#?MW7D62ZvH~;gpaz4y.G[kY*=&yWc9H2ndkLy7-sR0J0?K@?YMOeNZL%Qv]oD:8N7*0MP@fSA-%9+jx89[v,BnzhydN*hWnpNRWEO,E1:E!bV=Bq0AZ+crS1[S0iU93=3AZi)UWXRw?hzpt+oos,#$@JVTR)B+32eHI67z7%IWOntCAVAc!Id~@J0tTUjkVit$7&QbL]C%n5,S8v[Im(q65(o[:h8r;CAmI)2:OcIVAk-uihDy[[5EChNIfw[~BFF::S?z.)19Aw+U.M6A:)aA,ZQ%hjGzM7O=[#59Y-manWb!B2A~(EG4b-&bZsEl^7UD.UOnKk]XiN@R@-NNiGvFV[E)bh4FIeTE070qaec%#KgbI=!UG[&.8u_6dI_7XtxHDxf,LQpG0tTm&Ian#k#U2csBKsGPnt%gHd!l2[4S44d)H5EQC^%$n4LPG(=BqmW,ZNDh0u4nl#wpldh13b3nt%1Rsr6yaxTZLwXUgEP+wN-AhVh!HBtJo2Od;d)k7:XH3T$&noF_&r(zx;6lZ~Yp!d@d/4h&!OF[Os221F)HAP]OnmELg@0E19L@7@6e2pWPvl88[PK,3T%eK7Dq[e2Q/e).JBuc06nSJME&gC^$JX@^KfAZvNt)T;lyOXNUQqz;^?AVAa$c:)P80S2LzNLs-D=PWB2XQ%UQ+#oV@QUp~F0Az[EN1!0oi_Af1,vS1vH@xT)FbFjaeSfii(5i4?GJ21+NdPn-g75M+119;LtRE*_XAU%#t35xPtnO;vhj-Ds(5*?SfvC6C-!uOY@R^&OoZeTDr~tW~Vh-epK=VQR@fQ562_Tr~zM*bh16a)K;GHNwLWJ*tE39t#qhO6dpbO0iz#!BcX]I9dfMLUdbb?zC3$PG1XIz4AG]AwVJWnfEeg+LeubJtd05EC=(;h5VU^Zlqs%NqD9@DWo1jtv.asmxNOMBBsl%RGwb!9A79e@-Wc%O+H2/(?$gHQo7c;KE*KuqJ(9l!*n(iC/vEb3kisASnKuc&_QLqBq4v-G1N2nOxs*03OIMvzmi+#;sTYBk)bZv%iZ-L2aj(3g8#t22T!7s/QI&459uCC,x4BmxaXJIz(i15p6-n_sj^Ks=a3+Ln(vA3/.UzJ*ZYd++CkJn1b(X5$V0&PNk/GxX9CaY5QReLRVq7bKei*D[_*&;cZDr.!;PGL[[b1gSDKC/d[eAbu0wyu=cX+rP-^GDE4(;4v[GwuvdeSjf/IKEzti%@EHWQW_mN*ktBgED:4tNe~4%NG(VJJe,2oL.*wSfk/ku8qQ0CLsdu&oRMTIevz*-yw8fiDWY1USRg/ZMwWf$aRLKT9+=zSOavN&q[^6%Ya$k.[)uw(sAM![X.:kYM:f%M#moc?3Fh:Ws*n(B!q8lX)PaLhPNXNd)Bt3LGwz?(p@/qV32@1ji65CTKtZa3NzJe804@lTyaTR03y;^Ycmx[NZ*UFzmrm=[1ADj1O7w)?7a&~%sR3yKlF&dwfhpztzcwci5Nc@y;aR.$15iOafOous;TSYAXhdKXPyteTu4e#)f&!r-tRxT[WyDWNoFPIKO1o2H5NZG:#_JAT36M+tkO&%prfJ^+06?3+.v0,.0^ua(?g/~20GR_%SKc.*LBN@B)Yzv8pa;Y,$:~(7am:&nYN;;J8ZU4Vd+-![fv6w/e)Mp@Q,Kdzm;EKiKj8*5W*6mRB&W][xiWD?[ySTX2sIMv2+fDsfvBW-CfgRk4M7.D.KD&s&N.6@]p1-@01Y8tLUwA~i(%c,W6v~XR9ycGrE%]002v;wG#fUq/,J~8:3jlmVy6lMbVc9r!29Z!(2xS_H^NNEsl^%Z!wm+@D*&eil4*1[049(CUzD@WAk,0.A~a@JYh-u;FWy0ADQNFDL;.x690CTiU3DhaNufRruVfC^L45#$LlfKNvaALT3Ad/+ZV(V?LK7vnSg=kv8tOsFOX469)KWfYI.7!K!jCI,HbDmoNR8/-0u4wl%e/#202hDnI1n[iPWnug@N-Ix+a*hZ,mk.iMA$c~:2T7RCCM8e;GmA#P@rYkfP+y?*61_H.U?$1:eFBX3#fh49qwOv2BMn/fsYLVy97Zf[^AIRU-?ed*=Vj]09:X*QA#v82BMkk[!](6f/P[hY53)EDo+~k:jZoN/SI4&5BY*:2pak!+kMIOK,924c7/N2*T9~u(C5DT02nnK@(Nii0RgCG._C38Z,-:i2,Xk~wES^MgHTO(xtt*Y8iHDwLNbs9WDy2k0S2G~W-R;k0GVt==gvIc8O0f%?a;G3U.YKY39kOjzW,([GII!!?q;TroW0Th]]aT2%amlWun08,$d.5)0D,8WP)9Yg1[R@cpvIDFRCWpb.5lS!5Dfv[2C9tFNQ5~7H57ke:Fk&Y=FOTF[vyr&1Pw.YWvIlsrS/$KyO3=-,DQr(o)ltJb~z[f070mxX1,s@2~vSJSxl#z()fUbhEb!~VR#4].S$:~6-omfOV32uVt$02dBMM[f5/14:-xK$]lsq.2uqxiP9%JB(-UD8Cis,:5bw~CoO+I*R_F~1NTBNZ$NAx$N4,g[5]edVZ&]a%vWb#QfFqD1nnHAQ%C0nuqKXKf.rQpo4MjF8sJbcyYFH]Hy$BE:ut&NX7kWH.FlsH///LP/X5h;mc0)esd)O_)c[?!JYAu&C1O~2,oR+,gC?a0pX7PH6qHrMz8wYR?2i5O?bg0-ov,?N8gG6^XGK!yb2sHp1^M_@IfvD&2(fjy,4MP_Xuct%-Y8lV6f-~VGkVlaX5E@6CH9aNZfYfnJlGmJoWx$tnY-#AC2CJR~=FvDFnTdyl.-ROBIMkoX-GiIDM-nv%7.7%]8lER=z9VD?)G,ye.tKn(z:PayQlzfK5H*Cm9yq8lfvKY@+SAVf9:E4m*rl;JC1wr-*(QR:t@Po-3WLO,RA+j/=K6vnqn*k6R,bp+4i=ROpKVZ.fI+CGdws.x1[SOOZjW(3Kx#P3XyUNISFlXn6ahQo.;J($]28F~jKKFF0E1FVxw8e&1R91iEuDk@Ak-IZT/pg)7r:8jv,QQLm:4xozl&/rz[:~E-4OA1ydwH.*&jF5!z^#-hE9P@=?AziFnq;2zu+L$h-!6yYXSzKsV(c!g%wT&=+F;Wy(poe+slD7D8fBgkDKatL8xYIR;.uW4MQ$yxz!]B0Q0&Wn1F*(Prm,ToCF%GO%]f^#Nt)u:2B_vz/QS-g1pBrKKHO+AZj@D)cnv8M&m[0J~?nVKsrtG90-BARfdTffP+y;kXU7y[]x3CvnsR:RV?ZHO?1Bg#X.nuKjd8qQAT*8(HQ[P5.-xc5ru~*2W0U~*(+OM8irFdnb7bAcylH1amwqT:^;,-sn7wQN_+Lug*GsUnzCH;5Nf!hq&kZb,QdlAHAH[tP9kq2[SAdAB&$KA1G&J76sP,K])h,Q/8iBRLxBOQ0!LJA!7wJvsJD(b3O9iP!!Y*xb@Cakga%)S*Qa-amMc/bXctvI5Ndd:zr#dOgHgv6+8opXR]^iL3RZpN?UrQEfqA;L*K7zHP~Hv?yar(G9^L+t/rN%@Y=aytr-OdAwQ&Rn99:MIqj(TC&kJjyuv3H.7_(^_R[lT.gHTD^lP?:N8j;hnp3DdccoM~7yqde9dO6IAOpdZ*j46)WwC!;]$u*-,fdK.kPwX.-#1I-qjQ~$+.Q-gjz:SVucb5#i0I3Ae1NkX%DnT-HsSEZ1Os9^/E~&r-i=?X5a]yq_n&dE?0RaZ1PwcW-,:*;OeYuPh@kZ[ZfP+y;)F5V*Z-t]mGc17+z5pQAnRZyRE&&Fi8KH)R01!0]O*SZQP!8~7Pcp~~/P(8h5~Cs6OLL(VXcPIx#GxrBKtZVY=q/VzR%3=gdHMuZmCzt+$D5$geWIh@RUTO][b^k)?dtbgIt4b.mVmqGZ~%Fj5!@:W03JsYt_$4g15;k0(u6L7Q,)f;.WQZ,*Z_EV*$^-k0S2X*nan#g@pTh%W;2Fgz.[0NBUTwKM0W^p7Zzi*X-k&:paEnt%@#u_41-bx0COasA/zeG:PtkCus]JfzcVrO5NaLN;f#:%Vd6p*Y8Q#O?V40D-VzzS,R1AD1R91jJAbI[RCsWGjgDLEiMoSe.SVv00JR@]-6;D7mO[N+Uqv5qjMRXGj$z!t7$?i9a#oR#OxQlS2BwMgeMad5UK9@XPdbFRz[:^v(X%UV2n^Col0CjM?xO$LM;FxYJBEzu8jem#^Jgtks8GM,&Wzh2NA2(zLp1JfOn3qf2)a~pW&Y.JZNA2&G_dIM-%uvpYk2--.~I,!S5KKa9VdZ.k_TW8uCxpq5Z:!q-J@f%jPh9SJOT!#v1~X9ARsjyOGU&V8,yNCs/t*qNTu8v-zb8cMqoSq2pW/V]~^C]Ak.N1Z1=MD2BDfc7xd/:H4F(SNh&ZH*e5wlsyCiH5H$w(APXo!0jT6n5^3X&PQ=N_(b)zSr~s)9X?#LwK@b[/AZh;Ah/9/W2nv(1&5-b%Ybd++s6!6!t^dJP)u]l%M/I[a0+IkK+bZ(lPYP+/KrH:[z#!I.zo3LPBR^2C41_c.qL)mY2BF]Q.~ZE~H55M^!%?56=E^RDeb=u$jQ+.uOwNqm#qa/$CpEXNd-lUtbULsB/:6x$E2j)uY~Uc&nep!r2:/lz:U%f/fqf/)X!rygP+Z.ybD$v9o~Jzl1OW!1t:l,#K[fgrqTMstBh&&06o/=?pg6)#14tt-psJ66YDqAdfVt2RQBO0T9]qrWf;VXC10(/6nUY1ot[y3o++T!,or~FIr-Mseya56R6xTp^ijWrjNO)55nN*W9C-.kc2@o#($N)(MK39M$36)7SzYTPp.Fd)PFBqvuG(KB@EpwGgpXW5/8j5Kp9]BhKs1rSQ(PA,]z(J]3*R?KB0u4tLz!*^-AZiISxK~_Uud&FKG/7ZD8*Iy)Qg7IXlL[U=iVw6-F#re_lMV09]D6Seg0R=rr~(F^y$XkkO@qBMB3(u1cWwX~q_fDn/YR%C0[F,U=E~f5JHyZ:fP+!O(&1e-1R9QFmEAIkVAK#?3ifp1gJPFE!9r:FU&MG=shpa&CpiHIxrL$e*R_ALNi,fv*mwdB2z%VsY5)*wOrI=~QY,1O4NVY98#;L)Y8eh0d/20rP(rZ3@Rs):nr,G+I/BoPFm$G!bmB^w8iRcYJ018CI50&YfV+9@Kmj,GnSg?(F^o,:]#VU]-O^N+9n,(I2pYmP;!7h0DQr?_dsU!d1PmI1,erGnKp=mIa+CfV1O_?ww_w-@aEOVk=wU/@0u4bKJVjz~TXratqe=8AeLBT)4Ravmc*NoaYAL:S9-V.BQbIml;Vy2!hH9)a2jEj@H2@ieLdJuv+.KCFnTNYkkq-%pyCj=goQFn~e3))hjdd$oK:K=n63^ul)dB]yZ?-]I#.8v:?5%oKNZR6+8NY)XXw]ap;J4KB=?Pd46y!PKk8wuxHC$-yVr!5PaVH)n@6MS(yd[p0S!):Jhb7=no/z,Al9U7*Gxn]7QVG-_2CI,sh=Eu-n+)-Eq:ZQgQKk4X3pt0n-0QGkEnm&F070l:XGkSMr9Q(EbWccA73P*(Al4B~k=99:?TUue&-x6ozVL@]8V=AncmfSWw@4rU@~[sNutq:#9!bZ20e)FDxh.l6:99tKDw$s4dIAkq[buxC:4%&cbImthk&OwS=PNzuPnCN5!-k4uQu;9;7&Sb(xt02e!Kow^aMG=T4M8SeG[KhjY6(6j9Qc4h-6Pe7(d(uE1RBmh1zX=i!bs)jrBWrUNc#k8Q~J$RbwD80hCI$XA2O$9)C.CW@z!;U!Jf6MOy^#62sLE7e8&Ai%kgE(,JXOw03d1/@D*sUf&)-,j@Ykd2pW/SSU8:7cjz*2JkhSXXBImy1.0n4M:U4PHH4]Rf=pvcsHAxC*bjg~i$3*/rSymg5Nf$]S?DZQ2n&#%xjxue]G8K5^1$TyUtSO_Rv0bUTX=l/nz0$PDx~eeH7uV[o2=tqsAT&UeF8v1g8.%NIz_oFN!*z_#FsptlBd^@8m2U@#zLqJ;2+e4E(Y;$0R)S98RyKnmBN~@pD,4yPzW?)k29v7z/5b@(gBym1Pwtc#JJ$.AZiI)Do#ES-NU;wXfIWGv.w/qty^Bw?-+mL*w//EJ)F4s0S2O)S1n*Z2sIQd&G%g_fv6%4#eYHoAR.xJ33dt2n[7UgLanD)cw,kD:[^j#RH^Bn!jR+5!cTRL/Z&OI5Nm0lmZH#Lcd*TQ7^c8cz^8)O09p0Z0WN(B;T-7SgHz2.mxvpH8iGN?,VTfe)Dxs:=t[0erk$qejc)/53@.@JT#FF9!R#^cOsUR)3*zAB8iq~8+MZYh0cFpCR+.N5?MYa#r8ea4fI+A;U#UjRhU149(#/P9ax38y3T6c,[z+?wo-Wgai_K*/lergRLv*tO]Q(H*2]-$f$Xp6Y-A2$a8kSC83+jXfxU&pIQ?XXppn]5!b/v^4zZIW=Q!fYtUhrF-2C9UDg:QWXH5_QnH+Lu;s3J+I&8fhFi8oge]Q(H$0e%;J$Ott6oNNo(=4x[c2B3ff1NU+QeiWq^Nh-5:1[R]HMhWPKPy87U$5[bFiUI:ww3Y(+FTe%gP!_Kp1.3)4Qb1x=pd*q22-~4&*#HwHNCe9Q2GT&bw15bhj0^LfAR#P(8BGI-(!jD]kRX%.ulxWc1V8[."⟩

def decoded : Array Int := (payload.decode).getD #[]

def readRat (idx : Nat) : ℚ :=
  let num := decoded.getD (2 * idx) 0
  let den := (decoded.getD (2 * idx + 1) 1).natAbs
  Rat.divInt num den

def sourceEdges (s : Fin 14) : Fin 55 → Fin 46 × Fin 46 :=
  let u := DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus.representatives s
  let faces : Array (Nat × Nat) := Id.run do
    let mut a : Array (Nat × Nat) := #[]
    for j in List.finRange 9 do
      a := a.push (37 + j.val, 14 + (DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph.corner u j 0).val)
      a := a.push (37 + j.val, 14 + (DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph.corner u j 1).val)
      a := a.push (37 + j.val, 14 + (DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph.corner u j 2).val)
    return a
  let anchors : Array (Nat × Nat) := Id.run do
    let mut a : Array (Nat × Nat) := #[]
    for i in List.range 14 do
      a := a.push (i, 14 + i)
      a := a.push (i, 14 + (i + 1) % 14)
    return a
  let all := faces ++ anchors
  fun e =>
    let p := all.getD e.val (0, 0)
    (Fin.ofNat 46 p.1, Fin.ofNat 46 p.2)

def mkNetwork (s : Fin 14) : DiskCovering.N27.Lower.B14.Elimination.Residual.B14Family.Network :=
  if s.val = 0 then DiskCovering.N27.Lower.B14.Elimination.Residual.B14Network.actual
  else
    let es := Array.ofFn (sourceEdges s)
    let ws : Array ℚ := Array.ofFn (fun e : Fin 55 => readRat (s.val * 55 + e.val))
    Energy.Harmonic.Exact.HarmonicReplay.propose (fun e => es.getD e.val (0, 0)) (fun e => ws.getD e.val 0)
      DiskCovering.N27.Lower.B14.Elimination.Residual.B14Network.pairs (Energy.Harmonic.Exact.HarmonicReplay.faceFirstOrder 14 32)

def mkPair (s : Fin 14) (net : DiskCovering.N27.Lower.B14.Elimination.Residual.B14Family.Network) (e : Fin 91) : DiskCovering.N27.Lower.Residual.B14Angle.Pair :=
  let l := (net.pairs e).1
  let r := (net.pairs e).2
  let rf := readRat (14 * 55 + s.val * 91 + e.val)
  let sb := Exact.Interval.GapAngleBox.pairSegmentBounds DiskCovering.N27.Lower.Residual.B14Angle.box (2 * DiskCovering.N27.Lower.Residual.B14Angle.piLo) (2 * DiskCovering.N27.Lower.Residual.B14Angle.piHi) l.val r.val
  let cb := Exact.Interval.RationalTrig.cosRadianBounds rf
  let sb2 := Exact.Interval.RationalTrig.sinRadianBounds rf
  { left := l
    right := r
    weight := net.coefficients e
    reference := rf
    shift := ⟨min 0 (sb.1 - rf), max 0 (sb.2 - rf)⟩
    cosine := ⟨cb.1, cb.2⟩
    sine := ⟨sb2.1, sb2.2⟩ }

def defaultPair : DiskCovering.N27.Lower.Residual.B14Angle.Pair :=
  { left := 0, right := 0, weight := 0, reference := 0, shift := ⟨0, 0⟩, cosine := ⟨0, 0⟩, sine := ⟨0, 0⟩ }

def source (s : Fin 14) : DiskCovering.N27.Lower.B14.Elimination.Residual.B14Family.Certificate :=
  let geom := if s.val = 0 then DiskCovering.N27.Lower.B14.Elimination.Residual.B14Network.geometry else DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph.geometry (DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus.representatives s)
  let net := mkNetwork s
  let ps := Array.ofFn (mkPair s net)
  let pfn : Fin 91 → DiskCovering.N27.Lower.Residual.B14Angle.Pair := fun e => ps.getD e.val defaultPair
  let d0 : DiskCovering.N27.Lower.Residual.B14Angle.Certificate := { pairs := pfn, price := 0 }
  let pr := (List.finRange 14).foldl (fun m i => min m (DiskCovering.N27.Lower.Residual.B14Angle.deficitCoefficientBounds d0 i).lo) 0
  { geometry := geom
    network := net
    angle := { pairs := pfn, price := pr } }

theorem geometry_eq (s : Fin 14) :
    (source s).geometry = DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportGraph.geometry (DiskCovering.N27.Lower.B14.Elimination.Residual.B14SupportCensus.representatives s) := by
  fin_cases s <;> decide +kernel

end DiskCovering.N27.Lower.B14.Elimination.Residual.B14SourcesData
end
