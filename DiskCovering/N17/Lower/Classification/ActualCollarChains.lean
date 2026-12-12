module

public import DiskCovering.N17.Lower.Classification.ActualScalarAlgebra
meta import DiskCovering.N17.Lower.Classification.ActualScalarAlgebra

@[expose] public section

/-! Pure directed chains for a collar with arbitrary weak fan lengths.

Each selected core path is filled by its BII triangles, the intermediate
BBI fans, the ears on those outer edges, and the original anchor/owner
triangles. Cancellation is checked as a permutation of positive and
negative canonical edges. The logical checker is valid for every real
edge function; its geometric specialization is in ActualCollarLifted.
-/

namespace DiskCovering.N17.Lower.Classification.CollarChains
open Geometry.Basic (length)

open DiskCovering.N17.Lower.Classification.DirectCertificate DiskCovering.N17.Lower.Classification.ActualScalar

abbrev Edge := ℕ × ℕ

def positive (es : List Edge) : List Edge :=
  es.flatMap (fun e => if e.1 < e.2 then [e] else [])

def negative (es : List Edge) : List Edge :=
  es.flatMap (fun e => if e.2 < e.1 then [(e.2, e.1)] else [])

def zeroCheck (es : List Edge) : Bool := decide ((positive es).Perm (negative es))

def reverseEdges (es : List Edge) : List Edge := es.map (fun e => (e.2, e.1))

noncomputable def orientedValue (f : Edge → ℝ) (e : Edge) : ℝ :=
  if e.1 < e.2 then f e else if e.2 < e.1 then -f (e.2, e.1) else 0

noncomputable def value (f : Edge → ℝ) (es : List Edge) : ℝ :=
  sumOn es (orientedValue f)

theorem value_append (f : Edge → ℝ) (xs ys : List Edge) :
    value f (xs ++ ys) = value f xs + value f ys := sumOn_append xs ys _

theorem orientedValue_reverse (f : Edge → ℝ) (e : Edge) :
    orientedValue f (e.2, e.1) = -orientedValue f e := by
  by_cases hab : e.1 < e.2
  · simp [orientedValue, hab, show ¬e.2 < e.1 by omega]
  · by_cases hba : e.2 < e.1 <;> simp [orientedValue, hab, hba]

theorem value_reverse (f : Edge → ℝ) (es : List Edge) :
    value f (reverseEdges es) = -value f es := by
  induction es with
  | nil => simp [value, reverseEdges, sumOn]
  | cons e es ih =>
      change orientedValue f (e.2, e.1) + value f (reverseEdges es) =
        -(orientedValue f e + value f es)
      rw [orientedValue_reverse, ih]
      ring

theorem value_split (f : Edge → ℝ) (es : List Edge) :
    value f es = sumOn (positive es) f - sumOn (negative es) f := by
  induction es with
  | nil => simp [value, positive, negative, sumOn]
  | cons e es ih =>
      change orientedValue f e + value f es = _
      rw [ih]
      by_cases hab : e.1 < e.2
      · simp [positive, negative, List.flatMap_cons, hab,
          show ¬e.2 < e.1 by omega, orientedValue, sumOn]
        ring
      · by_cases hba : e.2 < e.1
        · simp [positive, negative, List.flatMap_cons, hab, hba,
            orientedValue, sumOn]
          ring
        · simp [positive, negative, List.flatMap_cons, hab, hba, orientedValue]

theorem zeroCheck_sound {es : List Edge} (h : zeroCheck es = true) (f : Edge → ℝ) :
    value f es = 0 := by
  have hp : (positive es).Perm (negative es) := of_decide_eq_true h
  have hs : sumOn (positive es) f = sumOn (negative es) f := (hp.map f).sum_eq
  rw [value_split, hs, sub_self]

structure Word where
  outer : ℕ
  inner : ℕ
  fan : List ℕ
  ears : List ℕ := []
  deriving BEq, DecidableEq, Repr

def Word.activeCount (w : Word) : ℕ := w.fan.sum
def Word.prefix (w : Word) (j : ℕ) : ℕ := (w.fan.take j).sum
def Word.active (w : Word) (j : ℕ) : ℕ :=
  j + (w.ears.filter (fun e => decide (e < j))).length
def Word.guard (w : Word) (j : ℕ) : ℕ :=
  w.active (w.prefix ((j % w.inner) + 1) % w.activeCount)
def Word.coreNode (w : Word) (j : ℕ) : ℕ := 2 * w.outer + j
def Word.ownerNode (w : Word) (j : ℕ) : ℕ := w.outer + j

inductive Triangle where
  | face (a b c : ℕ)
  | anchor (j : ℕ)
  | owner (j : ℕ)
  deriving BEq, DecidableEq, Repr

def Triangle.vertices (w : Word) : Triangle → ℕ × ℕ × ℕ
  | .face a b c => (w.outer + a, w.outer + b, w.outer + c)
  | .anchor j => (w.ownerNode j, w.ownerNode ((j + 1) % w.outer), j)
  | .owner j => ((j + w.outer - 1) % w.outer, w.ownerNode j, j)

def Triangle.edges (w : Word) (t : Triangle) : List Edge :=
  let v := t.vertices w
  [(v.1, v.2.1), (v.2.1, v.2.2), (v.2.2, v.1)]

def Word.bii (w : Word) (j : ℕ) : Triangle :=
  .face (w.outer + j) (w.outer + (j + 1) % w.inner) (w.guard j)

def Word.fanTriangles (w : Word) (j : ℕ) : List Triangle :=
  (List.range (w.fan[j]?.getD 0)).map (fun h =>
    .face (w.outer + j)
      (w.active ((w.prefix j + h + 1) % w.activeCount))
      (w.active ((w.prefix j + h) % w.activeCount)))

def Word.ear (w : Word) (e : ℕ) : Triangle :=
  .face (w.active e) (w.active ((e + 1) % w.activeCount)) (w.active e + 1)

def Word.mixedTriangles (w : Word) : List Triangle :=
  (List.range w.inner).map w.bii ++
    (List.range w.inner).flatMap w.fanTriangles ++ w.ears.map w.ear

def Word.mixedFaces (w : Word) : List Face :=
  w.mixedTriangles.filterMap (fun t => match t with
    | .face a b c => some (sortedFace a b c)
    | _ => none)

def Triangle.check (w : Word) : Triangle → Bool
  | .face a b c => decide (a < 17 ∧ b < 17 ∧ c < 17 ∧
      (a < w.outer ∨ b < w.outer ∨ c < w.outer) ∧
      sortedFace a b c ∈ w.mixedFaces ∧
      ∀ v ∈ [a, b, c], v ∈ faceVertices (sortedFace a b c))
  | .anchor j | .owner j => decide (j < w.outer)

def Word.corePath (w : Word) (i len : ℕ) : List Edge :=
  (List.range len).map (fun h =>
    (w.coreNode ((i + h) % w.inner), w.coreNode ((i + h + 1) % w.inner)))

def Word.anchorCycle (w : Word) : List Edge :=
  (List.range w.outer).map (fun j => (j, (j + 1) % w.outer))

def Word.windingTriangles (w : Word) : List Triangle :=
  w.mixedTriangles ++ (List.range w.outer).map Triangle.anchor ++
    (List.range w.outer).map Triangle.owner

def Word.middleFans (w : Word) (i len : ℕ) : List ℕ :=
  (List.range (len - 1)).map (fun h => (i + h + 1) % w.inner)

def Word.middleActiveEdges (w : Word) (i len : ℕ) : List ℕ :=
  (w.middleFans i len).flatMap (fun j =>
    (List.range (w.fan[j]?.getD 0)).map (fun h => (w.prefix j + h) % w.activeCount))

def Word.middleEars (w : Word) (i len : ℕ) : List ℕ :=
  w.ears.filter (fun e => (w.middleActiveEdges i len).contains e)

def Word.routeLength (w : Word) (i len : ℕ) : ℕ :=
  (w.middleActiveEdges i len).length + (w.middleEars i len).length

def Word.routeTriangles (w : Word) (i len : ℕ) : List Triangle :=
  let g := w.guard i
  let d := w.routeLength i len
  (List.range len).map (fun h => w.bii ((i + h) % w.inner)) ++
    (w.middleFans i len).flatMap w.fanTriangles ++
    (w.middleEars i len).map w.ear ++
    (List.range d).map (fun h => Triangle.anchor ((g + h) % w.outer)) ++
    (List.range (d - 1)).map (fun h => Triangle.owner ((g + h + 1) % w.outer))

def Word.routeTarget (w : Word) (i len : ℕ) : List Edge :=
  let g₀ := w.guard i
  let g₁ := w.guard ((i + len - 1) % w.inner)
  let d := w.routeLength i len
  if d = 0 then
    [(w.coreNode i, w.ownerNode g₀),
      (w.ownerNode g₁, w.coreNode ((i + len) % w.inner))]
  else
    [(w.coreNode i, w.ownerNode g₀), (w.ownerNode g₀, g₀)] ++
    (List.range (d - 1)).map (fun h => ((g₀ + h) % w.outer, (g₀ + h + 1) % w.outer)) ++
    [((g₁ + w.outer - 1) % w.outer, w.ownerNode g₁),
      (w.ownerNode g₁, w.coreNode ((i + len) % w.inner))]

def identityCheck (w : Word) (ts : List Triangle) (source target : List Edge) : Bool :=
  ts.all (Triangle.check w) &&
    zeroCheck (ts.flatMap (Triangle.edges w) ++ reverseEdges source ++ target)

def Word.windingCheck (w : Word) : Bool :=
  identityCheck w w.windingTriangles (w.corePath 0 w.inner) w.anchorCycle

def Word.routeCheck (w : Word) (i len : ℕ) : Bool :=
  identityCheck w (w.routeTriangles i len) (w.corePath i len) (w.routeTarget i len)

theorem value_flatMap_zero (w : Word) (ts : List Triangle) (f : Edge → ℝ)
    (h : ∀ t ∈ ts, value f (t.edges w) = 0) :
    value f (ts.flatMap (Triangle.edges w)) = 0 := by
  induction ts with
  | nil => simp [value, sumOn]
  | cons t ts ih =>
      rw [List.flatMap_cons, value_append, h t (by simp),
        ih (fun t ht => h t (List.mem_cons_of_mem _ ht)), add_zero]

theorem identityCheck_sound {w : Word} {ts : List Triangle} {source target : List Edge}
    (h : identityCheck w ts source target = true) (f : Edge → ℝ)
    (hgeometry : ∀ t : Triangle, t.check w = true → value f (t.edges w) = 0) :
    value f source = value f target := by
  rcases Bool.and_eq_true_iff.mp h with ⟨ht, he⟩
  have hz := zeroCheck_sound he f
  rw [value_append, value_append, value_reverse,
    value_flatMap_zero w ts f (fun t hmem => hgeometry t (List.all_eq_true.mp ht t hmem))] at hz
  linarith

def ofParameter (p : Parameter) : Word := ⟨12, 5, p.fan, p.ears⟩

def b12Checks : Bool := domain.all (fun p =>
  (ofParameter p).windingCheck && (List.range 5).all (fun i =>
    (List.range 4).all (fun h =>
      let len := h + 2
      let w := ofParameter p
      w.routeCheck i len && decide
        (w.guard i = guard p i ∧
          w.guard ((i + len - 1) % 5) = guard p ((i + len - 1) % 5) ∧
          w.coreNode i = 24 + i ∧
          w.routeLength i len =
            (guard p ((i + len - 1) % 5) + 12 - guard p i) % 12 ∧
          0 < w.routeLength i len ∧ w.routeLength i len < 12))))

set_option maxHeartbeats 0 in
theorem b12Checks_true : b12Checks = true := by native_decide

theorem b12_winding_checked {p : Parameter} (hp : p ∈ domain) :
    (ofParameter p).windingCheck = true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp b12Checks_true p hp)).1

theorem b12_route_checked {p : Parameter} (hp : p ∈ domain) {i len : ℕ}
    (hi : i < 5) (hlen : 2 ≤ len ∧ len ≤ 5) :
    (ofParameter p).routeCheck i len = true ∧
      (ofParameter p).routeLength i len =
        (guard p ((i + len - 1) % 5) + 12 - guard p i) % 12 ∧
      0 < (ofParameter p).routeLength i len ∧ (ofParameter p).routeLength i len < 12 := by
  have hall := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp b12Checks_true p hp)).2
  have hi' := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  have hlen' := List.all_eq_true.mp hi' (len - 2) (List.mem_range.mpr (by omega))
  have he : len - 2 + 2 = len := by omega
  simp only [he, Bool.and_eq_true, decide_eq_true_eq] at hlen'
  exact ⟨hlen'.1, hlen'.2.2.2.2.1, hlen'.2.2.2.2.2⟩

end DiskCovering.N17.Lower.Classification.CollarChains
