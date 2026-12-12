module

public import DiskCovering.N17.Lower.Classification.ActualCollarGeometry
public import DiskCovering.N17.Lower.Classification.WeakBareCertificate

@[expose] public section

/-! A uniform rational scalar language for all weak bare collars.

The ten residual word orbits use only the original 56 F/G prices, genuine
collar routes, and the common-neighbour footprint budget. Zero fans are
retained: `same` prices the net angle of a whole same-owner chain.
-/

namespace DiskCovering.N17.Lower.Classification.WeakScalar

open DiskCovering.N17.Lower.Classification.DirectCertificate DiskCovering.N17.Lower.Classification.ActualScalar DiskCovering.N17.Lower.Classification.CollarChains

inductive Primitive where
  | f (i : ℕ) (p : ℚ)
  | g (i : ℕ) (q : ℚ)
  | same (i len : ℕ) (q : ℚ)
  | route (i len : ℕ)
  | fan (i : ℕ) (neighbors : List ℕ)
  | earArc (middle : ℕ)
  deriving DecidableEq, Repr

def neighbors (w : Word) (i : ℕ) : List ℕ :=
  (w.mixedFaces.filter (fun f => (faceVertices f).contains (w.outer + i))).flatMap
    (fun f => (faceVertices f).filter (fun j => decide (j < w.outer)))

def earOwners (w : Word) (m : ℕ) : List ℕ :=
  [(m + w.outer - 1) % w.outer, m, (m + 1) % w.outer]

def earFace (w : Word) (m : ℕ) : Face :=
  sortedFace ((m + w.outer - 1) % w.outer) m ((m + 1) % w.outer)

def Primitive.check (w : Word) : Primitive → Bool
  | .f i p => decide (i < w.inner ∧ 0 ≤ p)
  | .g i q => decide (i < w.inner ∧ 1 ≤ q)
  | .same i len q => decide (i < w.inner ∧ 2 ≤ len ∧ len ≤ w.inner ∧
      0 ≤ q ∧ w.routeLength i len = 0 ∧ w.guard ((i + len - 1) % w.inner) = w.guard i) &&
      w.routeCheck i len
  | .route i len => decide (i < w.inner ∧ 2 ≤ len ∧ len ≤ w.inner ∧
      0 < w.routeLength i len ∧ w.routeLength i len < w.outer) && w.routeCheck i len
  | .fan i ns => decide (i < w.inner ∧ ns ≠ [] ∧ ns.Nodup) &&
      ns.all (fun j => (neighbors w i).contains j)
  | .earArc m => decide (m < w.outer ∧ earFace w m ∈ w.mixedFaces ∧
      ∀ j ∈ earOwners w m, j ∈ faceVertices (earFace w m))

def Primitive.terms (w : Word) : Primitive → List (ℕ × ℚ)
  | .f i p => [(w.guard i, p), (w.outer + i, 1)]
  | .g i q => [(w.guard i, q - 1), (w.outer + w.inner + i, 1)]
  | .same i len q => [(w.guard i, q)] ++
      (List.range len).map (fun h => (w.outer + (i + h) % w.inner, 1))
  | .route i len =>
      (List.range len).map (fun h => (w.outer + (i + h) % w.inner, 1)) ++
      [(w.outer + w.inner + i, -1 / 2),
        (w.outer + w.inner + (i + len - 1) % w.inner, -1 / 2)] ++
      (List.range (w.routeLength i len - 1)).map (fun h => ((w.guard i + h + 1) % w.outer, -1))
  | .fan _ ns => ns.map (fun j => (j, 1))
  | .earArc m => (earOwners w m).map (fun j => (j, 1))

def Primitive.rhs : Primitive → Option ℚ
  | .f _ p => priceLookup actualPrices .f p
  | .g _ q | .same _ _ q => priceLookup actualPrices .g q
  | .route _ _ => some 0
  | .fan _ _ => some (3533 / 10000)
  | .earArc _ => some (2037 / 10000)

structure Term where
  row : Primitive
  weight : ℚ
  deriving DecidableEq, Repr

structure Certificate where
  terms : List Term
  q : ℚ
  capacity : ℚ
  deriving DecidableEq, Repr

def coefficient (w : Word) (ts : List Term) (j : ℕ) : ℚ :=
  (ts.map (fun t => t.weight *
    (((t.row.terms w).map (fun iv => if iv.1 = j then iv.2 else 0)).sum))).sum

def rightHandSide (ts : List Term) : ℚ := (ts.map (fun t => t.weight * t.row.rhs.getD 0)).sum

def capacity (w : Word) (c : Certificate) : ℚ := rightHandSide c.terms - c.q +
  (193 / 2000) * ((List.range w.outer).map (fun j => max 0 (c.q - coefficient w c.terms j))).sum

def Certificate.check (w : Word) (c : Certificate) : Bool :=
  w.windingCheck &&
  c.terms.all (fun t => decide (0 ≤ t.weight) && t.row.check w && t.row.rhs.isSome) &&
  (List.range w.inner).all (fun j => decide
    (coefficient w c.terms (w.outer + j) = 1 ∧
      coefficient w c.terms (w.outer + w.inner + j) = 0)) &&
  decide (WeakScalar.capacity w c = c.capacity ∧ c.capacity < 1)

def cyclic (n shift : ℕ) (reflected : Bool) (j : ℕ) : ℕ :=
  (if reflected then shift + n - j else shift + j) % n

def Primitive.map (b k edgeShift ownerShift : ℕ) (reflected : Bool) : Primitive → Primitive
  | .f i p => .f (cyclic k edgeShift reflected i) p
  | .g i q => .g (cyclic k edgeShift reflected i) q
  | .same i len q => .same
      (cyclic k edgeShift reflected (if reflected then (i + len - 1) % k else i)) len q
  | .route i len => .route
      (cyclic k edgeShift reflected (if reflected then (i + len - 1) % k else i)) len
  | .fan i ns => .fan
      (if reflected then (edgeShift + 1 + k - i) % k else (edgeShift + i) % k)
      (ns.map (cyclic b ownerShift reflected))
  | .earArc m => .earArc (cyclic b ownerShift reflected m)

def Certificate.map (b k edgeShift ownerShift : ℕ) (reflected : Bool)
    (c : Certificate) : Certificate :=
  ⟨c.terms.map (fun t => ⟨t.row.map b k edgeShift ownerShift reflected, t.weight⟩), c.q, c.capacity⟩

noncomputable section

def value (w : Word) (ts : List Term) (v : ℕ → ℝ) : ℝ :=
  sumOn ts (fun t => (t.weight : ℝ) * sparseValue (t.row.terms w) v)

theorem range_split (b k : ℕ) :
    List.range (b + k) = List.range b ++ (List.range k).map (fun j => b + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append]
      simp only [List.map_singleton, List.append_assoc]

theorem value_projection (w : Word) (ts : List Term) (v : ℕ → ℝ)
    (hz : ∀ j, w.outer + w.inner + w.inner ≤ j → v j = 0) :
    value w ts v = sumOn (List.range (w.outer + w.inner + w.inner))
      (fun j => (coefficient w ts j : ℝ) * v j) := by
  induction ts with
  | nil => simp [value, coefficient, sumOn]
  | cons t ts ih =>
      simp only [value, sumOn_cons] at ih ⊢
      rw [sparseValue_projection _ _ _ hz, ih, ← sumOn_mul, ← sumOn_add]
      apply sumOn_congr
      intro j _
      simp only [coefficient, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul]
      simp only [sparseCoefficient, sumOn]
      ring

theorem value_bound (w : Word) (ts : List Term) (v : ℕ → ℝ)
    (hw : ∀ t ∈ ts, 0 ≤ t.weight)
    (hr : ∀ t ∈ ts, sparseValue (t.row.terms w) v ≤ (t.row.rhs.getD 0 : ℝ)) :
    value w ts v ≤ (rightHandSide ts : ℝ) := by
  have h := sumOn_le ts (fun t ht => mul_le_mul_of_nonneg_left (hr t ht)
    (show (0 : ℝ) ≤ (t.weight : ℝ) by exact_mod_cast hw t ht))
  change value w ts v ≤ ((sumOn ts (fun t => t.weight * t.row.rhs.getD 0) : ℚ) : ℝ)
  rw [sumOn_cast]
  simpa only [value, Rat.cast_mul] using h

theorem eliminate (w : Word) (ts : List Term) (v : ℕ → ℝ)
    (hz : ∀ j, w.outer + w.inner + w.inner ≤ j → v j = 0)
    (hc : ∀ j < w.inner, coefficient w ts (w.outer + j) = 1 ∧
      coefficient w ts (w.outer + w.inner + j) = 0) :
    value w ts v = sumOn (List.range w.outer) (fun j => (coefficient w ts j : ℝ) * v j) +
      sumOn (List.range w.inner) (fun j => v (w.outer + j)) := by
  rw [value_projection _ _ _ hz, range_split (w.outer + w.inner) w.inner,
    range_split w.outer w.inner, sumOn_append, sumOn_append, sumOn_map, sumOn_map]
  have hj : sumOn (List.range w.inner)
      (fun j => (coefficient w ts (w.outer + w.inner + j) : ℝ) * v (w.outer + w.inner + j)) = 0 := by
    calc
      _ = sumOn (List.range w.inner) (fun _ => (0 : ℝ)) := by
        apply sumOn_congr
        intro j hj
        rw [(hc j (List.mem_range.mp hj)).2]
        simp
      _ = 0 := by simp [sumOn]
  rw [hj, add_zero]
  congr 1
  apply sumOn_congr
  intro j hj
  rw [(hc j (List.mem_range.mp hj)).1]
  simp

theorem deficit (b : ℕ) (c : ℕ → ℚ) (q : ℚ) (v : ℕ → ℝ)
    (hb : ∀ j < b, 0 ≤ v j ∧ v j ≤ (193 / 2000 : ℝ))
    (hs : sumOn (List.range b) v = 1) :
    (q : ℝ) - (193 / 2000 : ℝ) *
      ((sumOn (List.range b) (fun j => max 0 (q - c j)) : ℚ) : ℝ) ≤
      sumOn (List.range b) (fun j => (c j : ℝ) * v j) := by
  have hp (j : ℕ) (hj : j ∈ List.range b) :
      (q : ℝ) * v j - (193 / 2000 : ℝ) * ((max 0 (q - c j) : ℚ) : ℝ) ≤
        (c j : ℝ) * v j := by
    have h := hb j (List.mem_range.mp hj)
    have h0 : (0 : ℝ) ≤ ((max 0 (q - c j) : ℚ) : ℝ) := by exact_mod_cast le_max_left 0 (q - c j)
    have h1 : (q : ℝ) - (c j : ℝ) ≤ ((max 0 (q - c j) : ℚ) : ℝ) := by
      exact_mod_cast le_max_right 0 (q - c j)
    have h2 := mul_le_mul_of_nonneg_right h1 h.1
    have h3 := mul_le_mul_of_nonneg_left h.2 h0
    nlinarith
  have h := sumOn_le (List.range b) hp
  rw [sumOn_sub, sumOn_mul, sumOn_mul, hs, mul_one, ← sumOn_cast] at h
  exact h

theorem Certificate.excludes_algebra (w : Word) (c : Certificate) (hc : c.check w = true)
    (v : ℕ → ℝ) (hz : ∀ j, w.outer + w.inner + w.inner ≤ j → v j = 0)
    (hb : ∀ j < w.outer, 0 ≤ v j ∧ v j ≤ (193 / 2000 : ℝ))
    (hs : sumOn (List.range w.outer) v = 1)
    (hd : 1 ≤ sumOn (List.range w.inner) (fun j => v (w.outer + j)))
    (hr : ∀ t ∈ c.terms, sparseValue (t.row.terms w) v ≤ (t.row.rhs.getD 0 : ℝ)) : False := by
  have hh := hc
  simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq] at hh
  have ht : c.terms.all (fun t => decide (0 ≤ t.weight) && t.row.check w && t.row.rhs.isSome) = true := by tauto
  have he : (List.range w.inner).all (fun j => decide
      (coefficient w c.terms (w.outer + j) = 1 ∧
        coefficient w c.terms (w.outer + w.inner + j) = 0)) = true := by tauto
  have hcap : WeakScalar.capacity w c = c.capacity ∧ c.capacity < 1 := by tauto
  have hw : ∀ t ∈ c.terms, 0 ≤ t.weight := by
    intro t hmem
    have h := List.all_eq_true.mp ht t hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    tauto
  have hcoef : ∀ j < w.inner, coefficient w c.terms (w.outer + j) = 1 ∧
      coefficient w c.terms (w.outer + w.inner + j) = 0 := by
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp he j (List.mem_range.mpr hj))
  have hrow := value_bound w c.terms v hw hr
  rw [eliminate _ _ _ hz hcoef] at hrow
  have hdef := deficit w.outer (coefficient w c.terms) c.q v hb hs
  have hlt : (WeakScalar.capacity w c : ℝ) < 1 := by exact_mod_cast hcap.1.trans_lt hcap.2
  have hformula : (WeakScalar.capacity w c : ℝ) = (rightHandSide c.terms : ℝ) - (c.q : ℝ) +
      (193 / 2000 : ℝ) * ((sumOn (List.range w.outer)
        (fun j => max 0 (c.q - coefficient w c.terms j)) : ℚ) : ℝ) := by
    simp only [WeakScalar.capacity, sumOn, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_ofNat]
  rw [hformula] at hlt
  linarith

end
end DiskCovering.N17.Lower.Classification.WeakScalar
