module

public import DiskCovering.N6.Lower.Classification.Path.PathAnglePolar
public import DiskCovering.Energy.Simplex.QuarticSimplexSubdivision

@[expose] public section

/-! Midpoint subdivision of the full deficit simplex. Integer coefficient
transport rounds down. A leaf passes only when every polarized coefficient
is at least the prescribed integer threshold. -/

set_option maxRecDepth 8192

namespace DiskCovering.N6.Lower.Classification.Path.PathAngle

open scoped BigOperators Matrix
open DiskCovering.N6.Lower.Energy.QuarticSimplex DiskCovering.Energy.Simplex.QuarticSimplex
open Fan.FiniteCertificate (Tuple sortTuple sortTuple_idempotent checkRepresentatives checkRepresentatives_sound)

inductive SplitTree where
  | leaf
  | split (a b : Fin 6) (left right : SplitTree)

private def lexEdges : Array (Fin 6 × Fin 6) := #[
  (0,1), (0,2), (0,3), (0,4), (0,5),
  (1,2), (1,3), (1,4), (1,5),
  (2,3), (2,4), (2,5),
  (3,4), (3,5), (4,5)]

private def decodeStep (stack : List SplitTree) (c : Char) : Option (List SplitTree) :=
  if c = '0' then some (.leaf :: stack)
  else if 'a' ≤ c then do
    let (a, b) ← lexEdges[c.toNat - 'a'.toNat]?
    match stack with
    | right :: left :: rest => some (.split a b left right :: rest)
    | _ => none
  else none

@[no_expose] def decode (source : String) : Option SplitTree :=
  match source.toList.foldlM decodeStep [] with
  | some [tree] => some tree
  | _ => none

/-- A dense direct lookup with evaluations only at nondecreasing tuples. -/
abbrev CoefficientTable := Vector (Vector (Vector (Vector ℤ 6) 6) 6) 6

private def makeTuple (a b c d : Fin 6) : Tuple := ![a,b,c,d]

private theorem makeTuple_eq (t : Tuple) : makeTuple (t 0) (t 1) (t 2) (t 3) = t := by
  funext k
  fin_cases k <;> rfl

private def CoefficientTable.ofFn (f : Tuple → ℤ) : CoefficientTable :=
  Vector.ofFn fun a : Fin 6 => Vector.ofFn fun b : Fin 6 =>
    Vector.ofFn fun c : Fin 6 => Vector.ofFn fun d : Fin 6 =>
      if a ≤ b ∧ b ≤ c ∧ c ≤ d then f (makeTuple a b c d) else 0

private def CoefficientTable.get (table : CoefficientTable) (t : Tuple) : ℤ :=
  let s := sortTuple t
  table[(s 0).val][(s 1).val][(s 2).val][(s 3).val]

private theorem CoefficientTable.get_ofFn (f : Tuple → ℤ) (t : Tuple) :
    (CoefficientTable.ofFn f).get t = f (sortTuple t) := by
  simp only [CoefficientTable.ofFn, CoefficientTable.get, Vector.getElem_ofFn]
  have h : Monotone (sortTuple t) := _root_.Tuple.monotone_sort t
  have hsorted : sortTuple t 0 ≤ sortTuple t 1 ∧ sortTuple t 1 ≤ sortTuple t 2 ∧
      sortTuple t 2 ≤ sortTuple t 3 :=
    ⟨h (by decide : (0 : Fin 4) ≤ 1), h (by decide : (1 : Fin 4) ≤ 2),
      h (by decide : (2 : Fin 4) ≤ 3)⟩
  rw [ite_eq_left hsorted]
  exact congrArg f (makeTuple_eq (sortTuple t))

private theorem CoefficientTable.get_perm (table : CoefficientTable) (t : Tuple)
    (σ : Equiv.Perm (Fin 4)) : table.get (t ∘ σ) = table.get t := by
  have h : sortTuple (t ∘ σ) = sortTuple t := _root_.Tuple.comp_perm_comp_sort_eq_comp_sort
  simp only [CoefficientTable.get, h]

private def CoefficientTable.midpointSum (table : CoefficientTable) (a b : Fin 6) (t : Tuple) : ℤ :=
  ∑ bits : Fin 4 → Bool, table.get (midpointTuple a b t bits)

private def CoefficientTable.restrict (table : CoefficientTable) (a b : Fin 6) : CoefficientTable :=
  CoefficientTable.ofFn fun t => table.midpointSum a b t / 16

private theorem CoefficientTable.midpointSum_perm (table : CoefficientTable) (a b : Fin 6)
    (t : Tuple) (σ : Equiv.Perm (Fin 4)) :
    table.midpointSum a b (t ∘ σ) = table.midpointSum a b t := by
  let e := Equiv.arrowCongr σ (Equiv.refl Bool)
  unfold CoefficientTable.midpointSum
  refine Fintype.sum_equiv e _ _ fun bits => ?_
  have h : midpointTuple a b (t ∘ σ) bits = midpointTuple a b t (e bits) ∘ σ := by
    funext k
    simp [e, Equiv.arrowCongr, midpointTuple]
  rw [h, CoefficientTable.get_perm]

private theorem CoefficientTable.restrict_le (table : CoefficientTable) (a b : Fin 6) (t : Tuple) :
    ((table.restrict a b).get t : ℝ) ≤
      (∑ bits : Fin 4 → Bool, (table.get (midpointTuple a b t bits) : ℝ))/16 := by
  rw [CoefficientTable.restrict, CoefficientTable.get_ofFn]
  have hs : table.midpointSum a b (sortTuple t) = table.midpointSum a b t :=
    table.midpointSum_perm a b t (_root_.Tuple.sort t)
  rw [hs]
  have hi := Int.ediv_mul_le (table.midpointSum a b t) (by decide : (16 : ℤ) ≠ 0)
  have hr : ((table.midpointSum a b t / 16 : ℤ) : ℝ)*16 ≤
      (table.midpointSum a b t : ℝ) := by exact_mod_cast hi
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
  simpa only [CoefficientTable.midpointSum, Int.cast_sum] using hr

private def SplitTree.check (bound : ℤ) (table : CoefficientTable) : SplitTree → Bool
  | .leaf => checkRepresentatives fun t => decide (bound ≤ table.get t)
  | .split a b left right =>
    decide (a ≠ b) && left.check bound (table.restrict a b) && right.check bound (table.restrict b a)

private theorem SplitTree.sound (tree : SplitTree) (bound : ℤ)
    (table : CoefficientTable) (h : tree.check bound table = true)
    (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    (bound : ℝ) ≤ average x (fun t => (table.get t : ℝ)) := by
  induction tree generalizing table x with
  | leaf =>
    have hc (t : Tuple) : bound ≤ table.get t := by
      apply of_decide_eq_true
      refine checkRepresentatives_sound (fun q => decide (bound ≤ table.get q)) h ?_ t
      intro q
      have hs : table.get (sortTuple q) = table.get q := by
        simp only [CoefficientTable.get, sortTuple_idempotent]
      exact congrArg (fun value : ℤ => decide (bound ≤ value)) hs
    have ha := average_mono x hx (fun _ : Tuple => (bound : ℝ))
      (fun t => (table.get t : ℝ)) (fun t => by exact_mod_cast hc t)
    rwa [average_const x hs] at ha
  | split a b left right ihl ihr =>
    simp only [SplitTree.check, Bool.and_eq_true, decide_eq_true_eq] at h
    have step (i j : Fin 6) (hne : i ≠ j) (hle : x j ≤ x i)
        (hc : ∀ y : Fin 6 → ℝ, (∀ k, 0 ≤ y k) → (∑ k, y k) = 1 →
            (bound : ℝ) ≤ average y (fun t => ((table.restrict i j).get t : ℝ))) :
        (bound : ℝ) ≤ average x (fun t => (table.get t : ℝ)) := by
      obtain ⟨y, hy, hys, hmap⟩ := midpointMap_cover i j hne x hx hs hle
      have hm := average_mono y hy _ _ (table.restrict_le i j)
      rw [average_midpoint i j y (fun t => (table.get t : ℝ)), hmap] at hm
      exact (hc y hy hys).trans hm
    rcases le_total (x b) (x a) with hl | hr
    · exact step a b h.1.1 hl (ihl (table.restrict a b) h.1.2)
    · exact step b a h.1.1.symm hr (ihr (table.restrict b a) h.2)

private def bound : ℤ := ⌊target * coefficientScale⌋ + 1

@[no_expose] def check (source : String) : Bool :=
  match decode source with
  | some tree => tree.check bound (CoefficientTable.ofFn rootCoefficient)
  | none => false

theorem sound (source : String) (h : check source = true) (x : Fin 5 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ (4/5 : ℝ)) :
    (target : ℝ) < DiskCovering.Energy.Analytic.Exact.CosineBoxCertificate.energy terms x := by
  cases hdecode : decode source with
  | none => simp [check, hdecode] at h
  | some tree =>
    simp only [check, hdecode] at h
    have ht := tree.sound bound _ h (coordinates x)
      (coordinates_nonneg x hx hs) (coordinates_sum x)
    simp only [CoefficientTable.get_ofFn] at ht
    have hscale : 0 < (coefficientScale : ℝ) := by norm_num [coefficientScale]
    have hbound : (target : ℝ) < (bound : ℝ) / (coefficientScale : ℝ) := by
      apply (lt_div_iff₀ hscale).mpr
      have hb : target * coefficientScale < (bound : ℚ) := by
        simpa only [bound, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (target * coefficientScale)
      exact_mod_cast hb
    have hm := div_le_div_of_nonneg_right ht hscale.le
    have heq :
        average (coordinates x)
          (fun t => (rootCoefficient (sortTuple t) : ℝ) / (coefficientScale : ℝ)) =
        average (coordinates x) (fun t => (rootCoefficient (sortTuple t) : ℝ)) /
          (coefficientScale : ℝ) := by
      unfold average
      simp_rw [← mul_div_assoc, Finset.sum_div]
    rw [← heq] at hm
    exact hbound.trans_le (hm.trans (average_root_lower x hx hs))

end DiskCovering.N6.Lower.Classification.Path.PathAngle
