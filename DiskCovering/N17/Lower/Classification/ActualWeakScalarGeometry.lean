module

public import DiskCovering.N17.Lower.Classification.ActualWeakScalar
public import DiskCovering.N17.Lower.Classification.ActualScalarGeometry

@[expose] public section

/-! Every scalar primitive is derived from the same actual collar rods.
This is the continuous soundness layer for both the ten weak bare words
and the expanded B12 fan/ear domain. -/

namespace DiskCovering.N17.Lower.Classification.WeakScalar

open DiskCovering.N17.Lower.Classification.DirectCertificate DiskCovering.N17.Lower.Classification.ActualScalar DiskCovering.N17.Lower.Classification.CollarChains DiskCovering.N17.Lower.Classification.ActualPrice ActualPriceInput.ActualPrice
open DiskCovering.Geometry.Basic.AngleIncrement

noncomputable section

variable {w : Word} {ρ : ℝ} (X : Realization w ρ)

def column (j : ℕ) : ℝ :=
  if j < w.outer then X.arc j
  else if j < w.outer + w.inner then X.delta (j - w.outer)
  else if j < w.outer + w.inner + w.inner then X.window (j - (w.outer + w.inner))
  else 0

theorem column_arc {j : ℕ} (hj : j < w.outer) : column X j = X.arc j := by
  simp [column, hj]

theorem column_delta {j : ℕ} (hj : j < w.inner) : column X (w.outer + j) = X.delta j := by
  simp [column, show ¬w.outer + j < w.outer by omega, show w.outer + j < w.outer + w.inner by omega]

theorem column_window {j : ℕ} (hj : j < w.inner) :
    column X (w.outer + w.inner + j) = X.window j := by
  simp [column, show ¬w.outer + w.inner + j < w.outer by omega,
    show ¬w.outer + w.inner + j < w.outer + w.inner by omega,
    show w.outer + w.inner + j < w.outer + w.inner + w.inner by omega]

theorem column_zero {j : ℕ} (hj : w.outer + w.inner + w.inner ≤ j) : column X j = 0 := by
  simp [column, show ¬j < w.outer by omega, show ¬j < w.outer + w.inner by omega,
    show ¬j < w.outer + w.inner + w.inner by omega]

theorem delta_columns (i len : ℕ) :
    sumOn (List.range len) (fun h => column X (w.outer + (i + h) % w.inner)) =
      sumOn (List.range len) (fun h => X.delta ((i + h) % w.inner)) :=
  sumOn_congr _ (fun _ _ => column_delta X (Nat.mod_lt _ X.inner_pos))

theorem primitive_route_value {i len : ℕ} (hi : i < w.inner) :
    sparseValue ((Primitive.route i len).terms w) (column X) =
      sumOn (List.range len) (fun h => X.delta ((i + h) % w.inner)) -
        X.window i / 2 - X.window ((i + len - 1) % w.inner) / 2 -
        sumOn (List.range (w.routeLength i len - 1))
          (fun h => X.arc ((w.guard i + h + 1) % w.outer)) := by
  simp only [Primitive.terms, sparseValue_append, sparseValue_map]
  rw [delta_columns]
  have hs : sumOn (List.range (w.routeLength i len - 1))
      (fun h => column X ((w.guard i + h + 1) % w.outer)) =
      sumOn (List.range (w.routeLength i len - 1))
        (fun h => X.arc ((w.guard i + h + 1) % w.outer)) :=
    sumOn_congr _ (fun _ _ => column_arc X (Nat.mod_lt _ X.outer_pos))
  rw [hs]
  simp only [sparseValue, sumOn_cons, sumOn_nil, Rat.cast_one, Rat.cast_neg,
    Rat.cast_div, Rat.cast_ofNat, one_mul, add_zero]
  rw [column_window X hi, column_window X (Nat.mod_lt _ X.inner_pos)]
  ring

theorem fan_budget {i : ℕ} {ns : List ℕ} (hc : (Primitive.fan i ns).check w = true) :
    sumOn ns X.arc < (3533 / 10000 : ℝ) := by
  have hh : (i < w.inner ∧ ns ≠ [] ∧ ns.Nodup) ∧
      ns.all (fun j => (neighbors w i).contains j) = true := by
    simpa only [Primitive.check, Bool.and_eq_true, decide_eq_true_eq] using hc
  have member (j : ℕ) (hj : j ∈ ns) :
      ∃ f ∈ w.mixedFaces, w.outer + i ∈ faceVertices f ∧ j ∈ faceVertices f ∧ j < w.outer := by
    have hm : j ∈ neighbors w i := by
      simpa only [List.contains_iff_mem] using List.all_eq_true.mp hh.2 j hj
    obtain ⟨f, hf, hjf⟩ := List.mem_flatMap.mp hm
    have hf' := List.mem_filter.mp hf
    have hj' := List.mem_filter.mp hjf
    exact ⟨f, hf'.1, by simpa only [List.contains_iff_mem] using hf'.2,
      hj'.1, of_decide_eq_true hj'.2⟩
  apply X.common_neighbor_budget ns hh.1.2.2 (X.core i)
  · intro j hj
    obtain ⟨f, hf, hi, hjf, hlt⟩ := member j hj
    exact hlt
  · intro j hj
    obtain ⟨f, hf, hi, hjf, hlt⟩ := member j hj
    exact X.mixed_neighbor_close hf hi hjf

theorem primitive_bound (hw : w.windingCheck = true) (r : Primitive) (upper : ℚ)
    (hc : r.check w = true) (hu : r.rhs = some upper) :
    sparseValue (r.terms w) (column X) ≤ (upper : ℝ) := by
  cases r with
  | f i p =>
      have hh : i < w.inner ∧ 0 ≤ p := of_decide_eq_true hc
      obtain ⟨price, hp, hk, hs, hupper⟩ := priceLookup_spec actualPrices .f p upper hu
      have h := X.f_price hw hh.1 hp hk
      rw [hs, hupper] at h
      simp only [Primitive.terms, sparseValue, sumOn_cons, sumOn_nil, Rat.cast_one,
        one_mul, add_zero]
      rw [column_arc X (X.bii_rods hw hh.1).1, column_delta X hh.1]
      linarith
  | g i q =>
      have hh : i < w.inner ∧ 1 ≤ q := of_decide_eq_true hc
      obtain ⟨price, hp, hk, hs, hupper⟩ := priceLookup_spec actualPrices .g q upper hu
      have h := X.g_price hw hh.1 hp hk (by simpa only [hs] using hh.2)
      rw [hs, hupper] at h
      simp only [Primitive.terms, sparseValue, sumOn_cons, sumOn_nil, Rat.cast_one,
        Rat.cast_sub, one_mul, add_zero]
      rw [column_arc X (X.bii_rods hw hh.1).1, column_window X hh.1]
      linarith
  | same i len q =>
      have hh : (i < w.inner ∧ 2 ≤ len ∧ len ≤ w.inner ∧ 0 ≤ q ∧
          w.routeLength i len = 0 ∧ w.guard ((i + len - 1) % w.inner) = w.guard i) ∧
          w.routeCheck i len = true := by
        simpa only [Primitive.check, Bool.and_eq_true, decide_eq_true_eq] using hc
      obtain ⟨price, hp, hk, hs, hupper⟩ := priceLookup_spec actualPrices .g q upper hu
      have h := X.same_guard_price hw hh.1.1 (by omega) hh.1.2.2.2.2.1 hh.1.2.2.2.2.2 hh.2 hp hk
      rw [hs, hupper] at h
      simp only [Primitive.terms, sparseValue_append, sparseValue_map]
      rw [delta_columns]
      simp only [sparseValue, sumOn_cons, sumOn_nil, Rat.cast_one, one_mul, add_zero]
      rw [column_arc X (X.bii_rods hw hh.1.1).1]
      linarith
  | route i len =>
      have hh : (i < w.inner ∧ 2 ≤ len ∧ len ≤ w.inner ∧
          0 < w.routeLength i len ∧ w.routeLength i len < w.outer) ∧
          w.routeCheck i len = true := by
        simpa only [Primitive.check, Bool.and_eq_true, decide_eq_true_eq] using hc
      have h := X.route_bound hw hh.1.1 (by omega) hh.1.2.2.2.1 hh.2
      have hu' : upper = 0 := (Option.some.inj hu).symm
      subst upper
      rw [primitive_route_value X hh.1.1]
      norm_num
      linarith
  | fan i ns =>
      have hh := Bool.and_eq_true_iff.mp hc
      have hn (j : ℕ) (hj : j ∈ ns) : j < w.outer := by
        have hm : j ∈ neighbors w i := by
          simpa only [List.contains_iff_mem] using List.all_eq_true.mp hh.2 j hj
        obtain ⟨f, hf, hjf⟩ := List.mem_flatMap.mp hm
        exact of_decide_eq_true (List.mem_filter.mp hjf).2
      have h := fan_budget X hc
      have hu' : upper = 3533 / 10000 := (Option.some.inj hu).symm
      subst upper
      simp only [Primitive.terms, sparseValue_map, Rat.cast_one, one_mul]
      have he : sumOn ns (column X) = sumOn ns X.arc := sumOn_congr ns (fun j hj => column_arc X (hn j hj))
      rw [he]
      norm_num at ⊢
      exact h.le
  | earArc m =>
      have hh : m < w.outer ∧ earFace w m ∈ w.mixedFaces ∧
          ∀ j ∈ earOwners w m, j ∈ faceVertices (earFace w m) := of_decide_eq_true hc
      have h := X.ear_arc_bound hh.1 hh.2.1 hh.2.2
      have hu' : upper = 2037 / 10000 := (Option.some.inj hu).symm
      subst upper
      simp only [Primitive.terms, sparseValue_map, Rat.cast_one, one_mul]
      have he : sumOn (earOwners w m) (column X) = X.earArc m := by
        apply sumOn_congr
        intro j hj
        apply column_arc X
        simp only [earOwners, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl
        · exact Nat.mod_lt _ X.outer_pos
        · exact hh.1
        · exact Nat.mod_lt _ X.outer_pos
      rw [he]
      norm_num at ⊢
      exact h.le

include X in
/-- No geometric premise remains in a checked scalar certificate beyond
the actual anchors, rods, and responsibility partition in Realization. -/
theorem Certificate.excludes (c : Certificate) (hc : c.check w = true) : False := by
  have hh := hc
  simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hw : w.windingCheck = true := by tauto
  have ht : c.terms.all (fun t => decide (0 ≤ t.weight) && t.row.check w && t.row.rhs.isSome) = true := by tauto
  apply Certificate.excludes_algebra w c hc (column X) (fun j hj => column_zero X hj)
  · intro j hj
    rw [column_arc X hj]
    exact X.arc_bounds hj
  · have he : sumOn (List.range w.outer) (column X) = sumOn (List.range w.outer) X.arc :=
      sumOn_congr _ (fun j hj => column_arc X (List.mem_range.mp hj))
    rw [he, X.arc_sum]
  · have he : sumOn (List.range w.inner) (fun j => column X (w.outer + j)) =
        sumOn (List.range w.inner) X.delta :=
      sumOn_congr _ (fun j hj => column_delta X (List.mem_range.mp hj))
    rw [he]
    exact (X.winding hw).ge
  · intro t hmem
    have ht' := List.all_eq_true.mp ht t hmem
    have hcheck : t.row.check w = true := by
      simp only [Bool.and_eq_true] at ht'
      tauto
    have hsome : t.row.rhs.isSome = true := by
      simp only [Bool.and_eq_true] at ht'
      tauto
    cases hu : t.row.rhs with
    | none => simp [hu] at hsome
    | some upper =>
        have h := primitive_bound X hw t.row upper hcheck hu
        simpa only [hu, Option.getD_some] using h

end
end DiskCovering.N17.Lower.Classification.WeakScalar
