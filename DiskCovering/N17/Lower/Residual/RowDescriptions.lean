module

public import DiskCovering.N17.Lower.Residual.PackedRowSemantics

@[expose] public section

/-! Four semantic forms suffice for every actual Gram/affine row.  Matching
checks retain all original coefficients and right-hand sides.  Geometry only
has to prove a norm bound, a rod bound, a rational linear gap inequality, or a
cosine-envelope domain and the actual anchor dot-product identity.
-/

namespace DiskCovering.N17.Lower.Residual

open Energy.Graph.GramAffineBound Energy.Graph.Exact.SparseGram

inductive RowDescriptor where
  | norm (node : Nat) (rhs : ℚ)
  | rod (left right : Nat) (rhs : ℚ)
  | linear (coefficients : Array (Nat × ℚ)) (rhs : ℚ)
  | cosine (use : CosineUse) (isLower : Bool)

namespace RowDescriptor

def template : RowDescriptor → PackedRow
  | .norm i rhs => ⟨"norm", #[(i, i, 1)], #[], rhs⟩
  | .rod i j rhs => ⟨"rod", #[(i, i, 1), (j, j, 1), (i, j, -2)], #[], rhs⟩
  | .linear a rhs => ⟨"linear", #[], a, rhs⟩
  | .cosine u lower =>
    let e := CosineEnvelope.Actual.sourceEnvelope u.envelope
    if lower then
      ⟨"cos_lower", #[(u.left, u.right, -1)],
        (u.gapIndices.map (fun j => (j, e.p))).toArray, -e.lower⟩
    else
      ⟨"cos_upper", #[(u.left, u.right, 1)],
        (u.gapIndices.map (fun j => (j, -e.p))).toArray, e.upper⟩

def rhs (d : RowDescriptor) : ℚ := d.template.rhs

noncomputable def eval {n b : ℕ} (d : RowDescriptor)
    (x y : Fin n → ℝ) (gap : Fin b → ℝ) : ℝ :=
  match d with
  | .norm i _ => (extend x i)^2 + (extend y i)^2
  | .rod i j _ => (extend x i-extend x j)^2 + (extend y i-extend y j)^2
  | .linear a _ => (a.toList.map (fun t => (t.2 : ℝ)*extend gap t.1)).sum
  | .cosine u lower =>
    let e := CosineEnvelope.Actual.sourceEnvelope u.envelope
    let dot := extend x u.left*extend x u.right + extend y u.left*extend y u.right
    if lower then -dot + (e.p : ℝ)*u.arc gap else dot-(e.p : ℝ)*u.arc gap

def Valid (n b : ℕ) : RowDescriptor → Prop
  | .norm i _ => i < n
  | .rod i j _ => i < n ∧ j < n ∧ i ≤ j
  | .linear a _ => ∀ t ∈ a.toList, t.1 < b
  | .cosine u _ => u.left < n ∧ u.right < n ∧ u.left ≤ u.right ∧
      ∀ i ∈ u.gapIndices, i < b

instance (n b : ℕ) (d : RowDescriptor) : Decidable (d.Valid n b) := by
  cases d <;> unfold Valid <;> infer_instance

private theorem list_sum_scalar {α : Type*} (xs : List α) (c : ℝ) (f : α → ℝ) :
    (xs.map (fun x => c*f x)).sum = c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem template_eval {n b : ℕ} (d : RowDescriptor) (hv : d.Valid n b)
    (x y : Fin n → ℝ) (gap : Fin b → ℝ) :
    (d.template.toRow n b).eval (coordinates x y gap) = d.eval x y gap := by
  cases d with
  | norm i rhs =>
    rw [DiskCovering.N17.Lower.Residual.PackedRow.eval_expansion _ (by simpa [template, Valid] using hv) (by simp [template])]
    simp [template, eval, pow_two]
  | rod i j rhs =>
    have hg : ∀ t ∈ (RowDescriptor.rod i j rhs).template.gram.toList,
        t.1 < n ∧ t.2.1 < n := by
      intro t ht
      simp [template] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨hv.1, hv.1⟩
      · exact ⟨hv.2.1, hv.2.1⟩
      · exact ⟨hv.1, hv.2.1⟩
    rw [DiskCovering.N17.Lower.Residual.PackedRow.eval_expansion _ hg (by simp [template])]
    simp [template, eval]
    ring
  | linear a rhs =>
    have ha : ∀ t ∈ (RowDescriptor.linear a rhs).template.phase.toList, t.1 < b := by
      simpa [template, Valid] using hv
    rw [DiskCovering.N17.Lower.Residual.PackedRow.eval_expansion _ (by simp [template]) ha]
    simp [template, eval]
  | cosine u lower =>
    have hg : ∀ t ∈ (RowDescriptor.cosine u lower).template.gram.toList,
        t.1 < n ∧ t.2.1 < n := by
      cases lower <;> simp [template, hv.1, hv.2.1]
    have ha : ∀ t ∈ (RowDescriptor.cosine u lower).template.phase.toList, t.1 < b := by
      cases lower
      all_goals
        intro t ht
        simp [template] at ht
        obtain ⟨j, hj, rfl⟩ := ht
        exact hv.2.2.2 j hj
    rw [DiskCovering.N17.Lower.Residual.PackedRow.eval_expansion _ hg ha]
    cases lower <;>
      simp [template, eval, DiskCovering.N17.Lower.Residual.CosineUse.arc, List.map_map, Function.comp_def, list_sum_scalar]
    simp only [← neg_mul, list_sum_scalar]
    ring

def bindingCheck (d : RowDescriptor) (r : PackedRow) (n b : ℕ) : Bool :=
  decide (d.Valid n b ∧ r.gram = d.template.gram ∧ r.phase = d.template.phase ∧
    r.rhs = d.rhs)

theorem binding_eval {n b : ℕ} (d : RowDescriptor) (r : PackedRow)
    (hc : d.bindingCheck r n b = true) (x y : Fin n → ℝ) (gap : Fin b → ℝ) :
    (r.toRow n b).eval (coordinates x y gap) = d.eval x y gap ∧ r.rhs = d.rhs := by
  have h : d.Valid n b ∧ r.gram = d.template.gram ∧ r.phase = d.template.phase ∧
      r.rhs = d.rhs := of_decide_eq_true hc
  refine ⟨?_, h.2.2.2⟩
  rw [← d.template_eval h.1 x y gap]
  unfold Energy.Graph.GramAffineBound.Row.eval Energy.Graph.GramAffineBound.linear
  apply Finset.sum_congr rfl
  intro v hv
  cases v <;> simp only [Energy.Graph.Exact.SparseGram.PackedRow.toRow, Sum.elim_inl, Sum.elim_inr,
    Energy.Graph.Exact.SparseGram.PackedRow.gramCoefficient, Energy.Graph.Exact.SparseGram.PackedRow.phaseCoefficient, h.2.1, h.2.2.1]

theorem le_of_binding {n b : ℕ} (d : RowDescriptor) (r : PackedRow)
    (hc : d.bindingCheck r n b = true) (x y : Fin n → ℝ) (gap : Fin b → ℝ)
    (h : d.eval x y gap ≤ d.rhs) :
    (r.toRow n b).eval (coordinates x y gap) ≤ r.rhs := by
  obtain ⟨he, hr⟩ := d.binding_eval r hc x y gap
  simpa only [he, hr] using h

theorem eq_of_binding {n b : ℕ} (d : RowDescriptor) (r : PackedRow)
    (hc : d.bindingCheck r n b = true) (x y : Fin n → ℝ) (gap : Fin b → ℝ)
    (h : d.eval x y gap = d.rhs) :
    (r.toRow n b).eval (coordinates x y gap) = r.rhs := by
  obtain ⟨he, hr⟩ := d.binding_eval r hc x y gap
  simpa only [he, hr] using h

theorem cosine_le {n b : ℕ} (u : CosineUse) (lower : Bool)
    (x y : Fin n → ℝ) (gap : Fin b → ℝ)
    (hgram : extend x u.left*extend x u.right + extend y u.left*extend y u.right =
      Real.cos (2*Real.pi*u.arc gap))
    (hdomain : ((CosineEnvelope.Actual.sourceEnvelope u.envelope).lo : ℝ) ≤ u.arc gap ∧
      u.arc gap ≤ ((CosineEnvelope.Actual.sourceEnvelope u.envelope).hi : ℝ)) :
    (RowDescriptor.cosine u lower).eval x y gap ≤ (RowDescriptor.cosine u lower).rhs := by
  have h := CosineEnvelope.Actual.source_sound u.envelope hdomain
  cases lower <;> dsimp [eval, rhs, template]
  all_goals rw [hgram]
  all_goals push_cast
  all_goals linarith [h.1, h.2]

end RowDescriptor

structure RowDescriptions where
  sourceId : String
  leRows : Array RowDescriptor
  eqRows : Array RowDescriptor

def RowDescriptions.leAt (d : RowDescriptions) (i : Nat) : RowDescriptor :=
  d.leRows.getD i (.linear #[] 0)

def RowDescriptions.eqAt (d : RowDescriptions) (i : Nat) : RowDescriptor :=
  d.eqRows.getD i (.linear #[] 0)

def RowDescriptions.check (d : RowDescriptions) (input : Input) : Bool :=
  decide (d.leRows.size = input.leRows.size ∧
    d.eqRows.size = input.eqRows.size ∧
    (∀ i : Fin input.leRows.size, (d.leAt i.val).bindingCheck input.leRows[i.val] input.n input.b = true) ∧
    (∀ i : Fin input.eqRows.size, (d.eqAt i.val).bindingCheck input.eqRows[i.val] input.n input.b = true))

theorem RowDescriptions.le_sound (d : RowDescriptions) (input : Input)
    (hc : d.check input = true) (x y : Fin input.n → ℝ) (gap : Fin input.b → ℝ)
    (h : ∀ i : Fin input.leRows.size, (d.leAt i.val).eval x y gap ≤ (d.leAt i.val).rhs) :
    ∀ i, (input.problem.leRow i).eval (coordinates x y gap) ≤ (input.problem.leRow i).rhs := by
  have hd : d.leRows.size = input.leRows.size ∧
      d.eqRows.size = input.eqRows.size ∧
      (∀ i : Fin input.leRows.size, (d.leAt i.val).bindingCheck input.leRows[i.val] input.n input.b = true) ∧
      (∀ i : Fin input.eqRows.size, (d.eqAt i.val).bindingCheck input.eqRows[i.val] input.n input.b = true) :=
    of_decide_eq_true hc
  intro i
  exact (d.leAt i.val).le_of_binding input.leRows[i.val] (hd.2.2.1 i) x y gap (h i)

theorem RowDescriptions.eq_sound (d : RowDescriptions) (input : Input)
    (hc : d.check input = true) (x y : Fin input.n → ℝ) (gap : Fin input.b → ℝ)
    (h : ∀ i : Fin input.eqRows.size, (d.eqAt i.val).eval x y gap = (d.eqAt i.val).rhs) :
    ∀ i, (input.problem.eqRow i).eval (coordinates x y gap) = (input.problem.eqRow i).rhs := by
  have hd : d.leRows.size = input.leRows.size ∧
      d.eqRows.size = input.eqRows.size ∧
      (∀ i : Fin input.leRows.size, (d.leAt i.val).bindingCheck input.leRows[i.val] input.n input.b = true) ∧
      (∀ i : Fin input.eqRows.size, (d.eqAt i.val).bindingCheck input.eqRows[i.val] input.n input.b = true) :=
    of_decide_eq_true hc
  intro i
  exact (d.eqAt i.val).eq_of_binding input.eqRows[i.val] (hd.2.2.2 i) x y gap (h i)

structure DescriptionSource where
  sourceId : String
  leIndices : Array Nat
  eqIndices : Array Nat

def DescriptionSource.assemble (s : DescriptionSource) (pool : Array RowDescriptor) : RowDescriptions :=
  { sourceId := s.sourceId
    leRows := s.leIndices.map (fun i => pool.getD i (.linear #[] 0))
    eqRows := s.eqIndices.map (fun i => pool.getD i (.linear #[] 0)) }

def DescriptionSource.check (s : DescriptionSource) (pool : Array RowDescriptor)
    (input : Input) : Bool :=
  s.leIndices.all (fun i => decide (i < pool.size)) &&
    s.eqIndices.all (fun i => decide (i < pool.size)) &&
    (s.assemble pool).check input

theorem DescriptionSource.check_rows (s : DescriptionSource) (pool : Array RowDescriptor)
    (input : Input) (hc : s.check pool input = true) :
    (s.assemble pool).check input = true := by
  simp only [DescriptionSource.check, Bool.and_eq_true] at hc
  exact hc.2

end DiskCovering.N17.Lower.Residual
