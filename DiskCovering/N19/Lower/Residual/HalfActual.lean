module

public import DiskCovering.N19.Lower.Residual.HalfSelection
public import DiskCovering.N19.Lower.Residual.TwoEarPair
public import DiskCovering.N19.Lower.Residual.HalfSelectionData
public import DiskCovering.N19.Lower.Classification.HalfGeometryActual
public import DiskCovering.Proof.BranchRefutation

@[expose] public section

/-!
The original closed partition, all original role inputs, their actual
continuous geometry, and the original finite dual bounds in one theorem.
The real half configurations are unchanged when selecting a source leaf.
-/

namespace DiskCovering.N19.Lower.Residual.Hexagon.HalfActual
open Root (radius)
open DiskCovering.Exact.Root (ClosedBox)

open DiskCovering.N19.Lower.Residual.Hexagon.HalfRealization
open Classification.Model Classification.HexagonFaces Classification.HexagonHalfRoles
open scoped BigOperators
noncomputable section

/-- Both original pairings have the strict common budget.  The only real
inputs are the literal two half geometries; all partition, interval-row,
and Gram-dual obligations are discharged by the actual source data. -/
theorem two_ear_sum_lt {x : Fin 3 → ℝ} {other : Fin 3}
    (hother : other = 1 ∨ other = 2) (hx : DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.domain.Contains x)
    {vl pl ql tl vr pr qr tr : Point} {cl cr : Fin 3 → ℝ}
    (hl : Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines (x 0) (x 1) (x 2) vl pl ql tl cl)
    (hr : Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
      (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x other 0) (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x other 1)
      (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x other 2) vr pr qr tr cr) :
    (∑ j, cl j) + (∑ j, cr j) < (3731 / 10000 : ℝ) := by
  obtain ⟨leaf, hleaf⟩ := DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.coverage hx
  let i := DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.index leaf other hother
  obtain ⟨hcl, hco⟩ := DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.lookup_keys leaf other hother
  have hcheck := DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.row_checked i
  change (DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.row i).branch.check
    (DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.row i).leaf (DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.row i).other = true at hcheck
  rw [hcl, hco] at hcheck
  exact HalfSelection.Branch.sound hcheck hother hleaf hl hr

theorem excludes {x : Fin 3 → ℝ} {other : Fin 3}
    (hother : other = 1 ∨ other = 2) (hx : DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.domain.Contains x)
    {vl pl ql tl vr pr qr tr : Point} {cl cr : Fin 3 → ℝ}
    (hl : Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines (x 0) (x 1) (x 2) vl pl ql tl cl)
    (hr : Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
      (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x other 0) (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x other 1)
      (DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.roleParameters x other 2) vr pr qr tr cr)
    (hresource : 1 - 7 * (4473 / 50000 : ℝ) ≤ (∑ j, cl j) + (∑ j, cr j)) : False := by
  have hupper := two_ear_sum_lt hother hx hl hr
  have hgap := DiskCovering.N19.Lower.Residual.Hexagon.TwoEarPair.strict_budget_gap
  linarith

private def realizes : Proof.BranchRefutation.Domain Unit RawCircle :=
  fun _ _ raw => HexagonFamily raw

private def twoEarDomain : Proof.BranchRefutation.Domain Unit RawCircle :=
  fun _ _ raw => ∃ (hk : raw.k = 6) (role : FaceRole raw hk), role.kind ≠ .central

private def inInput (rows : Fin 434 → DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case) (source : DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case) : Prop :=
  ∃ i, rows i = source

/-- The original leaf and pairing are bound to a short role of the same raw circle. -/
private def inputRealization (ρ : ℝ) (_ : Unit) (raw : RawCircle ρ)
    (source : DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case) : Prop :=
  HexagonFamily raw ∧
    ∃ (hk : raw.k = 6) (short : FaceRole raw hk),
      short.kind ≠ .central ∧
      (DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes source.leaf).Contains (parameters short) ∧
      otherRole short = source.other

private abbrev SourceGoal (rows : Fin 434 → DiskCovering.N19.Lower.Residual.Hexagon.HalfSelection.Case) : Prop :=
  Proof.BranchRefutation.Binds radius realizes twoEarDomain inInput inputRealization rows

private abbrev SoundnessGoal : Prop :=
  Proof.BranchRefutation.Sound radius DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.checkRows
    inInput inputRealization (fun _ _ _ _ => False)

private theorem actual_source (base : ScalarBase) : SourceGoal DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.row := by
  intro ρ k raw _ hhex hrole
  obtain ⟨hk, role, hkind⟩ := hrole
  obtain ⟨short, hkind_eq, hshort⟩ := exists_short base role hkind
  have hs : short.kind ≠ .central := by
    rw [hkind_eq]
    exact hkind
  have hd := parameters_domain hhex short hs hshort
  have hx : DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.domain.Contains (parameters short) := by
    intro j
    fin_cases j
    · simpa [DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.domain, BoxPartition.Box.toClosedBox, DiskCovering.Exact.Root.ClosedBox.ofRat] using hd.1
    · simpa [DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.domain, BoxPartition.Box.toClosedBox, DiskCovering.Exact.Root.ClosedBox.ofRat] using hd.2.1
    · simpa [DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.domain, BoxPartition.Box.toClosedBox, DiskCovering.Exact.Root.ClosedBox.ofRat] using hd.2.2
  obtain ⟨leaf, hleaf⟩ := DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.coverage hx
  let i := DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.index leaf (otherRole short) (otherRole_cases short)
  have hkeys : (DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.row i).leaf = leaf ∧
      (DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.row i).other = otherRole short :=
    DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.lookup_keys leaf (otherRole short) (otherRole_cases short)
  exact ⟨DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.row i, ⟨i, rfl⟩, hhex, hk, short, hs,
    by simpa only [hkeys.1] using hleaf, hkeys.2.symm⟩

private theorem source_sound (base : ScalarBase) : SoundnessGoal := by
  intro rows hchecked ρ k raw source _ hrow hrealized
  obtain ⟨i, rfl⟩ := hrow
  obtain ⟨hhex, hk, short, hs, hleaf, hother⟩ := hrealized
  have hall : ∀ j, (rows j).check = true := DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.checkRows_sound hchecked
  have hcheck : (rows i).branch.check (rows i).leaf (rows i).other = true := hall i
  have hl := Classification.HalfGeometryActual.geometry base hhex short hs
  have hr := Classification.HalfGeometryActual.geometry base hhex (short.other hs) hs
  rw [other_parameters base short hs] at hr
  rw [hother] at hr
  have hpair : (rows i).other = 1 ∨ (rows i).other = 2 := hother ▸ otherRole_cases short
  have hupper := HalfSelection.Branch.sound hcheck hpair hleaf hl hr
  have hresource := capacities_resource base hhex short hs
  have hgap := DiskCovering.N19.Lower.Residual.Hexagon.TwoEarPair.strict_budget_gap
  norm_num [Aplus] at hresource
  linarith

/-- Exclude both two-ear roles of the classified circle using its actual certificate source. -/
theorem exclude_noncentral (base : ScalarBase)
    {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (hhex : HexagonFamily raw) (role : FaceRole raw hk) (hkind : role.kind ≠ .central) : False :=
  Proof.BranchRefutation.excludes_of_checked (actual_source base) (source_sound base)
    DiskCovering.N19.Lower.Residual.Hexagon.HalfSelectionData.actual_check ρ () raw raw.radius_lt hhex ⟨hk, role, hkind⟩

end
end DiskCovering.N19.Lower.Residual.Hexagon.HalfActual
