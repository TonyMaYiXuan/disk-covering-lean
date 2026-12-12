module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.CaseRealization
public import DiskCovering.N16.Lower.Residual.ForceCertificate
public import DiskCovering.N16.Lower.Residual.ForceSoundness
public import DiskCovering.Exact.Root.BoxForest

@[expose] public section

namespace DiskCovering.N16.Lower.Residual.Forest
open Exact.Root (ClosedBox)
open Geometry.Basic (dot length vsub)

open DiskCovering.N16.Lower.Classification

open scoped BigOperators
noncomputable section

def NoncandidateExclusionGoal : Prop :=
  ∀ (k : Fin 176) (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ),
    k ≠ Classification.Input.candidateCase → ρ ≤ (Classification.Input.forceUpper : ℝ) →
    CaseRealization k u z ρ → False

/-! Exact semantic payload for connecting one integer force certificate to a
case realization.  The circular-arc half-plane inequalities and the mapping
of certificate rods into the auxiliary graph are explicit fields; the
certificate checker alone does not imply them. -/

def ForceRealizationFacts (k : Fin 176) (c : ForceCertificate) : Prop :=
  ∀ (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ), CaseRealization k u z ρ →
    z 0 = (1,0) ∧
    (∀ i : Fin c.caps.length, length (z (i.val+1)) = 1) ∧
    (∀ i : Fin c.caps.length,
      ((c.caps.get i).offset : ℝ) ≤
        1000 * dot (c.caps.get i).normal.real (z (i.val+1))) ∧
    (∀ e ∈ c.rods,
      length (vsub (z e.source) (z e.target)) ≤
        (Classification.Input.forceUpper : ℝ))

def NoncandidateForceFacts : Prop :=
  ∀ k : Fin 176, k ≠ Classification.Input.candidateCase →
    ∃ c : ForceCertificate, c.Valid ∧ ForceRealizationFacts k c

/-! A leaf can be discharged from two semantic bindings: every
certificate rod must be an actual auxiliary edge, and every certificate cap
must contain the corresponding boundary arc inside the given leaf box.  Both
the cap premise and the exclusion conclusion require membership in that box.
The metric bound is inherited from `CaseRealization`, with the common force
threshold supplied separately. -/

theorem force_leaf_excludes_of_semantic_data
    (k : Fin 176) (c : ForceCertificate) (hc : c.Valid)
    (b : ClosedBox (Classification.Input.caseBoundary k))
    (hboundary : c.boundary = Classification.Input.caseBoundary k)
    (hmap : ∀ e ∈ c.rods,
      ∃ a ∈ auxiliary (Classification.Input.caseBoundary k)
          (Classification.Input.caseFaces k),
        e.source = a.1 ∧ e.target = a.2)
    (hcap : ∀ (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ),
      CaseRealization k u z ρ →
      b.Contains (caseBoundaryRestriction k u) →
      ∀ i : Fin c.caps.length,
        ((c.caps.get i).offset : ℝ) ≤
          1000 * dot (c.caps.get i).normal.real (z (i.val+1))) :
    ∀ (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ),
      ρ ≤ (Classification.Input.forceUpper : ℝ) →
      CaseRealization k u z ρ →
      b.Contains (caseBoundaryRestriction k u) → False := by
  intro u z ρ hρ hcase hbox
  obtain ⟨hbase, hunit⟩ := case_realization_boundary_unit k u z ρ hcase
  have hcaps : c.caps.length + 1 = Classification.Input.caseBoundary k :=
    hc.2.2.2.1.trans hboundary
  have hunit' : ∀ i : Fin c.caps.length, length (z (i.val+1)) = 1 := by
    intro i
    have hi := hunit ⟨i.val+1, by omega⟩
    simpa using hi
  apply ForceCertificate.excludes c hc z hbase hunit' (hcap u z ρ hcase hbox)
  intro e he
  obtain ⟨a, ha, hsource, htarget⟩ := hmap e he
  have hlen := hcase.2.2.2 a ha
  have hlen' : length (vsub (z e.source) (z e.target)) ≤ ρ := by
    simpa [hsource, htarget] using hlen
  have hρ' : ρ ≤ (30821980189863 : ℝ)/10^14 := by
    simpa [Classification.Input.forceUpper] using hρ
  have hupper := hlen'.trans hρ'
  simpa [Classification.Input.forceUpper] using hupper

theorem noncandidate_exclusion_of_force_facts
    (h : NoncandidateForceFacts) : NoncandidateExclusionGoal := by
  intro k u z ρ hk hρ hcase
  obtain ⟨c, hc, hf⟩ := h k hk
  obtain ⟨hbase, hunit, hcap, hrods⟩ := hf u z ρ hcase
  apply c.excludes hc z hbase hunit hcap
  intro e he
  have he' := hrods e he
  simpa [Classification.Input.forceUpper] using he'

abbrev BoxForest (n : ℕ) :=
  Exact.Root.BoxForest n ℕ (fun _ => True)

structure ForestSemanticFacts where
  rootBox : Fin 176 → ClosedBox 16
  forest : ∀ k, BoxForest 16 (rootBox k)
  root_contains : ∀ (k : Fin 176) (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ),
    CaseRealization k u z ρ → (rootBox k).Contains u
  leaf_sound : ∀ k : Fin 176, (forest k).ForallLeaves (fun _ b =>
    ∀ (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ),
      CaseRealization k u z ρ → b.Contains u →
      k ≠ Classification.Input.candidateCase →
      ρ ≤ (Classification.Input.forceUpper : ℝ) → False)

theorem noncandidate_exclusion_of_forest_facts
    (h : ForestSemanticFacts) : NoncandidateExclusionGoal := by
  intro k u z ρ hk hρ hcase
  apply Exact.Root.BoxForest.excludes
    (P := fun v => CaseRealization k v z ρ)
    (h.forest k)
    ((h.forest k).forallLeaves_mono (h.leaf_sound k)
      (fun _ _ hl v hb hp => hl v z ρ hp hb hk hρ)) u
  · exact h.root_contains k u z ρ hcase
  · exact hcase
  · trivial

/-! The actual forest files use one coordinate for each active boundary point,
not a padded sixteen-coordinate box.  The dependent version below keeps that
dimension in the type.  In particular, a leaf semantic fact is stated for the
same restricted point that the topology certificate contains; it cannot be
silently replaced by a padded box or by a different case. -/

structure CaseForestSemanticFacts where
  rootBox : ∀ k : Fin 176, ClosedBox (Classification.Input.caseBoundary k)
  forest : ∀ (k : Fin 176), k ≠ Classification.Input.candidateCase →
    BoxForest (Classification.Input.caseBoundary k) (rootBox k)
  root_contains : ∀ (k : Fin 176) (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ),
    CaseRealization k u z ρ →
      (rootBox k).Contains (caseBoundaryRestriction k u)
  leaf_sound : ∀ (k : Fin 176) (hk : k ≠ Classification.Input.candidateCase),
    (forest k hk).ForallLeaves (fun _ b =>
      ∀ (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ),
        CaseRealization k u z ρ →
        b.Contains (caseBoundaryRestriction k u) →
        ρ ≤ (Classification.Input.forceUpper : ℝ) → False)

theorem noncandidate_exclusion_of_case_forest_facts
    (h : CaseForestSemanticFacts) : NoncandidateExclusionGoal := by
  intro k u z ρ hk hρ hcase
  let P : (Fin (Classification.Input.caseBoundary k) → ℝ) → Prop :=
    fun x => ∃ u' : Fin 16 → ℝ,
      CaseRealization k u' z ρ ∧ caseBoundaryRestriction k u' = x
  have hleaf : (h.forest k hk).ForallLeaves (fun _ b =>
      ∀ x, b.Contains x → P x → False) := by
    apply (h.forest k hk).forallLeaves_mono (h.leaf_sound k hk)
    intro tag b hl x hbox hx
    obtain ⟨u', hcase', hrestrict'⟩ := hx
    apply hl u' z ρ hcase' (by
      simpa [hrestrict'] using hbox) hρ
  have hforest := Exact.Root.BoxForest.excludes
    (P := P) (h.forest k hk) hleaf
  have hroot := h.root_contains k u z ρ hcase
  have hpoint : P (caseBoundaryRestriction k u) := ⟨u, hcase, rfl⟩
  exact hforest _ hroot hpoint trivial

end
end DiskCovering.N16.Lower.Residual.Forest
