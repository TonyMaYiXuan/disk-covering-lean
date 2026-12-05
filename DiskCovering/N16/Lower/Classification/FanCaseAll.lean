module

public import DiskCovering.N16.Lower.Classification.CaseRealization
public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.CaseAngleGates
public import DiskCovering.N16.Lower.Classification.FanTargetRelations
public import DiskCovering.N16.Lower.Classification.FanCycleActual
public import DiskCovering.N16.Lower.Classification.FanAnchorPermutation
public import DiskCovering.N16.Lower.Classification.FanTransport
public import DiskCovering.N16.Lower.Classification.CaseAngleSound

@[expose] public section

/-! Recover the retained original case using its actual rods and anchors. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16.Root DiskCovering.N16.Residual.Forest

open DiskCovering
open DiskCovering.N16
open DiskCovering.N16.Classification.Model
open DiskCovering.N16.Classification

noncomputable section

theorem fan_actual_case_with_angle (ρ : ℝ) (s : TwoCoreInput ρ)
    (row : FanRow) (m : FanMap) (hi : m.caseIndex < 176)
    (hrow : row ∈ fanCertificateRows) (hmodel : row.witness = .model m)
    (hretained : (⟨m.caseIndex, hi⟩ : Fin 176) ∈ actual34)
    (fanSourceNode : ℕ → ℕ) (T : Point → Point) (u : ℕ → ℝ)
    (hisometry : ∀ p q, length (vsub (T p) (T q)) = length (vsub p q))
    (hanchor : ∀ i < Classification.Input.caseBoundary ⟨m.caseIndex,hi⟩,
      T (twoCoreNode ρ s (fanSourceNode (fanInverseNode row.key m i))) = boundaryPoint (u i))
    (hsource : ∀ e ∈ auxiliary row.key.boundary (fanFaces row.key),
      (fanSourceNode e.1, fanSourceNode e.2) ∈ auxiliary s.B s.faces ∨
      (fanSourceNode e.2, fanSourceNode e.1) ∈ auxiliary s.B s.faces)
    (hu0 : ∀ i < Classification.Input.caseBoundary ⟨m.caseIndex,hi⟩, 0 ≤ u i)
    (hu1 : ∀ i < Classification.Input.caseBoundary ⟨m.caseIndex,hi⟩, u i ≤ 1)
    (horder : ∀ i j, i < Classification.Input.caseBoundary ⟨m.caseIndex,hi⟩ →
      j < Classification.Input.caseBoundary ⟨m.caseIndex,hi⟩ → i ≤ j → u i ≤ u j)
    (hB : 0 < Classification.Input.caseBoundary ⟨m.caseIndex,hi⟩) (hfirst : u 0 = 0)
    (hclose : u (Classification.Input.caseBoundary ⟨m.caseIndex,hi⟩) = u 0+1)
    (hlinear : ∀ i < Classification.Input.caseBoundary ⟨m.caseIndex,hi⟩,
      u (i+1)-u i ≤ 9974/100000) :
    ∃ (u' : Fin 16 → ℝ) (z : ℕ → Point), CaseRealization ⟨m.caseIndex,hi⟩ u' z ρ := by
  let k : Fin 176 := ⟨m.caseIndex,hi⟩
  let z := fun i => twoCoreNode ρ s (fanSourceNode (fanInverseNode row.key m i))
  have hrodMap := fanRodMap_of_row row m hrow hmodel
  have hcheck : caseAngleCheck k = true := caseAngle_of_actual34 k hretained
  have hrods : ∀ e ∈ auxiliary (Classification.Input.caseBoundary k) (Classification.Input.caseFaces k),
      length (vsub (z e.2) (z e.1)) ≤ ρ := by
    intro e he
    have hmodelRods := fanRodMapCheck_sound row.key m hi hrodMap e he
    have hactual : (fanSourceNode (fanInverseNode row.key m e.1),
        fanSourceNode (fanInverseNode row.key m e.2)) ∈ auxiliary s.B s.faces ∨
      (fanSourceNode (fanInverseNode row.key m e.2),
        fanSourceNode (fanInverseNode row.key m e.1)) ∈ auxiliary s.B s.faces := by
      rcases hmodelRods with hf | hr
      · exact hsource _ hf
      · exact (hsource _ hr).symm
    rcases hactual with hf | hr
    · dsimp [z]
      rw [length_vsub_swap]
      exact twoCoreAuxiliary_rods ρ s _ hf
    · exact twoCoreAuxiliary_rods ρ s _ hr
  have hrUpper : ρ ≤ (Classification.Input.forceUpper : ℝ) := by
    have hh := s.radius_lt.trans exactRoot.radius_lt_force_upper
    simpa [Classification.Input.forceUpper] using le_of_lt hh
  have hangular : CaseAngularDomain k (fun i => u i.val) :=
    caseAngleCheck_domain k ρ z T u hcheck s.radius_nonneg hrUpper hrods hisometry hanchor
      hu0 hu1 horder hB hfirst hclose hlinear
  have hanchor' : ∀ i : Fin 16, i.val < Classification.Input.caseBoundary k →
      T (z i.val) = (Real.cos (2*Real.pi*u i.val), Real.sin (2*Real.pi*u i.val)) := by
    intro i hi'
    have hh := hanchor i.val hi'
    simpa [boundaryPoint, DiskCovering.UnitDiskVoronoi.boundaryPoint] using hh
  refine ⟨fun i => u i.val,fun i => T (z i),?_⟩
  exact twoCore_case_of_fan_map ρ s row.key m hi hrodMap fanSourceNode T
    (fun i => u i.val) hangular hisometry hanchor' hsource

/-- Rotate or reflect the actual boundary once and transport the retained
case on that same set of physical nodes. -/
theorem fan_actual_case_from_source_boundary (ρ : ℝ) (s : TwoCoreInput ρ)
    (row : FanRow) (m : FanMap) (hi : m.caseIndex < 176)
    (hrow : row ∈ fanCertificateRows) (hmodel : row.witness = .model m)
    (hretained : (⟨m.caseIndex, hi⟩ : Fin 176) ∈ actual34)
    (hkey : row.key.boundary = s.B) (fanSourceNode : ℕ → ℕ)
    (start : ℕ) (hstart : start < s.B) (sourceReverse : Bool)
    (hsourceAnchor : ∀ i < s.B, fanSourceNode i =
      twoCoreTurnAnchorIndex s.B (cyclicTurnIndex s.B start i sourceReverse))
    (hsource : ∀ e ∈ auxiliary row.key.boundary (fanFaces row.key),
      (fanSourceNode e.1, fanSourceNode e.2) ∈ auxiliary s.B s.faces ∨
      (fanSourceNode e.2, fanSourceNode e.1) ∈ auxiliary s.B s.faces) :
    ∃ (u : Fin 16 → ℝ) (z : ℕ → Point), CaseRealization ⟨m.caseIndex,hi⟩ u z ρ := by
  have hmap := fanRodMap_of_row row m hrow hmodel
  simp only [fanRodMapCheck, Bool.and_eq_true, decide_eq_true_eq] at hmap
  rcases hmap with ⟨⟨⟨htarget,hbound⟩,_⟩,_⟩
  obtain ⟨_,_,htargetBoundary⟩ := fanTarget_binding m.caseIndex htarget
  have hcaseB : Classification.Input.caseBoundary ⟨m.caseIndex,hi⟩ = s.B := by
    rw [←htargetBoundary,←hbound,hkey]
  have hpre := fanAnchorPreimage_of_row row m hrow hmodel
  have hrot : m.rotation < s.B := by simpa [hkey] using hpre.1
  have hB : s.B = 11 ∨ s.B = 12 := by rcases s.counts with h | h <;> tauto
  have hpos : 0 < s.B := by rcases hB with h | h <;> omega
  let pre := fanAnchorPreimage s.B m.rotation m.reverse
  have hprelt (i : ℕ) : pre i < s.B := by
    dsimp [pre,fanAnchorPreimage]
    split_ifs <;> exact Nat.mod_lt _ hpos
  let newStart := cyclicTurnIndex s.B start (pre 0) sourceReverse
  let newReverse := fanReverseCompose sourceReverse m.reverse
  have hnewStart : newStart < s.B :=
    cyclicTurnIndex_lt s.B start (pre 0) sourceReverse hstart (hprelt 0)
  have hindex : ∀ i < s.B, fanSourceNode (fanInverseNode row.key m i) =
      twoCoreTurnAnchorIndex s.B (cyclicTurnIndex s.B newStart i newReverse) := by
    intro i hi'
    have hinv := hpre.2 i (by simpa [hkey] using hi')
    have hinv' : fanInverseNode row.key m i = pre i := by simpa [pre,hkey] using hinv
    rw [hinv',hsourceAnchor (pre i) (hprelt i)]
    have hc := fanAnchorComposition s.B start m.rotation i sourceReverse m.reverse
      hB hstart hrot hi'
    simpa [pre,newStart,newReverse] using congrArg (twoCoreTurnAnchorIndex s.B) hc
  let a := twoCoreBoundaryTurn ρ s
  let u := fun i => cyclicTurn s.B newStart i newReverse a
  let T := normalizedOrientation (2*Real.pi*a newStart) newReverse
  have hu := twoCore_cyclicTurn_ordered ρ s newStart hnewStart newReverse
  change u 0 = 0 ∧ u s.B = 1 ∧
    (∀ i < s.B, 0 ≤ u i ∧ u i ≤ 1) ∧
    (∀ i j, i < s.B → j < s.B → i ≤ j → u i ≤ u j) ∧
    (∀ i < s.B, u (i+1)-u i ≤ 9974/100000) at hu
  rcases hu with ⟨hfirst,hlast,hbox,horder,hlinear⟩
  have hanchor : ∀ i < Classification.Input.caseBoundary ⟨m.caseIndex,hi⟩,
      T (twoCoreNode ρ s (fanSourceNode (fanInverseNode row.key m i))) =
        boundaryPoint (u i) := by
    intro i hi'
    have hi'' : i < s.B := by simpa [hcaseB] using hi'
    rw [hindex i hi'']
    exact twoCore_cyclic_anchor ρ s newStart i hnewStart hi'' newReverse
  have hisometry : ∀ p q, length (vsub (T p) (T q)) = length (vsub p q) :=
    cyclicFrame_preserves_length s.B newStart hnewStart newReverse a
  have hpositive : 0 < Classification.Input.caseBoundary ⟨m.caseIndex,hi⟩ := by
    rw [hcaseB]
    exact hpos
  have hclose : u (Classification.Input.caseBoundary ⟨m.caseIndex,hi⟩) = u 0+1 := by
    rw [hcaseB,hlast,hfirst]
    norm_num
  apply fan_actual_case_with_angle ρ s row m hi hrow hmodel hretained fanSourceNode T u
    hisometry hanchor hsource
  · intro i hi'
    exact (hbox i (by simpa [hcaseB] using hi')).1
  · intro i hi'
    exact (hbox i (by simpa [hcaseB] using hi')).2
  · intro i j hi' hj' hij
    exact horder i j (by simpa [hcaseB] using hi') (by simpa [hcaseB] using hj') hij
  · exact hpositive
  · exact hfirst
  · exact hclose
  · intro i hi'
    exact hlinear i (by simpa [hcaseB] using hi')

/-- A geometrically realized member of the finite fan domain gives an
original case. Negative-cycle rows are eliminated using that same boundary
and those same rods. Only the actual fan extraction remains upstream. -/
theorem fan_domain_target_case (ρ : ℝ) (s : TwoCoreInput ρ)
    (key : FanKey) (hmem : key ∈ fanDomain) (hB : key.boundary = s.B)
    (hretained : RetainedFanModels key)
    (fanSourceNode : ℕ → ℕ) (start : ℕ) (hstart : start < s.B) (reverse : Bool)
    (hsourceAnchor : ∀ i < s.B, fanSourceNode i =
      twoCoreTurnAnchorIndex s.B (cyclicTurnIndex s.B start i reverse))
    (hsource : ∀ e ∈ auxiliary key.boundary (fanFaces key),
      (fanSourceNode e.1, fanSourceNode e.2) ∈ auxiliary s.B s.faces ∨
      (fanSourceNode e.2, fanSourceNode e.1) ∈ auxiliary s.B s.faces) :
    ∃ (k : Fin 176) (u : Fin 16 → ℝ) (z : ℕ → Point),
      k ∈ actual34 ∧ CaseRealization k u z ρ := by
  obtain ⟨row,hrow,hrowkey,hcheck⟩ :=
    fanCertificateCheck_sound fanCertificateRows fanCertificate_checked key hmem
  subst key
  cases hw : row.witness with
  | negative cycle =>
      have hc : fanCycleCheck row.key cycle = true := by simpa [fanRowCheck,hw] using hcheck
      let a := twoCoreBoundaryTurn ρ s
      let u := fun i => cyclicTurn s.B start i reverse a
      let T := normalizedOrientation (2*Real.pi*a start) reverse
      have hu := twoCore_cyclicTurn_ordered ρ s start hstart reverse
      change u 0 = 0 ∧ u s.B = 1 ∧
        (∀ i < s.B, 0 ≤ u i ∧ u i ≤ 1) ∧
        (∀ i j, i < s.B → j < s.B → i ≤ j → u i ≤ u j) ∧
        (∀ i < s.B, u (i+1)-u i ≤ 9974/100000) at hu
      rcases hu with ⟨hfirst,hlast,hbox,horder,hlinear⟩
      have hanchor : ∀ i < row.key.boundary,
          T (twoCoreNode ρ s (fanSourceNode i)) = boundaryPoint (u i) := by
        intro i hi
        have hi' : i < s.B := by simpa [hB] using hi
        rw [hsourceAnchor i hi']
        exact twoCore_cyclic_anchor ρ s start i hstart hi' reverse
      have hisometry : ∀ p q, length (vsub (T p) (T q)) = length (vsub p q) :=
        cyclicFrame_preserves_length s.B start hstart reverse a
      have hpos : 0 < row.key.boundary := by
        rw [hB]
        rcases s.counts with h | h <;> omega
      have hclose : u row.key.boundary = u 0+1 := by rw [hB,hlast,hfirst]; norm_num
      apply False.elim
      apply fanCycle_actual_excludes ρ s row.key cycle fanSourceNode T u hc hsource
        hisometry hanchor
      · intro i hi
        exact (hbox i (by simpa [hB] using hi)).1
      · intro i hi
        exact (hbox i (by simpa [hB] using hi)).2
      · intro i j hi hj hij
        exact horder i j (by simpa [hB] using hi) (by simpa [hB] using hj) hij
      · exact hpos
      · exact hclose
      · intro i hi
        exact hlinear i (by simpa [hB] using hi)
  | model m =>
      have hm : fanMapCheck row.key m = true := by simpa [fanRowCheck,hw] using hcheck
      have hi : m.caseIndex < 176 := by
        by_contra hn
        simp [fanMapCheck,hn] at hm
      have htarget := fanRodMap_of_row row m hrow hw
      simp only [fanRodMapCheck, Bool.and_eq_true, decide_eq_true_eq] at htarget
      have hactual := actual34_of_retained_fan_target ⟨m.caseIndex,hi⟩
        htarget.1.1.1 (hretained row hrow rfl m hw)
      obtain ⟨u,z,hcase⟩ := fan_actual_case_from_source_boundary ρ s row m hi
        hrow hw hactual hB fanSourceNode start hstart reverse hsourceAnchor hsource
      exact ⟨⟨m.caseIndex,hi⟩,u,z,hactual,hcase⟩

end
end DiskCovering.N16.Classification
