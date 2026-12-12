module

public import DiskCovering.N27.Lower.B14.K9.ActualSupport
public import DiskCovering.N27.Lower.B14.Elimination.SupportTransport
public import DiskCovering.Geometry.Rod.ActualVoronoiRods
public import DiskCovering.N27.Lower.Residual.PhysicalPositions
public import DiskCovering.N27.Lower.B14.Elimination.SupportAngle
public import DiskCovering.N27.Lower.B14.Elimination.AllSources
public import DiskCovering.N27.Lower.Classification.ClassifiedLower
public import DiskCovering.Proof.RepresentativeTransport

@[expose] public section

section
/-!
Realize every rod of the actual B14 nine-shell graph using one physical
center map, the original boundary anchors and the original Voronoi face
witnesses. The finite transport then sends the entire realization to one
of the fourteen source geometries.
-/
namespace DiskCovering.N27.Lower.B14.K9.Classification.NineShellLabels
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N27.Lower.Residual
open Elimination.Residual.B14SupportCensus
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

def ownerNext (i : Fin 14) : Fin 14 := ⟨(i.val+1)%14, Nat.mod_lt _ (by decide)⟩

theorem ownerNext_eq_add (i : Fin 14) : ownerNext i = i + 1 := by
  fin_cases i <;> rfl

theorem ownerIndex_next (hB : C.owners.card = 14) (i : Fin 14) :
    C.ownerCycle.next (ownerIndex C hB i) = ownerIndex C hB (ownerNext i) := by
  apply Fin.ext
  simp [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, ownerIndex, ownerNext, ownerCount C hB]

theorem anchor_rods (hB : C.owners.card = 14) (i : Fin 14) :
    sqDist (C.ownerCycle.switch (ownerIndex C hB i))
        (C.centers (C.ownerCycle.owner (ownerIndex C hB i))) ≤ C.coveringRadius^2 ∧
    sqDist (C.ownerCycle.switch (ownerIndex C hB i))
        (C.centers (C.ownerCycle.owner (ownerIndex C hB (i+1)))) ≤ C.coveringRadius^2 := by
  simpa only [ownerIndex_next, ownerNext_eq_add] using
    (DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.ownerCycle) C.covers_actual (ownerIndex C hB i)

private theorem finite_mod {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (⟨i.val % m, Nat.mod_lt _ hm⟩ : Fin m) = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem graph_corner (u : Fin 9 → Fin 14) (j : Fin 9) (k : Fin 3) :
    Elimination.Residual.B14SupportGraph.corner u j k = corner u j k := by
  have hn : shellNext j = next j := by fin_cases j <;> rfl
  fin_cases k <;>
    simp [Elimination.Residual.B14SupportGraph.corner, Elimination.Residual.B14SupportGraph.ownerLabel, Elimination.Residual.B14SupportGraph.shellLabel,
      corner, ownerLabel, shellLabel, hn]

def placement (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9) :
    Placement C.siteCount where
  centerMap := fun i => center C hB hk ⟨i%23, Nat.mod_lt _ (by decide)⟩
  anchors := fun i => C.ownerCycle.switch
    (ownerIndex C hB ⟨i%14, Nat.mod_lt _ (by decide)⟩)
  faceWitness := fun i => C.faceWitness (face C hk ⟨i%9, Nat.mod_lt _ (by decide)⟩)

theorem placement_full (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9) :
    (placement C hB hk).FullPremises (Elimination.Residual.B14SupportGraph.geometry (support C hB hk))
      C.centers C.coveringRadius := by
  intro e
  let j : Fin 55 := ⟨e.val, by simpa only [Elimination.Residual.B14SupportGraph.rods_length] using e.isLt⟩
  have hj : Elimination.Residual.B14SupportGraph.rod (support C hB hk) j = e := by apply Fin.ext; rfl
  rw [← hj]
  rcases Elimination.Residual.B14SupportGraph.rod_exhaustive j with ⟨f,k,h⟩ | ⟨i,k,h⟩
  · rw [h]
    have hf : (⟨f.val % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = f :=
      finite_mod (by decide) f
    have hc : (⟨(corner (support C hB hk) f k).val % 23,
        Nat.mod_lt _ (by decide)⟩ : Fin 23) = corner (support C hB hk) f k :=
      finite_mod (by decide) _
    simpa only [Residual.Geometry.endpoints, Elimination.Residual.B14SupportGraph.faceRod_get, Residual.Placement.position_roles,
      placement, graph_corner, hf, hc] using
      C.faceWitness_rods (face C hk f) (face_binding C hB hk f k)
  · rw [h]
    have hkcase : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hkcase with rfl | rfl
    · have hi : (⟨i.val % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) = i :=
        finite_mod (by decide) i
      have hc : (⟨(Fin.castAdd 9 i).val % 23,
          Nat.mod_lt _ (by decide)⟩ : Fin 23) = Fin.castAdd 9 i :=
        finite_mod (by decide) _
      simpa only [Residual.Geometry.endpoints, Elimination.Residual.B14SupportGraph.anchorRod_zero_get, Residual.Placement.position_roles,
        placement, hi, Elimination.Residual.B14SupportGraph.ownerLabel, hc, center, Fin.addCases_left] using
        (anchor_rods C hB i).1
    · have hi : (⟨i.val % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) = i :=
        finite_mod (by decide) i
      have hc : (⟨(Fin.castAdd 9 (i+1)).val % 23,
          Nat.mod_lt _ (by decide)⟩ : Fin 23) = Fin.castAdd 9 (i+1) :=
        finite_mod (by decide) _
      simpa only [Residual.Geometry.endpoints, Elimination.Residual.B14SupportGraph.anchorRod_one_get, Residual.Placement.position_roles,
        placement, hi, Elimination.Residual.B14SupportGraph.ownerLabel, hc, center, Fin.addCases_left] using
        (anchor_rods C hB i).2

/-- The original source graph receives every real rod through one common
transport. No energy or angle-domain exclusion is asserted here. -/
theorem represented_actual_network (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) :
    ∃ source : Fin 14,
      ∃ m : FullTransport (Elimination.Residual.B14SupportGraph.geometry (representatives source))
          (Elimination.Residual.B14SupportGraph.geometry (support C hB hk)),
        m.check = true ∧ (m.placement (placement C hB hk)).FullPremises
          (Elimination.Residual.B14SupportGraph.geometry (representatives source)) C.centers C.coveringRadius := by
  obtain ⟨hr, _, _⟩ := actual_classification C hB hk
  obtain ⟨source, m, hm⟩ := Elimination.Residual.B14SupportGraph.represented_transport hr
  exact ⟨source, m, hm, m.full hm _ _ _ (placement_full C hB hk)⟩

end
end DiskCovering.N27.Lower.B14.K9.Classification.NineShellLabels
end

section
/-! The actual boundary anchors share one cyclic gap vector. It is this
same vector, with one rotation/reflection, that reaches the represented
B14 network and its continuous angle domain. -/
namespace DiskCovering.N27.Lower.B14.K9.Classification.NineShellLabels
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Residual
open Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

def angleCap : ℚ := 465791 / 1000000

theorem ownerNext_bijective : Function.Bijective ownerNext := by decide +kernel

def gaps (hB : C.owners.card = 14) (i : Fin 14) : ℝ :=
  C.responsibilityAngle (ownerIndex C hB (ownerNext i))

def turns (hB : C.owners.card = 14) (i : Fin 15) : ℝ :=
  C.ownerCycle.turns (Fin.cast (congrArg (fun n => n+1) (ownerCount C hB)).symm i)

theorem gaps_domain (hB : C.owners.card = 14) : Domain angleCap (gaps C hB) := by
  constructor
  · intro i
    refine ⟨(C.responsibilityAngle_pos _).le, ?_⟩
    have ht := C.ownerPhase_step_tight (ownerIndex C hB (ownerNext i))
    change _ ≤ (angleCap : ℝ)
    dsimp [DiskCovering.N27.Lower.Classification.ActualCompetitor.ownerPhase, DiskCovering.N27.Lower.Classification.ActualCompetitor.responsibilityAngle,
      DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc, angleCap, gaps] at ht ⊢
    norm_num at ⊢
    linarith
  · have hs1 := Equiv.sum_comp (Equiv.ofBijective ownerNext ownerNext_bijective)
        (fun i => C.responsibilityAngle (ownerIndex C hB i))
    have hs2 := Equiv.sum_comp (finCongr (ownerCount C hB).symm) C.responsibilityAngle
    calc
      (∑ i, gaps C hB i) = ∑ i, C.responsibilityAngle (ownerIndex C hB i) := hs1
      _ = ∑ i, C.responsibilityAngle i := by
        simpa only [ownerIndex, finCongr_apply] using hs2
      _ = 2*Real.pi := C.responsibilityAngle_sum

theorem gap_turns (hB : C.owners.card = 14) (i : Fin 14) :
    gaps C hB i = 2*Real.pi*(turns C hB (ownerNext i).succ-
      turns C hB (ownerNext i).castSucc) := by
  have hs : (ownerIndex C hB (ownerNext i)).succ =
      Fin.cast (congrArg (fun n => n+1) (ownerCount C hB)).symm (ownerNext i).succ := by
    apply Fin.ext
    simp [ownerIndex]
  have hc : (ownerIndex C hB (ownerNext i)).castSucc =
      Fin.cast (congrArg (fun n => n+1) (ownerCount C hB)).symm (ownerNext i).castSucc := by
    apply Fin.ext
    simp [ownerIndex]
  simp only [gaps, DiskCovering.N27.Lower.Classification.ActualCompetitor.responsibilityAngle,
    DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc, hs, hc, turns]
  ring

def anglePhase (hB : C.owners.card = 14) : ℝ := 2*Real.pi*turns C hB 1

theorem prefix_turns (hB : C.owners.card = 14) (i : Fin 14) :
    anglePrefix (gaps C hB) i =
      2*Real.pi*(turns C hB i.succ-turns C hB 1) := by
  have hgen : ∀ (m : ℕ) (hm : m < 14),
      anglePrefix (gaps C hB) ⟨m, hm⟩ =
        2*Real.pi*(turns C hB ⟨m+1, by omega⟩-turns C hB 1) := by
    intro m
    induction m with
    | zero =>
        intro hm
        have hz : anglePrefix (gaps C hB) ⟨0, hm⟩ = 0 := by
          change (∑ k : Fin 14, if 0 ≤ k.val ∧ k.val < 0 then gaps C hB k else 0) = 0
          simp
        rw [hz]
        simp
    | succ m ih =>
        intro hm
        have hstep : anglePrefix (gaps C hB) ⟨m+1, hm⟩ =
            anglePrefix (gaps C hB) ⟨m, by omega⟩ + gaps C hB ⟨m, by omega⟩ := by
          change (∑ k : Fin 14, if 0 ≤ k.val ∧ k.val < m+1 then gaps C hB k else 0) =
            (∑ k : Fin 14, if 0 ≤ k.val ∧ k.val < m then gaps C hB k else 0) + gaps C hB ⟨m, by omega⟩
          have hsplit :
              (fun k : Fin 14 => if 0 ≤ k.val ∧ k.val < m+1 then gaps C hB k else 0) =
                fun k : Fin 14 =>
                  (if 0 ≤ k.val ∧ k.val < m then gaps C hB k else 0) +
                    (if k = ⟨m, by omega⟩ then gaps C hB ⟨m, by omega⟩ else 0) := by
            funext k
            by_cases hk : k = ⟨m, by omega⟩
            · subst hk
              simp
            · have hne : k.val ≠ m := fun h => hk (Fin.ext h)
              by_cases hlt : k.val < m
              · have hlt1 : k.val < m + 1 := by omega
                simp [hlt, hlt1, hk]
              · have hlt1 : ¬(k.val < m + 1) := by omega
                simp [hlt, hlt1, hk]
          rw [hsplit, Finset.sum_add_distrib]
          simp
        rw [hstep, ih (by omega), gap_turns]
        have hnc : (ownerNext ⟨m, by omega⟩).castSucc = ⟨m+1, by omega⟩ := by
          apply Fin.ext; simp [ownerNext, Nat.mod_eq_of_lt (by omega : m+1 < 14)]
        have hns : (ownerNext ⟨m, by omega⟩).succ = ⟨m+2, by omega⟩ := by
          apply Fin.ext; simp [ownerNext, Nat.mod_eq_of_lt (by omega : m+1 < 14)]
        rw [hnc, hns]
        ring
  rcases i with ⟨m, hm⟩
  exact hgen m hm

theorem anchor_circle (hB : C.owners.card = 14) (i : Fin 14) :
    C.ownerCycle.switch (ownerIndex C hB i) =
      circle (anglePhase C hB + anglePrefix (gaps C hB) i) := by
  rw [prefix_turns]
  have he : anglePhase C hB + 2*Real.pi*(turns C hB i.succ-turns C hB 1) =
      2*Real.pi*turns C hB i.succ := by dsimp [anglePhase]; ring
  rw [he]
  change boundaryPoint (C.ownerCycle.turns (ownerIndex C hB i).succ) = _
  have hi : (ownerIndex C hB i).succ =
      Fin.cast (congrArg (fun n => n+1) (ownerCount C hB)).symm i.succ := by
    apply Fin.ext
    simp [ownerIndex]
  rw [hi]
  rfl

theorem placement_anchor_circle (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) (i : Fin 14) :
    (placement C hB hk).anchors i.val = circle (anglePhase C hB + anglePrefix (gaps C hB) i) := by
  have hi : (⟨i.val % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  simpa only [placement, hi] using anchor_circle C hB i

/-- A prescribed representative uses the original rods, closed angular
 domain and one physical reflection. -/
theorem source_realization (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9)
    (source base : Fin 14) (shift : Fin 9) (reverseShell reverseOwner : Bool)
    (he : support C hB hk =
      Elimination.Residual.B14SupportGraph.targetSupport source base shift reverseShell reverseOwner) :
    let m := Elimination.Residual.B14SupportGraph.transport source base shift reverseShell reverseOwner
    let d := Elimination.Residual.B14SupportGraph.angleData
      (Elimination.Residual.B14SupportGraph.targetAnchor source base shift reverseOwner 0) reverseOwner
    let p := (m.placement (placement C hB hk)).reflect reverseOwner
    m.check = true ∧ d.Valid ∧
    p.FullPremises (Elimination.Residual.B14SupportGraph.geometry (Elimination.Residual.B14SupportCensus.representatives source))
      (fun i => reflect reverseOwner (C.centers i)) C.coveringRadius ∧
    Domain angleCap (fun i => gaps C hB (d.gap i)) ∧
    ∀ i : Fin 14, p.anchors i.val =
      circle ((d.sign : ℝ)*(anglePhase C hB + anglePrefix (gaps C hB) d.base) +
        anglePrefix (fun j => gaps C hB (d.gap j)) i) := by
  let m := Elimination.Residual.B14SupportGraph.transport source base shift reverseShell reverseOwner
  let d := Elimination.Residual.B14SupportGraph.angleData
    (Elimination.Residual.B14SupportGraph.targetAnchor source base shift reverseOwner 0) reverseOwner
  have hm : m.check = true := Elimination.Residual.B14SupportGraph.transport_checks _ _ _ _ _
  have hd : d.Valid := Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound
    (Elimination.Residual.B14SupportGraph.angle_checks _ _)
  have hfull : (placement C hB hk).FullPremises
      (Elimination.Residual.B14SupportGraph.geometry
        (Elimination.Residual.B14SupportGraph.targetSupport source base shift reverseShell reverseOwner))
      C.centers C.coveringRadius := by
    rw [← he]
    exact placement_full C hB hk
  have hreal := Residual.Placement.reflect_full reverseOwner (m.placement (placement C hB hk))
    (Elimination.Residual.B14SupportGraph.geometry (Elimination.Residual.B14SupportCensus.representatives source))
    C.centers C.coveringRadius (m.full hm _ _ _ hfull)
  refine ⟨hm, hd, hreal, d.domain hd (gaps_domain C hB), ?_⟩
  intro i
  simpa only [Residual.Placement.reflect, Residual.FullTransport.placement] using
    Elimination.Residual.B14SupportGraph.transport_anchor_circle source base shift reverseShell reverseOwner
      (placement C hB hk) (gaps C hB) (gaps_domain C hB).2 (anglePhase C hB)
      (placement_anchor_circle C hB hk) i


/-- Every actual competitor enters one of the fourteen represented networks. -/
theorem actual_source_realization (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) :
    ∃ (source base : Fin 14) (shift : Fin 9) (reverseShell reverseOwner : Bool),
      let m := Elimination.Residual.B14SupportGraph.transport source base shift reverseShell reverseOwner
      let d := Elimination.Residual.B14SupportGraph.angleData
        (Elimination.Residual.B14SupportGraph.targetAnchor source base shift reverseOwner 0) reverseOwner
      let p := (m.placement (placement C hB hk)).reflect reverseOwner
      m.check = true ∧ d.Valid ∧
      p.FullPremises (Elimination.Residual.B14SupportGraph.geometry (Elimination.Residual.B14SupportCensus.representatives source))
        (fun i => reflect reverseOwner (C.centers i)) C.coveringRadius ∧
      Domain angleCap (fun i => gaps C hB (d.gap i)) ∧
      ∀ i : Fin 14, p.anchors i.val =
        circle ((d.sign : ℝ)*(anglePhase C hB + anglePrefix (gaps C hB) d.base) +
          anglePrefix (fun j => gaps C hB (d.gap j)) i) := by
  obtain ⟨hr, _, _⟩ := actual_classification C hB hk
  obtain ⟨base, source, shift, reverseShell, reverseOwner, he⟩ := hr
  exact ⟨source, base, shift, reverseShell, reverseOwner,
    source_realization C hB hk source base shift reverseShell reverseOwner he⟩

end
end DiskCovering.N27.Lower.B14.K9.Classification.NineShellLabels
end

section
/-! The fourteen checked network certificates exclude the actual B14
nine-shell branch, retaining the same real centers, anchors and faces. -/
namespace DiskCovering.N27.Lower.B14.K9.Classification.NineShellLabels
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.N27.Lower.Residual
open Energy.Graph.Exact.CyclicAngleTransport
noncomputable section

variable {R : ℝ}

/-- The physical and angular inputs of the certificate selected by the original source key. -/
structure SourceInput (C : ActualCompetitor R) (source : Fin 14) where
  reverseOwner : Bool
  placement : Placement C.siteCount
  gaps : Fin 14 → ℝ
  phase : ℝ
  rods : placement.FullPremises (Elimination.Residual.B14AllSources.source source).geometry
    (fun i => reflect reverseOwner (C.centers i)) C.coveringRadius
  domain : Residual.B14Angle.Domain gaps
  anchors : ∀ i : Fin 14, placement.anchors i.val =
    (Real.cos (phase + Residual.B14Angle.angles gaps i), Real.sin (phase + Residual.B14Angle.angles gaps i))

theorem actual_certificate_input (C : ActualCompetitor R) (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) : ∃ source, Nonempty (SourceInput C source) := by
  obtain ⟨source, base, shift, reverseShell, reverseOwner, hr⟩ :=
    actual_source_realization C hB hk
  let m := Elimination.Residual.B14SupportGraph.transport source base shift reverseShell reverseOwner
  let d := Elimination.Residual.B14SupportGraph.angleData
    (Elimination.Residual.B14SupportGraph.targetAnchor source base shift reverseOwner 0) reverseOwner
  let p := (m.placement (placement C hB hk)).reflect reverseOwner
  let c := fun i => reflect reverseOwner (C.centers i)
  let g := fun i => gaps C hB (d.gap i)
  let φ := (d.sign : ℝ)*(anglePhase C hB + anglePrefix (gaps C hB) d.base)
  obtain ⟨_, _, hrods, hdomain, hanchors⟩ := hr
  have hrods' : p.FullPremises (Elimination.Residual.B14AllSources.source source).geometry c C.coveringRadius := by
    rw [Elimination.Residual.B14AllSources.source_geometry]
    exact hrods
  have hdomain' : Residual.B14Angle.Domain g := by
    simpa only [Residual.B14Angle.Domain, Residual.B14Angle.cap, Domain, angleCap] using hdomain
  have hanchors' : ∀ i : Fin 14, p.anchors i.val =
      (Real.cos (φ+Residual.B14Angle.angles g i), Real.sin (φ+Residual.B14Angle.angles g i)) := by
    intro i
    simpa only [p, m, d, g, φ, circle, Residual.B14Angle.angles, anglePrefix] using hanchors i
  exact ⟨source, ⟨⟨reverseOwner, p, g, φ, hrods', hdomain', hanchors'⟩⟩⟩

theorem SourceInput.excluded {C : ActualCompetitor R} {source : Fin 14}
    (input : SourceInput C source) : False :=
  Elimination.Residual.B14Family.excluded (Elimination.Residual.B14AllSources.source source) (Elimination.Residual.B14AllSources.source_checked source)
    input.placement (fun i => reflect input.reverseOwner (C.centers i))
    C.radius_nonneg C.below_upper.le input.gaps input.domain input.phase input.anchors input.rods

theorem nine_shell_excluded (C : ActualCompetitor R) (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) : False := by
  obtain ⟨_, ⟨input⟩⟩ := actual_certificate_input C hB hk
  exact input.excluded

end
end DiskCovering.N27.Lower.B14.K9.Classification.NineShellLabels
end

section
/-! The classified B14 nine-shell branch uses the original fourteen representatives. -/
namespace DiskCovering.N27.Lower.B14.K9.Classification.B14NineExclusion
open DiskCovering.N27.Lower.Classification (ActualCompetitor ParentDomain otherParents)

open DiskCovering.N27.Lower.Classification.ClassifiedLower DiskCovering.N27.Lower.B14.K9.Classification.NineShellLabels

theorem excluded {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9) : False :=
  DiskCovering.N27.Lower.B14.K9.Classification.NineShellLabels.nine_shell_excluded C hB hk

/-- These are ten of the original 35 noncandidate/nonphase parents. -/
def parentSet : Finset ParentDomain :=
  otherParents.filter fun p => p.owners = 14 ∧ p.shell = 9

theorem parentSet_card : parentSet.card = 10 := by decide +kernel

theorem parentSet_subset : parentSet ⊆ otherParents := by
  intro p hp
  exact (Finset.mem_filter.mp hp).1

def nineShell (R : ℝ) : Proof.BranchRefutation.Domain Case (Model R) :=
  fun _ p _ => p.val.owners = 14 ∧ p.val.shell = 9

private abbrev Representative (R : ℝ) (source : Fin 14) (_ρ : ℝ) :=
  Σ C : ActualCompetitor R, SourceInput C source

private def certifiedDomain (R : ℝ) (source : Fin 14) (ρ : ℝ)
    (input : Representative R source ρ) : Prop :=
  input.1.coveringRadius = ρ

private theorem reaches (R : ℝ) :
    Proof.RepresentativeTransport.Reaches R (Realizes R) (nineShell R) (certifiedDomain R) := by
  intro ρ p C _ hreal hbranch
  have hB : C.owners.card = 14 := (congrArg DiskCovering.N27.Lower.Classification.ParentDomain.owners hreal.2).trans hbranch.1
  have hk : C.interfaceShell.card = 9 := (congrArg DiskCovering.N27.Lower.Classification.ParentDomain.shell hreal.2).trans hbranch.2
  obtain ⟨source, ⟨input⟩⟩ := actual_certificate_input C hB hk
  exact ⟨source, ⟨C, input⟩, hreal.1⟩

theorem classified_excluded (R : ℝ) :
    Proof.BranchRefutation.Excludes R (Realizes R) (nineShell R) :=
  Proof.RepresentativeTransport.excludes (reaches R) (fun _ _ input _ _ => input.2.excluded)

theorem parent_excluded (R : ℝ) (p : ParentDomain) (hp : p ∈ parentSet)
    (C : ActualCompetitor R) (hcounts : C.interfaceCounts = p) : False := by
  obtain ⟨hother, hbranch⟩ := Finset.mem_filter.mp hp
  have hparent := (Finset.mem_filter.mp hother).1
  exact classified_excluded R C.coveringRadius ⟨p, hparent⟩ C C.below_candidate
    ⟨rfl, hcounts⟩ hbranch

/-- No state is deleted from the original other-parent domain.  Its
remaining 25 records are precisely the complement of the ten just proved. -/
def remainingParents : Finset ParentDomain := otherParents \ parentSet

theorem remainingParents_card : remainingParents.card = 25 := by decide +kernel

theorem other_partition {p : ParentDomain} (hp : p ∈ otherParents) :
    p ∈ parentSet ∨ p ∈ remainingParents := by
  by_cases hb : p ∈ parentSet
  · exact Or.inl hb
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨hp,hb⟩)





end DiskCovering.N27.Lower.B14.K9.Classification.B14NineExclusion
end
