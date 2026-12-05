module

public import DiskCovering.N27.Lower.B14.Classification.B14ActualNetwork
public import DiskCovering.N27.Lower.B14.Residual.B14SupportAngle

@[expose] public section

/-! The actual boundary anchors share one cyclic gap vector. It is this
same vector, with one rotation/reflection, that reaches the represented
B14 network and its continuous angle domain. -/
namespace DiskCovering.N27.Classification.NineShellLabels
open UnitDiskVoronoi DiskCovering.N27.Residual
open DiskCovering.Exact.CyclicAngleTransport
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
    dsimp [ActualCompetitor.ownerPhase, ActualCompetitor.responsibilityAngle,
      RadialBoundaryCycle.BoundaryCycle.halfArc, angleCap, gaps] at ht ⊢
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
  simp only [gaps, ActualCompetitor.responsibilityAngle,
    RadialBoundaryCycle.BoundaryCycle.halfArc, hs, hc, turns]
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
      B14SupportGraph.targetSupport source base shift reverseShell reverseOwner) :
    let m := B14SupportGraph.transport source base shift reverseShell reverseOwner
    let d := B14SupportGraph.angleData
      (B14SupportGraph.targetAnchor source base shift reverseOwner 0) reverseOwner
    let p := (m.placement (placement C hB hk)).reflect reverseOwner
    m.check = true ∧ d.Valid ∧
    p.FullPremises (B14SupportGraph.geometry (B14SupportCensus.representatives source))
      (fun i => reflect reverseOwner (C.centers i)) C.coveringRadius ∧
    Domain angleCap (fun i => gaps C hB (d.gap i)) ∧
    ∀ i : Fin 14, p.anchors i.val =
      circle ((d.sign : ℝ)*(anglePhase C hB + anglePrefix (gaps C hB) d.base) +
        anglePrefix (fun j => gaps C hB (d.gap j)) i) := by
  let m := B14SupportGraph.transport source base shift reverseShell reverseOwner
  let d := B14SupportGraph.angleData
    (B14SupportGraph.targetAnchor source base shift reverseOwner 0) reverseOwner
  have hm : m.check = true := B14SupportGraph.transport_checks _ _ _ _ _
  have hd : d.Valid := Exact.CyclicAngleTransport.Data.check_sound
    (B14SupportGraph.angle_checks _ _)
  have hfull : (placement C hB hk).FullPremises
      (B14SupportGraph.geometry
        (B14SupportGraph.targetSupport source base shift reverseShell reverseOwner))
      C.centers C.coveringRadius := by
    rw [← he]
    exact placement_full C hB hk
  have hreal := Placement.reflect_full reverseOwner (m.placement (placement C hB hk))
    (B14SupportGraph.geometry (B14SupportCensus.representatives source))
    C.centers C.coveringRadius (m.full hm _ _ _ hfull)
  refine ⟨hm, hd, hreal, d.domain hd (gaps_domain C hB), ?_⟩
  intro i
  simpa only [Placement.reflect, FullTransport.placement] using
    B14SupportGraph.transport_anchor_circle source base shift reverseShell reverseOwner
      (placement C hB hk) (gaps C hB) (gaps_domain C hB).2 (anglePhase C hB)
      (placement_anchor_circle C hB hk) i


/-- Every actual competitor enters one of the fourteen represented networks. -/
theorem actual_source_realization (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) :
    ∃ (source base : Fin 14) (shift : Fin 9) (reverseShell reverseOwner : Bool),
      let m := B14SupportGraph.transport source base shift reverseShell reverseOwner
      let d := B14SupportGraph.angleData
        (B14SupportGraph.targetAnchor source base shift reverseOwner 0) reverseOwner
      let p := (m.placement (placement C hB hk)).reflect reverseOwner
      m.check = true ∧ d.Valid ∧
      p.FullPremises (B14SupportGraph.geometry (B14SupportCensus.representatives source))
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
end DiskCovering.N27.Classification.NineShellLabels
