module

public import DiskCovering.N27.Lower.B14.Classification.B14ActualSupport
public import DiskCovering.N27.Lower.B14.Residual.B14SupportTransport
public import DiskCovering.Geometry.Rod.ActualVoronoiRods
public import DiskCovering.N27.Lower.Residual.PhysicalPositions

@[expose] public section

/-!
Realize every rod of the actual B14 nine-shell graph using one physical
center map, the original boundary anchors and the original Voronoi face
witnesses. The finite transport then sends the entire realization to one
of the fourteen source geometries.
-/
namespace DiskCovering.N27.Classification.NineShellLabels
open UnitDiskVoronoi
open DiskCovering.N27.Residual
open DiskCovering.N27.Residual.B14SupportCensus
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

def ownerNext (i : Fin 14) : Fin 14 := ⟨(i.val+1)%14, Nat.mod_lt _ (by decide)⟩

theorem ownerNext_eq_add (i : Fin 14) : ownerNext i = i + 1 := by
  fin_cases i <;> rfl

theorem ownerIndex_next (hB : C.owners.card = 14) (i : Fin 14) :
    C.ownerCycle.next (ownerIndex C hB i) = ownerIndex C hB (ownerNext i) := by
  apply Fin.ext
  simp [RadialBoundaryCycle.BoundaryCycle.next, ownerIndex, ownerNext, ownerCount C hB]

theorem anchor_rods (hB : C.owners.card = 14) (i : Fin 14) :
    sqDist (C.ownerCycle.switch (ownerIndex C hB i))
        (C.centers (C.ownerCycle.owner (ownerIndex C hB i))) ≤ C.coveringRadius^2 ∧
    sqDist (C.ownerCycle.switch (ownerIndex C hB i))
        (C.centers (C.ownerCycle.owner (ownerIndex C hB (i+1)))) ≤ C.coveringRadius^2 := by
  simpa only [ownerIndex_next, ownerNext_eq_add] using
    C.ownerCycle.switch_rods C.covers_actual (ownerIndex C hB i)

private theorem finite_mod {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (⟨i.val % m, Nat.mod_lt _ hm⟩ : Fin m) = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem graph_corner (u : Fin 9 → Fin 14) (j : Fin 9) (k : Fin 3) :
    B14SupportGraph.corner u j k = corner u j k := by
  have hn : shellNext j = next j := by fin_cases j <;> rfl
  fin_cases k <;>
    simp [B14SupportGraph.corner, B14SupportGraph.ownerLabel, B14SupportGraph.shellLabel,
      corner, ownerLabel, shellLabel, hn]

def placement (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9) :
    Placement C.siteCount where
  centerMap := fun i => center C hB hk ⟨i%23, Nat.mod_lt _ (by decide)⟩
  anchors := fun i => C.ownerCycle.switch
    (ownerIndex C hB ⟨i%14, Nat.mod_lt _ (by decide)⟩)
  faceWitness := fun i => C.faceWitness (face C hk ⟨i%9, Nat.mod_lt _ (by decide)⟩)

theorem placement_full (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9) :
    (placement C hB hk).FullPremises (B14SupportGraph.geometry (support C hB hk))
      C.centers C.coveringRadius := by
  intro e
  let j : Fin 55 := ⟨e.val, by simpa only [B14SupportGraph.rods_length] using e.isLt⟩
  have hj : B14SupportGraph.rod (support C hB hk) j = e := by apply Fin.ext; rfl
  rw [← hj]
  rcases B14SupportGraph.rod_exhaustive j with ⟨f,k,h⟩ | ⟨i,k,h⟩
  · rw [h]
    have hf : (⟨f.val % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = f :=
      finite_mod (by decide) f
    have hc : (⟨(corner (support C hB hk) f k).val % 23,
        Nat.mod_lt _ (by decide)⟩ : Fin 23) = corner (support C hB hk) f k :=
      finite_mod (by decide) _
    simpa only [Geometry.endpoints, B14SupportGraph.faceRod_get, Placement.position_roles,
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
      simpa only [Geometry.endpoints, B14SupportGraph.anchorRod_zero_get, Placement.position_roles,
        placement, hi, B14SupportGraph.ownerLabel, hc, center, Fin.addCases_left] using
        (anchor_rods C hB i).1
    · have hi : (⟨i.val % 14, Nat.mod_lt _ (by decide)⟩ : Fin 14) = i :=
        finite_mod (by decide) i
      have hc : (⟨(Fin.castAdd 9 (i+1)).val % 23,
          Nat.mod_lt _ (by decide)⟩ : Fin 23) = Fin.castAdd 9 (i+1) :=
        finite_mod (by decide) _
      simpa only [Geometry.endpoints, B14SupportGraph.anchorRod_one_get, Placement.position_roles,
        placement, hi, B14SupportGraph.ownerLabel, hc, center, Fin.addCases_left] using
        (anchor_rods C hB i).2

/-- The original source graph receives every real rod through one common
transport. No energy or angle-domain exclusion is asserted here. -/
theorem represented_actual_network (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) :
    ∃ source : Fin 14,
      ∃ m : FullTransport (B14SupportGraph.geometry (representatives source))
          (B14SupportGraph.geometry (support C hB hk)),
        m.check = true ∧ (m.placement (placement C hB hk)).FullPremises
          (B14SupportGraph.geometry (representatives source)) C.centers C.coveringRadius := by
  obtain ⟨hr, _, _⟩ := actual_classification C hB hk
  obtain ⟨source, m, hm⟩ := B14SupportGraph.represented_transport hr
  exact ⟨source, m, hm, m.full hm _ _ _ (placement_full C hB hk)⟩

end
end DiskCovering.N27.Classification.NineShellLabels
