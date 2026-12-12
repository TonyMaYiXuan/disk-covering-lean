module

public import DiskCovering.N24.Lower.B15.Radial.SevenSeparation
public import DiskCovering.N24.Lower.B15.Radial.SevenTopology

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary Geometry.Basic.SignedAngle
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {root : InteriorVertex D.center} (P : Data D.center (originalBlock root))

/-- The labels, the two interior faces, and the fourteen exterior rods are
taken from one cyclic listing of one original Voronoi patch. -/
structure SevenRods where
  rim : Fin 7 ≃ Fin P.size
  step : ∀ i, rim (finRotate 7 i)=finRotate P.size (rim i)
  owner : Fin D.m
  deep : owner∈deepSites D.center
  outer : ∀ i, sqDist (witness D P (rim i)) (shell D P (rim i))≤D.rho^2 ∧
    sqDist (witness D P (rim i)) (shell D P (rim (finRotate 7 i)))≤D.rho^2
  inner : ∀ i ∈ ({6,2} : Finset (Fin 7)),
    sqDist (P.insideFace (rim i)).witness (D.center owner)≤D.rho^2 ∧
    sqDist (P.insideFace (rim i)).witness (shell D P (rim i))≤D.rho^2 ∧
    sqDist (P.insideFace (rim i)).witness (shell D P (rim (finRotate 7 i)))≤D.rho^2

/-- The left and right triple witnesses are the inside faces at the actual
relabelled edges 6 and 2. Their common endpoint is the same deep site. -/
theorem seven_rods (h7 : P.size=7) (hu : D.rho≤comparisonRadius)
    (hroot : root.val ∉ shellSites D.center) (hd : deepSites D.center⊆originalBlock root)
    (hsize : (∃ v,deepSites D.center={v}) ∨ (originalBlock root).card=9)
    (hrad : ∀ i,3*D.rho/2≤length (shell D P i))
    (hgap : ∀ i,92/125≤value (shell D P i) (shell D P (finRotate P.size i))) :
    Nonempty (SevenRods D P) := by
  have short {i j : Fin P.size} := seven_chordless D P h7 hu hd hrad hgap (i := i) (j := j)
  have run : ∃ z∈deepSites D.center, ∃ start : Fin 7, ∀ k : Fin 7, k.val<4 →
      z∈(P.insideFace (Fin.cast h7.symm (start+k))).val := by
    rcases hsize with ⟨v,hv⟩|h9
    · exact SevenTopology.four_at_one P D.normalizedCover short h7 hv
    · exact SevenTopology.four_at_two P D.normalizedCover short hroot hd h9 h7
  obtain ⟨z,hz,s,run⟩ := run
  let rim := (Equiv.addLeft (s+1)).trans (finCongr h7.symm)
  have cast_step {k m : ℕ} (e : k=m) (i : Fin k) :
      Fin.cast e (finRotate k i)=finRotate m (Fin.cast e i) := by subst m; rfl
  have add_step : ∀ s i : Fin 7, s+1+finRotate 7 i=finRotate 7 (s+1+i) := by decide +kernel
  have step (i) : rim (finRotate 7 i)=finRotate P.size (rim i) := by
    change Fin.cast h7.symm (s+1+finRotate 7 i)=finRotate P.size (Fin.cast h7.symm (s+1+i))
    rw [add_step,cast_step]
  refine ⟨⟨rim,step,z,hz,?_,?_⟩⟩
  · intro i
    rw [step]
    exact ⟨(outside_rods D P _).1,(outside_rods D P _).2.1⟩
  · intro i hi
    have shift : ∀ s : Fin 7, s+1+6=s+0 ∧ s+1+2=s+3 := by decide +kernel
    have mem : z∈(P.insideFace (rim i)).val := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · change z∈(P.insideFace (Fin.cast h7.symm (s+1+6))).val
        rw [(shift s).1]
        exact run 0 (by decide)
      · change z∈(P.insideFace (Fin.cast h7.symm (s+1+2))).val
        rw [(shift s).2]
        exact run 3 (by decide)
    have rod (v) (hv : v∈(P.insideFace (rim i)).val) :=
      cell_distance_le D.covering ((P.insideFace (rim i)).witness_mem D.normalizedCover.no_three_collinear v hv)
    obtain ⟨_,_,hl,hr,_,_,_,_⟩ := Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover _ (P.inside_edge (rim i))
    rw [step]
    exact ⟨rod _ mem,rod _ hl,rod _ hr⟩

end
end DiskCovering.N24.Lower.B15.Radial
