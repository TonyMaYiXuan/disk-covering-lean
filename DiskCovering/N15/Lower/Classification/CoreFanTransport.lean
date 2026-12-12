module

public import DiskCovering.N15.Lower.Classification.InnerFan
public import DiskCovering.N15.Lower.Classification.InnerCycle
public import DiskCovering.N15.Lower.Classification.Annulus

@[expose] public section

/-!
The complete actual III family and the core part of the census face table
use the same finite fan. The first part identifies all actual III faces on
the original Hamiltonian inner cycle. The second part transports the
literal census `coreFaces` through any supplied label function, including
the consistently reversed inner word.

The actual pivot is retained explicitly. An annular normalization must
make its first inner letter equal to this pivot before using the final
transport theorem.
-/

namespace DiskCovering.N15.Lower.Classification
open Geometry.Basic (length)

open scoped BigOperators
open Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

namespace ActualBoundaryData
open Geometry.Basic (length)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

variable {D}

theorem HamiltonianInnerRing.fanSites_eq_annulus {k : ℕ}
    (R : D.HamiltonianInnerRing k) (pivot : Fin k) :
    R.fanSites pivot =
      (DiskCovering.N15.Lower.Classification.Annulus.fanFrom pivot).image (fun S => S.image R.vertex) := by
  classical
  simp only [HamiltonianInnerRing.fanSites,DiskCovering.N15.Lower.Classification.Annulus.fanFrom,
    DiskCovering.N15.Lower.Classification.InnerFanFinite.fanVertices,Finset.image_image,Function.comp_def]

/-- Every actual III face, in its original site labels, belongs to one
complete fan on the supplied Hamiltonian inner ring. -/
theorem HamiltonianInnerRing.complete_fan {k : ℕ}
    (R : D.HamiltonianInnerRing k) (hk : k = 4 ∨ k = 5) :
    ∃ pivot : Fin k,D.innerFaceSites =
      (DiskCovering.N15.Lower.Classification.Annulus.fanFrom pivot).image (fun S => S.image R.vertex) := by
  rcases hk with rfl | rfl
  · obtain ⟨pivot,hfamily,_hcard⟩ := D.actual_innerFaces_four_fan R
    exact ⟨pivot,hfamily.trans (R.fanSites_eq_annulus pivot)⟩
  · obtain ⟨pivot,hfamily,_hcard⟩ := D.actual_innerFaces_five_fan R
    exact ⟨pivot,hfamily.trans (R.fanSites_eq_annulus pivot)⟩

variable (D)

/-- The fan uses the very same cycle selected by the signed angular and
capacity argument. It neither selects a second cycle nor drops III faces.
-/
theorem actual_innerFaces_fan_on_cycle (c : SimpleCycle D.reducedInnerEdges)
    (hkI : c.length = D.innerCount) (hk45 : c.length = 4 ∨ c.length = 5) :
    ∃ pivot : Fin c.length,D.innerFaceSites =
      (DiskCovering.N15.Lower.Classification.Annulus.fanFrom pivot).image (fun S => S.image c.vertex) :=
  (HamiltonianInnerRing.ofCycle D c hkI).complete_fan hk45

end ActualBoundaryData

namespace CoreFanTransport

def coreIndexSets (B : ℕ) : Finset (Finset ℕ) :=
  ((DiskCovering.N15.Lower.Classification.Census.coreFaces B).map DiskCovering.N15.Lower.Classification.Face.vertexSet).toFinset

private theorem core_ten : coreIndexSets 10 =
    (DiskCovering.N15.Lower.Classification.Annulus.fanFrom (0 : Fin 5)).image
      (fun S => S.image (fun i : Fin 5 => 10+i.val)) := by
  decide +kernel

private theorem core_eleven : coreIndexSets 11 =
    (DiskCovering.N15.Lower.Classification.Annulus.fanFrom (0 : Fin 4)).image
      (fun S => S.image (fun i : Fin 4 => 11+i.val)) := by
  decide +kernel

/-- The literal two or three core triples of the census are precisely the
standard fan at inner label zero, with the actual boundary offset B. -/
theorem coreFaces_index_sets (B : ℕ) (hB : B = 10 ∨ B = 11)
    (h0 : 0 < 15-B) :
    coreIndexSets B =
      (DiskCovering.N15.Lower.Classification.Annulus.fanFrom (⟨0,h0⟩ : Fin (15-B))).image
        (fun S => S.image (fun i : Fin (15-B) => B+i.val)) := by
  rcases hB with rfl | rfl
  · exact core_ten
  · exact core_eleven

theorem core_cardinality (B : ℕ) (hB : B = 10 ∨ B = 11) :
    15-B = 4 ∨ 15-B = 5 := by
  rcases hB with rfl | rfl <;> norm_num

/-- Only the inner label values are needed to transport the core table.
The values of `labels` at the outer vertices or outside the fifteen-site
range are immaterial to these literal III faces. -/
theorem coreFaces_map {α : Type*} [DecidableEq α]
    (B : ℕ) (hB : B = 10 ∨ B = 11) (h0 : 0 < 15-B)
    (v : Fin (15-B) → α) (labels : ℕ → α)
    (hlabels : ∀ i : Fin (15-B),labels (B+i.val) = v i) :
    (((DiskCovering.N15.Lower.Classification.Census.coreFaces B).map (fun f => f.vertexSet.image labels)).toFinset) =
      (DiskCovering.N15.Lower.Classification.Annulus.fanFrom (⟨0,h0⟩ : Fin (15-B))).image (fun S => S.image v) := by
  have hmap :
      (((DiskCovering.N15.Lower.Classification.Census.coreFaces B).map (fun f => f.vertexSet.image labels)).toFinset) =
        (coreIndexSets B).image (fun S => S.image labels) := by
    ext F
    simp only [coreIndexSets,List.mem_toFinset,List.mem_map,Finset.mem_image]
    constructor
    · rintro ⟨f,hf,hfF⟩
      exact ⟨f.vertexSet,⟨f,hf,rfl⟩,hfF⟩
    · rintro ⟨S,⟨f,hf,hfS⟩,hSF⟩
      exact ⟨f,hf,by rw [hfS]; exact hSF⟩
  rw [hmap,coreFaces_index_sets B hB h0,Finset.image_image]
  apply Finset.image_congr
  intro S _
  change (S.image (fun i => B+i.val)).image labels = S.image v
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i _
  exact hlabels i

/-- Compose the full census core table with the actual inner word. Both
possible directions preserve the full fan, and its pivot is exactly the
first actual inner letter. -/
theorem coreFaces_map_cycleWord {α : Type*} [DecidableEq α]
    (B : ℕ) (hB : B = 10 ∨ B = 11) (h0 : 0 < 15-B)
    (v : Fin (15-B) → α) (w : Fin (15-B) → Fin (15-B))
    (hw : DiskCovering.N15.Lower.Classification.Annulus.CycleWord w) (labels : ℕ → α)
    (hlabels : ∀ i : Fin (15-B),labels (B+i.val) = v (w i)) :
    (((DiskCovering.N15.Lower.Classification.Census.coreFaces B).map (fun f => f.vertexSet.image labels)).toFinset) =
      (DiskCovering.N15.Lower.Classification.Annulus.fanFrom (w ⟨0,h0⟩)).image (fun S => S.image v) := by
  calc
    _ = (DiskCovering.N15.Lower.Classification.Annulus.fanFrom (⟨0,h0⟩ : Fin (15-B))).image
        (fun S => S.image (fun i => v (w i))) :=
      coreFaces_map B hB h0 (fun i => v (w i)) labels hlabels
    _ = (DiskCovering.N15.Lower.Classification.Annulus.mappedFan w ⟨0,h0⟩).image (fun S => S.image v) := by
      simp only [DiskCovering.N15.Lower.Classification.Annulus.mappedFan,Finset.image_image,Function.comp_def]
    _ = (DiskCovering.N15.Lower.Classification.Annulus.fanFrom (w ⟨0,h0⟩)).image (fun S => S.image v) := by
      rw [DiskCovering.N15.Lower.Classification.Annulus.cycleWord_fan (core_cardinality B hB) w hw]

/-- A normalized word whose first letter is the selected actual III pivot
transports the entire standard core table to that selected actual fan. -/
theorem coreFaces_map_at_pivot {α : Type*} [DecidableEq α]
    (B : ℕ) (hB : B = 10 ∨ B = 11) (h0 : 0 < 15-B)
    (v : Fin (15-B) → α) (w : Fin (15-B) → Fin (15-B))
    (hw : DiskCovering.N15.Lower.Classification.Annulus.CycleWord w) (pivot : Fin (15-B)) (hp : w ⟨0,h0⟩ = pivot)
    (labels : ℕ → α)
    (hlabels : ∀ i : Fin (15-B),labels (B+i.val) = v (w i)) :
    (((DiskCovering.N15.Lower.Classification.Census.coreFaces B).map (fun f => f.vertexSet.image labels)).toFinset) =
      (DiskCovering.N15.Lower.Classification.Annulus.fanFrom pivot).image (fun S => S.image v) := by
  simpa only [hp] using coreFaces_map_cycleWord B hB h0 v w hw labels hlabels

end CoreFanTransport

end
end DiskCovering.N15.Lower.Classification
