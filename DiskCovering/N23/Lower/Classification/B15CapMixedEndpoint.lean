module

public import DiskCovering.N23.Lower.Classification.B15CapEndpointGeometry
public import DiskCovering.N23.Lower.Classification.R1CapMixedEndpoint

@[expose] public section

/-! A genuine ordinary packet and a genuine NN packet at the endpoints
of an original B15 cap use their own full footprints and their original
one and two phases.  The combined rational upper bound is the sum of
the two already certified strong endpoint bounds at the existing anchor.
No new prices or point certificates are introduced.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem short_ear_base_adjacent (hB : D.B=15) {a : Fin D.B}
    (ha : a∈D.shortEarStarts) :
    VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (advance a 2)) := by
  obtain ⟨F,hF⟩:=D.short_ear_vertices ha
  have hne:=(DiskCovering.N23.Lower.Classification.B15LongCaps.middle_distinct_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a).1
  apply D.face_adjacent_members F (D.owner_injective.ne hne)
  · rw [hF]
    simp
  · rw [hF]
    simp

namespace OriginEarStar
open DiskCovering.N23.Lower.Geometry.CapEndpointStrongPriceInput
variable (S : OriginStar D)

theorem normal_endpoint_strong_upper (f : NormalFace D S) :
    edgeTurn D S f.val-(23/100 : ℝ)*edgePhase D S f.val+
      D.ownerEndpointAllowance (D.supportOwner (normalIndex D S f.val f.property))≤
        (DiskCovering.N23.Lower.Geometry.CapEndpointStrongPriceCertificate.normalUpper : ℝ) := by
  have ht:=edgeTurn_le_edgeView D S f.val
  have hn:=normal_full_footprint_capacity D S f
  have hp:=ordinary_endpoint_bound
    (D.ownerFootprint_physical (D.supportOwner (normalIndex D S f.val f.property)))
    (edgePhase_mem D S f.val)
  dsimp only [ownerEndpointAllowance,ownerFootprint,
    DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.endpointAllowance] at hn hp ⊢
  linarith only [ht,hn,hp]

theorem pair_endpoint_strong_upper (P : NormalPair D S) :
    edgeTurn D S P.left.val+edgeTurn D S P.right.val-
      (23/100 : ℝ)*(edgePhase D S P.left.val+edgePhase D S P.right.val)+
      D.ownerEndpointAllowance P.owner≤
        (DiskCovering.N23.Lower.Geometry.CapEndpointStrongPriceCertificate.repeatedUpper : ℝ) := by
  have hp:=P.full_footprint_net_bound (show (0 : ℝ)≤23/100 by norm_num)
  have he:=repeated_endpoint_bound (D.ownerFootprint_physical P.owner) P.delta_mem
  dsimp only [ownerEndpointAllowance,ownerFootprint,
    DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.endpointAllowance] at hp he ⊢
  linarith only [hp,he]

/-- Either ordering of the physical endpoint owners is allowed.  The
NN path keeps its actual orientation and deducts both original phases. -/
theorem normal_pair_owner_block_net (hB : D.B=15)
    (a : Fin D.B) (n : ℕ) (hn : n=3 ∨ n=4)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a)
      (D.boundary.owner (advance a (n-1))))
    (f : NormalFace D S) (P : NormalPair D S)
    (howners :
      (D.supportOwner (normalIndex D S f.val f.property)=a ∧ P.owner=advance a (n-1)) ∨
      (D.supportOwner (normalIndex D S f.val f.property)=advance a (n-1) ∧ P.owner=a)) :
    edgeTurn D S f.val+edgeTurn D S P.left.val+edgeTurn D S P.right.val-
      (23/100 : ℝ)*(edgePhase D S f.val+edgePhase D S P.left.val+
        edgePhase D S P.right.val)+(∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a n,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤543863/1500000 := by
  have hN:=normal_endpoint_strong_upper D S f
  have hH:=pair_endpoint_strong_upper D S P
  have hcap : (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a n,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤
      D.ownerEndpointAllowance (D.supportOwner (normalIndex D S f.val f.property))+
        D.ownerEndpointAllowance P.owner := by
    rcases howners with ⟨hf,hp⟩ | ⟨hf,hp⟩
    · rw [hf,hp]
      exact D.b15_owner_block_endpoint_allowance hB a n hn hadj
    · rw [hf,hp,add_comm]
      exact D.b15_owner_block_endpoint_allowance hB a n hn hadj
  have hsum : (DiskCovering.N23.Lower.Geometry.CapEndpointStrongPriceCertificate.normalUpper : ℝ)+
      (DiskCovering.N23.Lower.Geometry.CapEndpointStrongPriceCertificate.repeatedUpper : ℝ)=543863/1500000 := by
    norm_num [DiskCovering.N23.Lower.Geometry.CapEndpointStrongPriceCertificate.normalUpper,
      DiskCovering.N23.Lower.Geometry.CapEndpointStrongPriceCertificate.repeatedUpper,DiskCovering.N23.Lower.Geometry.CapEndpointStrongPriceCertificate.pointUpper,
      DiskCovering.N23.Lower.Geometry.CapEndpointStrongPriceCertificate.slopeBound]
  linarith only [hN,hH,hcap,hsum]

/-- The ordinary-ordinary short-cap specialization retains all three
original arcs and consumes the actual cap-base adjacency internally. -/
theorem two_normal_short_cap_net (hB : D.B=15) {a : Fin D.B}
    (ha : a∈D.shortEarStarts) (f g : NormalFace D S)
    (hf : D.supportOwner (normalIndex D S f.val f.property)=a)
    (hg : D.supportOwner (normalIndex D S g.val g.property)=advance a 2) :
    edgeTurn D S f.val+edgeTurn D S g.val-
      (23/100 : ℝ)*(edgePhase D S f.val+edgePhase D S g.val)+
      (∑ j∈DiskCovering.N23.Lower.Classification.B15ShortEars.window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)<1/3 := by
  simpa only [DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq] using
    two_normal_owner_block_net D S hB a 3 (Or.inl rfl)
      (D.short_ear_base_adjacent hB ha) f g hf hg

/-- A short window is a true original cap, not an independently chosen
three-owner group.  Its tip is still included in the arc sum. -/
theorem normal_pair_short_cap_net (hB : D.B=15) {a : Fin D.B}
    (ha : a∈D.shortEarStarts) (f : NormalFace D S) (P : NormalPair D S)
    (howners :
      (D.supportOwner (normalIndex D S f.val f.property)=a ∧ P.owner=advance a 2) ∨
      (D.supportOwner (normalIndex D S f.val f.property)=advance a 2 ∧ P.owner=a)) :
    edgeTurn D S f.val+edgeTurn D S P.left.val+edgeTurn D S P.right.val-
      (23/100 : ℝ)*(edgePhase D S f.val+edgePhase D S P.left.val+
        edgePhase D S P.right.val)+(∑ j∈DiskCovering.N23.Lower.Classification.B15ShortEars.window a,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤543863/1500000 := by
  simpa only [DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq] using
    normal_pair_owner_block_net D S hB a 3 (Or.inl rfl)
      (D.short_ear_base_adjacent hB ha) f P howners

theorem normal_pair_long_cap_net (hB : D.B=15) {a : Fin D.B} (C : D.LongCap a)
    (f : NormalFace D S) (P : NormalPair D S)
    (howners :
      (D.supportOwner (normalIndex D S f.val f.property)=a ∧ P.owner=advance a 3) ∨
      (D.supportOwner (normalIndex D S f.val f.property)=advance a 3 ∧ P.owner=a)) :
    edgeTurn D S f.val+edgeTurn D S P.left.val+edgeTurn D S P.right.val-
      (23/100 : ℝ)*(edgePhase D S f.val+edgePhase D S P.left.val+
        edgePhase D S P.right.val)+(∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤543863/1500000 := by
  apply normal_pair_owner_block_net D S hB a 4 (Or.inr rfl) _ f P howners
  exact (D.mem_longChordStarts a).mp (D.long_shape_chord hB C.outer (C.face_indices 1))

end OriginEarStar
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
