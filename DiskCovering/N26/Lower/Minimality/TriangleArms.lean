module

public import DiskCovering.N26.Lower.Minimality.Leaf

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.LocalStars
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality.AttachmentGraph DiskCovering.N26.Lower.Minimality.FoldChart DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R)

theorem TrueFace.unique {a b x y : Fin D.m} (h : TrueFace D a b x) (k : TrueFace D a b y) : x=y := by
  obtain ⟨f,ff,ef⟩ := h
  obtain ⟨g,gg,eg⟩ := k
  obtain ⟨v,hv,_,_,_,bv,av,_⟩ := directed_edge_owners D.normalizedCover f ef
  have same := directed_edge_unique D.normalizedCover f g (a,b) ef eg
  have hvg := same ▸ hv
  have vx : v=x := by simpa only [ff,Finset.mem_insert,Finset.mem_singleton,av.symm,bv.symm,false_or] using hv
  have vy : v=y := by simpa only [gg,Finset.mem_insert,Finset.mem_singleton,av.symm,bv.symm,false_or] using hvg
  exact vx.symm.trans vy

theorem Star.corner {x p y : Fin D.m} (S : Star D x) (h : TrueFace D x y p) :
    ∃ i,S.node i 0=y ∧ S.node i 1=p := by
  obtain ⟨f,ff,edge⟩ := h
  let F : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center x := ⟨f,by rw [ff]; simp⟩
  obtain ⟨i,hi⟩ := S.face.surjective F
  have ef : (S.face i).val=f := congrArg Subtype.val hi
  have rad := S.radial i
  rw [ef] at rad
  have e := triangle_out_unique (positiveTriangle_valid D.normalizedCover f) rad edge
  exact ⟨i,e,S.third_after e ⟨f,ff,edge⟩⟩

/-- The ordinary faces between the two nonowner neighbors of a triangle
attachment keep their original physical orientation and boundary labels. -/
structure Arm (hb : D.B=14) (left x right : Fin D.m) where
  base : Fin D.B
  count : ℕ
  one_or_two : count=1 ∨ count=2
  first : TrueFace D (org D hb base 0) x left
  middle : ∀ j<count,TrueFace D (org D hb base j) (org D hb base (j+1)) x
  last : TrueFace D (org D hb base count) right x

theorem arm_exists (A : Frame D.center D.rho D.boundary) (hR : R≤workingUpper) (hm : D.m=26)
    (hb : D.B=14) {left x right : Fin D.m} (xi : x∈interiorSites D.center)
    (inner : innerNeighbors D.center x={left,right}) (central : TrueFace D x right left) :
    Nonempty (Arm D hb left x right) := by
  obtain ⟨S⟩ := star_exists D xi
  obtain ⟨i,h0,h1⟩ := S.corner D central
  have low := S.four
  have rest (j : ℕ) (ge : 2≤j) (hi : j<S.size) : S.node i j∈unitBoundaryCells D.center := by
    by_contra out
    have m : S.node i j∈innerNeighbors D.center x := Finset.mem_inter.mpr
      ⟨mem_neighbors.mpr (S.adjacent _),mem_interiorSites.mpr out⟩
    rw [inner] at m
    rcases Finset.mem_insert.mp m with l|r
    · exact S.distinct i hi (by omega : 1<S.size) (by omega : j≠1) (l.trans h1.symm)
    · exact S.distinct i hi (by omega : 0<S.size) (by omega : j≠0) ((Finset.mem_singleton.mp r).trans h0.symm)
  have small : S.size≤5 := by
    by_contra! big
    exact four_consecutive_false D hR hb S A hm xi i 2 (fun j hj => rest _ (by omega) (by omega))
  let t := S.size-3
  have eq : 3+t=S.size := by dsimp [t]; omega
  have range : t=1 ∨ t=2 := by dsimp [t]; omega
  obtain ⟨b,lab⟩ := owner_run D hR hb S i 2 t (fun j hj => rest _ (by omega) (by omega))
  refine ⟨⟨b,t,range,?_,?_,?_⟩⟩
  · have F := ((S.row i 1).rotate D).rotate D
    have z : S.node i 2=org D hb b 0 := lab 0 (Nat.zero_le _)
    simpa only [h1,z] using F
  · intro j hj
    simpa only [Nat.add_assoc,lab j (by omega),lab (j+1) (by omega)] using (S.row i (2+j)).rotate D
  · have F := (S.row i (2+t)).rotate D
    have close : S.node i (2+t+1)=right := by rw [show 2+t+1=S.size by omega,S.periodic,h0]
    simpa only [lab t (le_refl _),close] using F

theorem org_rebase {hb : D.B=14} {a b : Fin D.B} {s : ℕ}
    (h : org D hb b 0=org D hb a s) (t : ℕ) : org D hb b t=org D hb a (s+t) := by
  simp only [org_eq,Function.iterate_zero_apply] at h ⊢
  rw [D.boundary.owner_injective h,Nat.add_comm s t,Function.iterate_add_apply]

end
end DiskCovering.N26.Lower.Minimality.LocalStars
