module

public import DiskCovering.N26.Lower.Minimality.TriangleArms
meta import DiskCovering.N26.Lower.Minimality.TriangleArms

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.Fourteen
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Classification.ActualCentral
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality.AttachmentGraph DiskCovering.N26.Lower.Minimality.LocalStars DiskCovering.N26.Lower.Minimality.FoldChart
open DiskCovering.N26.Lower.Residual Residual.FanTopology DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped Classical
noncomputable section

def triangles (a b : ℕ) : Faces :=
  ((([⟨0,15,14⟩] ++ (List.range a).map (fun j => ⟨j,j+1,15⟩)) ++ [⟨a,16,15⟩]) ++
  (List.range b).map (fun j => ⟨a+j,a+j+1,16⟩)) ++ [⟨a+b,14,16⟩,⟨14,15,16⟩]

private theorem bound11 : checked 17 (triangles 1 1)=true ∧ triangles 1 1=B14.Residual.Block060.physicalFaces := by native_decide
private theorem bound12 : checked 17 (triangles 1 2)=true ∧ triangles 1 2=B14.Residual.Block061.physicalFaces := by native_decide
private theorem bound21 : checked 17 (triangles 2 1)=true ∧ triangles 2 1=B14.Residual.Block062.physicalFaces := by native_decide

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
variable (A : Frame D.center D.rho D.boundary) (hR : R≤workingUpper) (hb : D.B=14) (hm : D.m=26)

private theorem span4 (b : ℕ) (hb : b=14) (i : Fin b) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i ((finRotate b)^[4] i)=4 := by
  subst b
  revert i
  native_decide

include A hR hm in
private theorem pair_false {p x y : Fin D.m} (pI : p∈interiorSites D.center)
    (xI : x∈interiorSites D.center) (yI : y∈interiorSites D.center) (px : p≠x) (py : p≠y) (xy : x≠y)
    (X : Arm D hb p x y) (Y : Arm D hb x y p) (central : TrueFace D p x y) : False := by
  let other := [p,x,y]
  have nd : other.Nodup := by simp [other,px,py,xy]
  have inner : ∀ v∈other,v∈interiorSites D.center := by simpa [other] using And.intro pI (And.intro xI yI)
  have seam : org D hb Y.base 0=org D hb X.base X.count :=
    (Y.first.rotate D).unique D (X.last.rotate D)
  have rebase := org_rebase D seam
  have ym (j : ℕ) (hj : j<Y.count) :
      TrueFace D (org D hb X.base (X.count+j)) (org D hb X.base (X.count+j+1)) y := by
    simpa only [rebase,Nat.add_assoc] using Y.middle j hj
  have endpt : TrueFace D (org D hb X.base (X.count+Y.count)) p y := by
    simpa only [rebase] using Y.last
  have ckif (ck : checked 17 (triangles X.count Y.count)=true) : Chart D (triangles X.count Y.count) := by
    apply chart D A hb X.base other nd inner _ ck
    intro f hf
    simp only [triangles,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
    have a := X.one_or_two
    have b := Y.one_or_two
    rcases hf with (((first|mid)|between)|rest)|last
    · subst f; simpa [site,other] using X.first
    · obtain ⟨j,mem,rfl⟩ := List.mem_map.mp mid
      have hj := List.mem_range.mp mem
      simpa [site,other,show j<14 by omega,show j+1<14 by omega] using X.middle j hj
    · subst f
      simpa [site,other,show X.count<14 by omega] using X.last
    · obtain ⟨j,mem,rfl⟩ := List.mem_map.mp rest
      have hj := List.mem_range.mp mem
      simpa [site,other,show X.count+j<14 by omega,show X.count+j+1<14 by omega] using ym j hj
    · rcases last with rfl|rfl
      · simpa [site,other,show X.count+Y.count<14 by omega] using endpt
      · simpa [site,other] using central
  rcases X.one_or_two with a|a <;> rcases Y.one_or_two with b|b
  · apply B14.Residual.Block060.excludes (hm:=hm) (hb:=hb) (cap:=hR)
    rw [←bound11.2]
    simpa only [a,b] using (ckif (by simpa only [a,b] using bound11.1)).realization
  · apply B14.Residual.Block061.excludes (hm:=hm) (hb:=hb) (cap:=hR)
    rw [←bound12.2]
    simpa only [a,b] using (ckif (by simpa only [a,b] using bound12.1)).realization
  · apply B14.Residual.Block062.excludes (hm:=hm) (hb:=hb) (cap:=hR)
    rw [←bound21.2]
    simpa only [a,b] using (ckif (by simpa only [a,b] using bound21.1)).realization
  · have first := (X.first.rotate D).rotate D
    have last := endpt.adjacent D
    have e₁ : VoronoiAdjacent D.center (D.boundary.owner X.base) p := by
      have hp : VoronoiAdjacent D.center p (org D hb X.base 0) := first.adjacent D
      obtain ⟨ne,w,hw₁,hw₂⟩ := hp
      simpa only [org_eq,Function.iterate_zero_apply] using
        (show VoronoiAdjacent D.center (org D hb X.base 0) p from ⟨ne.symm,w,hw₂,hw₁⟩)
    have e₂ : VoronoiAdjacent D.center p (D.boundary.owner (D.boundary.next^[4] X.base)) := by
      rw [a,b,show (2:ℕ)+2=4 by decide,org_eq] at last
      obtain ⟨ne,w,hw₁,hw₂⟩ := last
      exact ⟨ne.symm,w,hw₂,hw₁⟩
    have h := span_two D hR hb e₁ e₂
    have same : D.boundary.next=finRotate D.B := by funext i; exact (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary) i
    rw [same,span4 D.B hb] at h
    omega

/-- Every original normalized 26-site competitor with exactly fourteen
boundary owners is excluded, including every possible attachment to the
central block. -/
theorem excludes (hR : R≤workingUpper) (hm : D.m=26) (hb : D.B=14) : False := by
  obtain ⟨A⟩ := frame_of_competitor D hR
  by_cases full : originalBlock A.root=interiorSites D.center
  · exact DiskCovering.N26.Lower.Minimality.FullRim.excludes_full D hR hm hb A full
  obtain ⟨x,y,p,e,xy,pQ,ix,iy,f,ff⟩ := triangle_of_nonfull D hR hb A hm full
  have xp : x∈extra A.root := by rw [e]; simp
  have yp : y∈extra A.root := by rw [e]; simp
  obtain ⟨xI,nx⟩ := Finset.mem_sdiff.mp xp
  obtain ⟨yI,ny⟩ := Finset.mem_sdiff.mp yp
  have pI := originalBlock_subset A.root pQ
  have px : p≠x := fun h => nx (h ▸ pQ)
  have py : p≠y := fun h => ny (h ▸ pQ)
  have order := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
    (positiveTriangle_valid D.normalizedCover f) p x).mpr
      ⟨px,by rw [positiveTriangle_vertices,ff]; simp,by rw [positiveTriangle_vertices,ff]; simp⟩
  rcases order with orig|rev
  · have F : TrueFace D p x y := ⟨f,ff,orig⟩
    obtain ⟨X⟩ := arm_exists D A hR hm hb xI ix (F.rotate D)
    obtain ⟨Y⟩ := arm_exists D A hR hm hb yI (by rw [iy]; ext v; simp [or_comm]) ((F.rotate D).rotate D)
    exact pair_false D A hR hb hm pI xI yI px py xy X Y F
  · have F' : TrueFace D x p y := ⟨f,ff.trans (by ext v; simp [or_comm,or_left_comm]),rev⟩
    have F := F'.rotate D
    obtain ⟨Y⟩ := arm_exists D A hR hm hb yI iy (F.rotate D)
    obtain ⟨X⟩ := arm_exists D A hR hm hb xI (by rw [ix]; ext v; simp [or_comm]) ((F.rotate D).rotate D)
    exact pair_false D A hR hb hm pI yI xI py px xy.symm Y X F

end
end DiskCovering.N26.Lower.Minimality.Fourteen
