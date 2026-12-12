module

public import DiskCovering.N28.Lower.B17.UnmarkedSpan
public import DiskCovering.N28.Lower.B16.LowDegree.InsideDegree
public import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightDeficit
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler
open Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.UnitDiskVoronoi.VoronoiStarBudget
open B16.LowDegree.DeepPayment (patch patch_sum outerArea)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

theorem sizes (h17 : C.count=17) (h8 : A.rim.size=8)
    (Q : originalBlock A.root=interiorSites d) : (deepSites d).card=3 ∧ (patch A).card=12 :=by
  have sites:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h17] at sites
  have shell:=A.rim.size_eq_shell_card
  have eq : originalBlock A.root ∩ shellSites d = shellSites d :=
    Finset.inter_eq_right.mpr (Q.symm ▸ Finset.filter_subset _ _)
  rw [eq] at shell
  have parts:=shell_card_add_deep_card d
  have map : (patch A).image Subtype.val=faceSets d (originalBlock A.root) :=by
    ext t
    constructor
    · intro hm
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hm
      exact Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp hf).2⟩
    · intro hm
      obtain ⟨ht,hq⟩:=Finset.mem_filter.mp hm
      exact Finset.mem_image.mpr ⟨⟨t,ht⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,rfl⟩
  have cnt:=A.faces
  rw [←map,Finset.card_image_of_injective _ Subtype.val_injective, congrArg Finset.card Q] at cnt
  omega

private def star (x : Fin 28) := Finset.univ.filter (fun f : VoronoiFace d=>x∈f.val)

include A in
private theorem degree {x : Fin 28} (hx : x∈deepSites d) : (star (d:=d) x).card=(neighbors d x).card :=by
  rw [←incident_card_eq_neighbor_card A.diagram.normalized (mem_interiorSites.mp (Finset.mem_sdiff.mp hx).1)]
  exact (Fintype.card_subtype _).symm

include A in
private theorem shared {x y : Fin 28} (hx : x∈deepSites d) (ne : x≠y) :
    ((star (d:=d) x ∩ star y).card≤2) ∧
    (0<(star (d:=d) x ∩ star y).card → VoronoiAdjacent d x y) :=by
  have adj (h : 0<(star (d:=d) x ∩ star y).card) : VoronoiAdjacent d x y :=by
    obtain ⟨f,hf⟩:=Finset.card_pos.mp h
    exact B16.LowDegree.InsideDegree.in_face A f (Finset.mem_filter.mp (Finset.mem_inter.mp hf).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hf).2).2 ne
  refine ⟨?_,adj⟩
  by_cases h : 0<(star (d:=d) x ∩ star y).card
  · have eq : star (d:=d) x ∩ star y=Finset.univ.filter (fun f : VoronoiFace d=>x∈f.val ∧ y∈f.val) :=by
      ext f; simp [star]
    rw [eq]
    exact (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card A.diagram.normalized
      (mem_interiorSites.mp (Finset.mem_sdiff.mp hx).1) (adj h)).le
  · omega

/-- A twelve-face patch with three original deep sites cannot have all three
degrees at least six. Equality in pairwise counting would force all three
pairs adjacent, and their actual triangular face is then overcounted. -/
theorem low (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (hp : PrivateWitnesses d σ) : ∃ x∈deepSites d,(neighbors d x).card≤5 :=by
  obtain ⟨hs,hf⟩:=sizes A h17 h8 Q
  obtain ⟨x,y,z,xy,xz,yz,sites⟩:=Finset.card_eq_three.mp hs
  have hx : x∈deepSites d:=by rw [sites]; simp
  have hy : y∈deepSites d:=by rw [sites]; simp
  have hz : z∈deepSites d:=by rw [sites]; simp
  let X:=star (d:=d) x
  let Y:=star (d:=d) y
  let Z:=star (d:=d) z
  have sub {v : Fin 28} (hv : v∈deepSites d) : star v⊆patch A :=
    fun f hm=>B16.LowDegree.DeepPayment.deep_subset A hv f (Finset.mem_filter.mp hm).2
  have u:=Finset.card_le_card (Finset.union_subset (Finset.union_subset (sub hx) (sub hy)) (sub hz))
  change ((X∪Y)∪Z).card≤(patch A).card at u
  have a:=Finset.card_union_add_card_inter X Y
  have b:=Finset.card_union_add_card_inter (X∪Y) Z
  rw [Finset.union_inter_distrib_right] at b
  have c:=Finset.card_union_add_card_inter (X∩Z) (Y∩Z)
  obtain ⟨xyMax,edgeXY⟩:=shared A hx xy
  obtain ⟨xzMax,edgeXZ⟩:=shared A hx xz
  obtain ⟨yzMax,edgeYZ⟩:=shared A hy yz
  change (X∩Y).card≤2 at xyMax
  change (X∩Z).card≤2 at xzMax
  change (Y∩Z).card≤2 at yzMax
  by_contra! no
  have six {v : Fin 28} (hv : v∈deepSites d) : 6≤(star (d:=d) v).card :=by rw [degree A hv]; exact no v hv
  have sx : 6≤X.card:=six hx
  have sy : 6≤Y.card:=six hy
  have sz : 6≤Z.card:=six hz
  have e₁:=edgeXY (by change 0<(X∩Y).card; omega)
  have e₂:=edgeYZ (by change 0<(Y∩Z).card; omega)
  have e₃:=edgeXZ (by change 0<(X∩Z).card; omega)
  let F : VoronoiFace d:=⟨{x,y,z},Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
    A.diagram.normalized hp e₁ e₂ (B16.LowDegree.InsideDegree.symm e₃)⟩
  have existsFace : F∈(X∩Z)∩(Y∩Z) :=by simp [F,X,Y,Z,star]
  have one:=Finset.card_pos.mpr ⟨F,existsFace⟩
  omega

def debt : ℚ:=67/250

theorem pay (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hp : PrivateWitnesses d σ) :
    B16.LowDegree.DeepPayment.ownerArea C ≤ (37*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-(debt:ℝ))*upperRadius^2 ∧
    outerArea A ≤ (12*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-(debt:ℝ))*upperRadius^2 :=by
  obtain ⟨x,hx,degree⟩:=low A h17 h8 Q hp
  have nc:=A.diagram.normalized
  have interior:=mem_interiorSites.mp (Finset.mem_sdiff.mp hx).1
  have lo:=interior_degree_at_least_four nc hp x interior
  have localBound:=B16.LowDegree.DeepPayment.original_loss_of_count A (by omega) hp hx
  have loss : (debt:ℝ)*σ^2≤B16.LowDegree.DeepPayment.deficit d σ x :=by
    rcases (by omega : (neighbors d x).card=4 ∨ (neighbors d x).card=5) with h|h <;> rw [h] at localBound <;>
      norm_num [B16.LowDegree.DeepPayment.amount,debt] at localBound ⊢ <;> nlinarith only [localBound,sq_nonneg σ]
  have allFaces:=B16.LowDegree.DeepPayment.charge_faces nc (z:=x) Finset.univ (fun _ _=>Finset.mem_univ _)
  have inner:=B16.LowDegree.DeepPayment.charge_faces nc (patch A) (B16.LowDegree.DeepPayment.deep_subset A hx)
  have count : Fintype.card (VoronoiFace d)=37 :=by
    rw [Fintype.card_coe]
    have h:=Geometry.Radial.BoundaryFaceOrientation.face_count C nc A.diagram.radius_lt_half
    omega
  rw [Finset.card_univ,count] at allFaces
  rw [patch_sum,(sizes A h17 h8 Q).2] at inner
  have area : B16.LowDegree.DeepPayment.ownerArea C=∑ f : VoronoiFace d,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f :=by
    rw [B16.LowDegree.DeepPayment.ownerArea,Classification.FaceBudget.owner_eq_faces C nc A.diagram.radius_lt_half,Finset.sum_div]; rfl
  have bound (n : Nat) (hn : 1≤n) (v : ℝ)
      (price : v+B16.LowDegree.DeepPayment.deficit d σ x≤(n:ℝ)*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*σ^2)) :
      v≤((n:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-(debt:ℝ))*upperRadius^2 :=by
    have cap : (n : ℝ) * (3 * Real.sqrt 3 / 4 * σ^2) ≤
        (n : ℝ) * ((DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap : ℝ) * σ^2) :=
      mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg σ)) (Nat.cast_nonneg (α:=ℝ) n)
    have pc : (0:ℝ)≤(n:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-(debt:ℝ) :=by
      have n1 : (1:ℝ)≤n:=by exact_mod_cast hn
      norm_num [DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap,debt]
      linarith only [n1]
    have scale:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nc.covering.1 hu.le 2) pc
    unfold Geometry.UnitDiskVoronoi.VoronoiStarArea.A at price
    nlinarith only [price,cap,loss,scale]
  rw [area]
  exact ⟨bound 37 (by decide) _ allFaces,bound 12 (by decide) _ inner⟩

end
end DiskCovering.N28.Lower.B17.K8.EightDeficit
