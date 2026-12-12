module

public import DiskCovering.N24.Lower.B16.ActualAnnulus
public import DiskCovering.N24.Lower.B13.Degree
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar

@[expose] public section

namespace DiskCovering.N24.Lower.B16.CentralStarBudget
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators Classical
noncomputable section

/-- Euler's diagonal identity together with the signed cross-product bound. Both
squares of the difference between diagonal midpoints are retained. -/
theorem quadrilateral (a b c d : Point) {r : ℝ}
    (ab : sqDist a b≤4*r^2) (bc : sqDist b c≤4*r^2)
    (cd : sqDist c d≤4*r^2) (da : sqDist d a≤4*r^2) :
    (cross a b+cross b c+cross c d+cross d a)/2≤4*r^2 := by
  dsimp [sqDist,cross] at *
  nlinarith only [ab,bc,cd,da,
    sq_nonneg (a.1+c.1-b.1-d.1),sq_nonneg (a.2+c.2-b.2-d.2),
    sq_nonneg ((c.1-a.1)-(d.2-b.2)),sq_nonneg ((c.2-a.2)+(d.1-b.1))]

theorem four_area {n : ℕ} {d : Fin n→Point} {r : ℝ} (h : NormalizedCover d r)
    {z : Fin n} (inner : z∉unitBoundaryCells d) (degree : (neighbors d z).card=4) :
    (∑ f : IncidentFace d z,area f.val)≤4*r^2 := by
  obtain ⟨v,edges,sum⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.link_area h inner degree
  rw [sum]
  let p (i : Fin 4):=d (v i)
  have e (i : Fin 4) : sqDist (p i) (p (finRotate 4 i))≤4*r^2 := edges i
  have b:=quadrilateral (p 0) (p 1) (p 2) (p 3) (e 0) (e 1) (e 2) (e 3)
  change (∑ i : Fin 4,cross (p i) (p (finRotate 4 i)))/2≤4*r^2
  convert b using 1
  simp [Fin.sum_univ_succ,finRotate_apply,add_assoc]


theorem five_area {n : ℕ} {d : Fin n→Point} {r : ℝ} (h : NormalizedCover d r)
    {z : Fin n} (inner : z∉unitBoundaryCells d) (degree : (neighbors d z).card=5) :
    (∑ f : IncidentFace d z,area f.val)≤(5*(1873268/1000000)-Real.pi)*r^2 := by
  have H:=sum_affine h inner (-(1/2)) (1873268/1000000)
    (fun t ht => by linarith only [B13.Degree.positive_height ht])
  have card:=incident_card_eq_neighbor_card h inner
  rw [degree] at H card
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at H
  norm_num at H
  nlinarith only [H]

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (S : ActualAnnulus D)

def patch := faces D.center (originalBlock S.root)
def star := Finset.univ.filter (fun f : VoronoiFace D.center=>S.root.val∈f.val)
def degree := (neighbors D.center S.root.val).card

private theorem inside : S.root.val∉unitBoundaryCells D.center := mem_interiorSites.mp S.root.property

theorem star_sub : star D S⊆patch D S := by
  have hz : S.root.val∈deepSites D.center := by rw [S.unique_deep];simp
  have dep:=Finset.mem_sdiff.mp hz
  have member : S.root.val∈originalBlock S.root := by rw [S.all_interior];exact dep.1
  intro f hf
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover
    S.root member dep.2 f (Finset.mem_filter.mp hf).2⟩

theorem star_card : (star D S).card=degree D S := by
  have h := incident_card_eq_neighbor_card D.normalizedCover (inside D S)
  change Fintype.card {f : VoronoiFace D.center // S.root.val∈f.val}=_ at h
  rwa [Fintype.card_subtype] at h

theorem area_budget {b : ℝ} (hs : (∑ f : IncidentFace D.center S.root.val,area f.val)≤b) :
    (∑ f∈patch D S,area f)≤b+((7-degree D S:ℕ):ℝ)*A*D.rho^2 := by
  have subset := star_sub D S
  have card : (patch D S).card=7 := (DiskCovering.N24.Lower.B14.central_face_card _ _).trans S.face_count
  rw [DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.sum_predicate] at hs
  change (∑ f∈star D S,area f)≤b at hs
  have rest:=Finset.sum_le_sum (s:=patch D S \ star D S)
    (fun f _=>DiskCovering.N24.Lower.B14.original_face_area_le D.normalizedCover f)
  rw [Finset.sum_const,Finset.card_sdiff_of_subset subset,card,star_card,nsmul_eq_mul] at rest
  have add := Finset.sum_sdiff subset (f:=area (d:=D.center))
  calc
    _ = (∑ f∈patch D S \ star D S,area f)+(∑ f∈star D S,area f) := add.symm
    _ ≤ _ := by linarith only [rest,hs]

theorem four_patch (hd : degree D S=4) :
    (∑ f∈patch D S,area f)≤(4+3*A)*D.rho^2 := by
  have h:=area_budget D S (four_area D.normalizedCover (inside D S) hd)
  rw [hd] at h
  norm_num at h
  linarith only [h]

theorem five_patch (hd : degree D S=5) :
    (∑ f∈patch D S,area f)≤(5*(1873268/1000000)-Real.pi+2*A)*D.rho^2 := by
  have h:=area_budget D S (five_area D.normalizedCover (inside D S) hd)
  rw [hd] at h
  norm_num at h
  linarith only [h]

end
end DiskCovering.N24.Lower.B16.CentralStarBudget
