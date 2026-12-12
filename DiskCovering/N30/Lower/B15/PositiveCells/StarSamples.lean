module

public import DiskCovering.N30.Lower.B15.PositiveCells.BandExits
public import DiskCovering.N30.Lower.B16.TwoFiveStars
public import DiskCovering.N30.Lower.Classification.OwnerAreaBudget

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.StarSamples
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification Classification.LimitDiagram DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section

variable {m : ℕ} {R : ℝ} (D : Diagram m R)

def tagged (T : Shape m) (x : Fin m) := T.1.filter fun t=>x∈Classification.LimitDiagram.vertices t
def value (p : Slot m→Point) (t : Triple m) :=
  orient (sites p t.1) (sites p t.2.1) (sites p t.2.2)/2

theorem at_vertex (f : D.val.Face) (x : Fin D.val.m) :
    Fin.cast D.property x∈Classification.LimitDiagram.vertices (labels D f) ↔ x∈f.val := by
  rw [←positiveTriangle_vertices f]
  simp [Classification.LimitDiagram.vertices,labels,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]

theorem injective : Function.Injective (labels D) := by
  intro f g eq
  apply Subtype.ext
  ext x
  rw [←at_vertex D f,←at_vertex D g,eq]

theorem original_set (x : Fin D.val.m) :
    tagged (shape D) (Fin.cast D.property x)=(B16.StarFaceGeometry.star D.val.center x).image (labels D) := by
  ext t
  constructor
  · intro h
    obtain ⟨base,member⟩:=Finset.mem_filter.mp h
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp base
    exact Finset.mem_image.mpr ⟨f,(mem_star _ _).mpr ((at_vertex D f x).mp member),rfl⟩
  · intro h
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (at_vertex D f x).mpr ((mem_star _ _).mp hf)⟩

theorem owner_code (x : Fin m) :
    (∃ i b,(shape D).2 i=some (x,b)) ↔ Fin.cast D.property.symm x∈unitBoundaryCells D.val.center := by
  constructor
  · rintro ⟨i,b,eq⟩
    change ownerPair D i=some _ at eq
    unfold ownerPair at eq
    split at eq
    next hi =>
      have e:=congrArg Prod.fst (Option.some.inj eq)
      apply (D.val.boundary.owner_range _).mpr
      exact ⟨⟨i.val,hi⟩,by simpa using congrArg (Fin.cast D.property.symm) e⟩
    next => cases eq
  · intro h
    obtain ⟨i,hi⟩:=(D.val.boundary.owner_range _).mp h
    let k : Fin m:=⟨i.val,i.isLt.trans D.val.boundary_count_lt_budget⟩
    refine ⟨k,Fin.cast D.property (D.val.boundary.owner (D.val.boundary.next i)),?_⟩
    simp [shape,ownerPair,k,i.isLt,hi]

theorem sample_value (f : D.val.Face) :
    value (points D) (labels D f)=B16.StarFaceGeometry.area f D.val.rho*D.val.rho^2 := by
  let t:=positiveTriangle f
  have valid:=positiveTriangle_valid D.val.normalizedCover f
  have mem (v : Fin D.val.m) (h : v∈t.vertices) : v∈f.val:=positiveTriangle_vertices f ▸ h
  have formula:=named_area (r:=D.val.rho) (mem t.a (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
    (mem t.b (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])) (mem t.c (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
    valid.1.1 valid.2.2.1.symm valid.2.1.1
  rw [formula,abs_of_pos (positiveTriangle_positive D.val.normalizedCover f)]
  simp [value,sites,points,labels]; field_simp [(Classification.OwnerAreaBudget.positive_radius D.val).ne']

/-- Summing the same affine face support on all incident faces also
covers degrees three and four. Only the cardinality of this star enters. -/
theorem sample_tax_27 (x : Fin m) (hi : Fin.cast D.property.symm x∉unitBoundaryCells D.val.center)
    (five : (tagged (shape D) x).card≤5) :
    (∑ t∈tagged (shape D) x,value (points D) t)≤
      (((tagged (shape D) x).card:ℝ)*(DiskCovering.N30.Lower.B15.Annulus.tri:ℝ)-27/100)*D.val.rho^2 := by
  let z:=Fin.cast D.property.symm x
  let S:=B16.StarFaceGeometry.star D.val.center z
  have rows : tagged (shape D) x=S.image (labels D):=by simpa [S,z] using original_set D z
  have ct : (tagged (shape D) x).card=S.card:=by rw [rows,Finset.card_image_of_injective _ (injective D)]
  have eq : (∑ t∈tagged (shape D) x,value (points D) t)=
      (∑ f∈S,B16.StarFaceGeometry.area f D.val.rho)*D.val.rho^2 := by
    rw [rows,Finset.sum_image (injective D).injOn,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun f _=>sample_value D f)
  have support:=Finset.sum_le_sum (s:=S) (fun f hf =>
    show B16.StarFaceGeometry.area f D.val.rho+(1/2:ℝ)*angleAt z f≤93667/50000 by
      have hz:=(mem_star f z).mp hf
      linarith only [face_bound D.val.normalizedCover (Classification.OwnerAreaBudget.positive_radius D.val) f hz,
        B16.StarAngleSupport.single (angle_domain hz)])
  have angle := all_angles D.val.normalizedCover hi (Finset.Subset.refl S)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,angle,Finset.sum_const,nsmul_eq_mul] at support
  rw [eq,ct]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [ct] at five
  have k : (S.card:ℝ)≤5:=by exact_mod_cast five
  norm_num only [DiskCovering.N30.Lower.B15.Annulus.tri,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  linarith only [support,k,Real.pi_gt_d6]

theorem sample_tax (x : Fin m) (hi : Fin.cast D.property.symm x∉unitBoundaryCells D.val.center)
    (five : (tagged (shape D) x).card≤5) :
    (∑ t∈tagged (shape D) x,value (points D) t)≤
      (((tagged (shape D) x).card:ℝ)*(DiskCovering.N30.Lower.B15.Annulus.tri:ℝ)-1/4)*D.val.rho^2 :=
  (sample_tax_27 D x hi five).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end
end DiskCovering.N30.Lower.B15.PositiveCells.StarSamples
