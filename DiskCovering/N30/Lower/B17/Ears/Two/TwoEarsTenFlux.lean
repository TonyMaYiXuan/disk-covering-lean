module

public import DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTenBounds
public import DiskCovering.N30.Lower.B17.FourDeep.Seven
public import DiskCovering.N30.Lower.Classification.B17Profile.Path.Exclusion
public import DiskCovering.N30.Lower.Classification.EighteenFan.Rim
meta import DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTenBounds
meta import DiskCovering.N30.Lower.B17.FourDeep.Seven
meta import DiskCovering.N30.Lower.Classification.B17Profile.Path.Exclusion
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Rim

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Census
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B17.Ears.Two.DoubleEars
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=M.diagram.interiorSites)

/-- Every row refers to the three original deep labels and the faces in their
actual stars. Shell triangles are exactly the uncovered part of this union. -/
structure TenCensus {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (x y z : Fin D.m) : Prop where
  distinct : x≠y ∧ x≠z ∧ y≠z
  deep : deepSites D.center={x,y,z}
  graph : 2≤edgeCount D x y z
  filled : edgeCount D x y z=3 → ∃f : D.Face,f.val=deepSites D.center
  balance : (shellTriangles D).card+(neighbors D.center x).card+(neighbors D.center y).card+
    (neighbors D.center z).card+(if edgeCount D x y z=3 then 1 else 0)=14+2*edgeCount D x y z
  low_charge : ∀w∈deepSites D.center,(neighbors D.center w).card=5 → (1/3:ℝ)<coreTax D
  alternatives :
    (∃w∈deepSites D.center,(neighbors D.center w).card=5) ∨
    (edgeCount D x y z=2 ∧ shellTriangles D=∅ ∧
      ∀w∈deepSites D.center,(neighbors D.center w).card=6) ∨
    (edgeCount D x y z=3 ∧
      (((shellTriangles D).card=1 ∧ ∀w∈deepSites D.center,(neighbors D.center w).card=6) ∨
       (shellTriangles D=∅ ∧ (neighbors D.center x).card+(neighbors D.center y).card+
         (neighbors D.center z).card=19)))

include whole in
theorem ten_census (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=10)
    (shape : Classification.OriginalShape.Shape M P) (two : ears M.diagram=2) :
    ∃x y z : Fin M.diagram.m,TenCensus M.diagram x y z:=by
  let D:=M.diagram
  let K:=ten_two M P whole hm hb hk shape two
  have count:=owner_partition M.diagram
  have block : (originalBlock M.root).card=13:=by rw [whole];change (interiorSites M.diagram.center).card=13;omega
  have h:=shape.faces
  have fc : (layer D (Q D) 3).card=14:=by
    dsimp only [D]
    rw [core_card,show Q M.diagram=originalBlock M.root from whole.symm]
    omega
  have eq:=shape.partition
  obtain ⟨x,y,z,xy,xz,yz,Z⟩:=Finset.card_eq_three.mp (show (deepSites D.center).card=3 by dsimp only [D] at *;omega)
  have dx : x∈deepSites D.center:=by rw [Z];simp
  have dy : y∈deepSites D.center:=by rw [Z];simp
  have dz : z∈deepSites D.center:=by rw [Z];simp
  have sep (i j : Fin D.m) (di : i∈deepSites D.center) (dj : j∈deepSites D.center) (ij : i≠j) :
      (neighbors D.center i).card≠5 ∨ (neighbors D.center j).card≠5:=by
    by_contra! both
    exact ij (Finset.card_le_one.mp K.five i (Finset.mem_filter.mpr ⟨di,both.1⟩) j (Finset.mem_filter.mpr ⟨dj,both.2⟩))
  have dX:=K.degrees _ dx;have dY:=K.degrees _ dy;have dZ:=K.degrees _ dz
  have sum : 17≤(neighbors D.center x).card+(neighbors D.center y).card+(neighbors D.center z).card:=by
    have a:=sep _ _ dx dy xy;have b:=sep _ _ dx dz xz;have c:=sep _ _ dy dz yz;dsimp only [D] at *;omega
  have graph:=triple_census D xy xz yz Z
  rw [fc] at graph
  let E:=edgeCount D x y z
  have ge : 2≤E:=by by_contra! small;change _+(if E=3 then 1 else 0)=14+2*E at graph;omega
  have le : E≤3:=by dsimp [E,edgeCount];split_ifs <;> decide
  have neighbor (w : Fin D.m) (hw : w∈deepSites D.center) :
      ∃v∈deepSites D.center,VoronoiAdjacent D.center w v:=by
    simp only [Z,Finset.mem_insert,Finset.mem_singleton] at hw
    dsimp only [E,edgeCount] at ge
    by_cases a : VoronoiAdjacent D.center x y <;> by_cases b : VoronoiAdjacent D.center x z <;>
      by_cases c : VoronoiAdjacent D.center y z
    all_goals rcases hw with rfl|rfl|rfl
    all_goals first | exact ⟨_,dy,a⟩ | exact ⟨_,dz,b⟩ | exact ⟨_,dx,a.symm⟩ | exact ⟨_,dz,c⟩
                    | exact ⟨_,dx,b.symm⟩ | exact ⟨_,dy,c.symm⟩ | simp [a,b,c] at ge
  refine ⟨x,y,z,⟨xy,xz,yz⟩,Z,ge,?_,graph,?_,?_⟩
  · intro three
    have all : VoronoiAdjacent D.center x y ∧ VoronoiAdjacent D.center x z ∧ VoronoiAdjacent D.center y z:=by
      dsimp [edgeCount] at three
      split_ifs at three <;> first | omega | exact ⟨by assumption,by assumption,by assumption⟩
    obtain ⟨f,hf⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
      D.prepared.private_points all.1 all.2.2 all.2.1.symm
    exact ⟨f,hf.trans Z.symm⟩
  · intro w dw five
    obtain ⟨v,dv,adj⟩:=neighbor w dw
    exact DiskCovering.N30.Lower.B17.FourDeep.seven_tax D dw dv adj five
  · by_cases low : ∃w∈deepSites D.center,(neighbors D.center w).card=5
    · exact Or.inl low
    have hi (w : Fin D.m) (dw : w∈deepSites D.center) : 6≤(neighbors D.center w).card:=by
      have h:=K.degrees w dw
      have ne : (neighbors D.center w).card≠5:=fun f=>low ⟨w,dw,f⟩
      dsimp only [D] at *;omega
    have i:=hi _ dx;have j:=hi _ dy;have k:=hi _ dz
    have six (s : (neighbors D.center x).card+(neighbors D.center y).card+(neighbors D.center z).card=18) :
        ∀w∈deepSites D.center,(neighbors D.center w).card=6:=by
      intro w mem;rw [Z] at mem
      rcases (show w=x ∨ w=y ∨ w=z by simpa only [Finset.mem_insert,Finset.mem_singleton] using mem) with rfl|rfl|rfl <;> omega
    change _+(if E=3 then 1 else 0)=14+2*E at graph
    dsimp only [D] at *
    by_cases path : E=2
    · exact Or.inr (Or.inl ⟨path,Finset.card_eq_zero.mp (by omega),six (by omega)⟩)
    · have tri : E=3:=by omega
      rw [tri,ite_eq_left rfl] at graph
      norm_num at graph
      right;right;refine ⟨tri,?_⟩
      by_cases empty : (shellTriangles M.diagram).card=0
      · exact Or.inr ⟨Finset.card_eq_zero.mp empty,by omega⟩
      · exact Or.inl ⟨by omega,six (by omega)⟩

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Census

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Deep
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Mothers.DeepEarPrice DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Census DiskCovering.N30.Lower.B17.Ears.Two.DoubleEars
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open B18.TwoEars B18.OriginalEars DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
local notation "rad" => Mothers.DoubleEarPrice.radius D

theorem boundary (hm : D.m≤30) (hb : D.B=17) (two : ears D=2)
    (hU : D.rho<upperRadius) (root : InteriorVertex D.center) :
    25.221+(∑f∈layer D (Q D) 1,dueAt D 0.35 f)+(∑f∈layer D (Q D) 0,area f upperRadius)≤
      ∑ f : D.Face,area f upperRadius:=by
  have h:=DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.RadialFlux.boundary D rates
    (by norm_num [rates]) (by norm_num [rates]) (by norm_num [rates]) (by norm_num [rates,Mothers.RadialEar.floorR,q,upperRadiusQ])
    regular_checked marked_checked lines_checked radial_checked hm hb two hU root
  norm_num only [rates,Rat.cast_ofScientific] at h
  linarith only [h,Real.pi_gt_d6]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem high (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=10)
    (whole : originalBlock M.root=M.diagram.interiorSites) (shape : Classification.OriginalShape.Shape M P)
    (two : ears M.diagram=2) : coreTax M.diagram<0.324 ∧
      ∀w∈deepSites M.diagram.center,6≤(neighbors M.diagram.center w).card:=by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have pay:=boundary D hm.le hb two hU M.root
  have supp (x : ℝ) (hx : x∈Set.Icc 0 Real.pi) : B16.StarAngleSupport.faceSupport x-0.35*x≤0.9557:=by
    have c:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.35) (C:=0.9557) (s:=-0.35) (cap:=0.9557)
      (by norm_num) (by norm_num) (by native_decide) hx
    linarith only [c]
  have ann:=annulus_at M 0.35 0.9557 supp (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le P whole
  dsimp only at ann
  have hl1 : layer M.diagram (originalBlock M.root) 1 = layer D (Q D) 1 := by rw [whole]; rfl
  have hl2 : layer M.diagram (originalBlock M.root) 2 = layer D (Q D) 2 := by rw [whole]; rfl
  have hnc : ∀ f, normalizedChord M.diagram upperRadius (originalBlock M.root) f = normalizedChord D upperRadius (Q D) f :=
    fun f => by rw [whole]; rfl
  simp only [hl1,hl2,hnc,hk] at ann
  change (∑f∈layer D (Q D) 1,area f upperRadius)+(∑f∈layer D (Q D) 2,area f upperRadius)≤
    (∑f∈layer D (Q D) 1,dueAt D 0.35 f)+(10:ℝ)*0.9557-0.35*(2*Real.pi) at ann
  have count:=owner_partition M.diagram
  have block : (originalBlock M.root).card=13:=by rw [whole];change (interiorSites M.diagram.center).card=13;omega
  have shapeCount:=shape.faces
  have fc : (layer D (Q D) 3).card=14:=by
    dsimp only [D]
    rw [core_card,show Q M.diagram=originalBlock M.root from whole.symm]
    omega
  have tax:=tax_area D hU
  rw [fc] at tax
  norm_num only [Nat.cast_ofNat] at tax
  have small : coreTax D<0.324:=by linarith only [pay,ann,tax,layers D (fun f=>area f upperRadius),Real.pi_gt_d6]
  obtain ⟨x,y,z,C⟩:=ten_census M P whole hm hb hk shape two
  have K:=ten_two M P whole hm hb hk shape two
  refine ⟨small,?_⟩
  intro w dw
  have b:=K.degrees w dw
  by_contra! lo
  have five : (neighbors D.center w).card=5:=by dsimp only [D] at *;omega
  linarith only [small,C.low_charge w dw five]

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Deep

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Mothers.HighEarPrice
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open B18.TwoEars B18.OriginalEars DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
local notation "rad" => Mothers.DoubleEarPrice.radius D

theorem boundary (hm : D.m≤30) (hb : D.B=17) (two : ears D=2)
    (hU : D.rho<upperRadius) (root : InteriorVertex D.center) :
    22.293+(∑f∈layer D (Q D) 1,dueAt D 0.54 f)+(∑f∈layer D (Q D) 0,area f upperRadius)≤
      ∑ f : D.Face,area f upperRadius:=by
  have h:=DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.RadialFlux.boundary D rates
    (by norm_num [rates]) (by norm_num [rates]) (by norm_num [rates]) (by norm_num [rates,Mothers.RadialEar.floorR,q,upperRadiusQ])
    regular_checked marked_checked lines_checked radial_checked hm hb two hU root
  norm_num only [rates,Rat.cast_ofScientific] at h
  linarith only [h,Real.pi_gt_d6]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def outer (f : D.Face):=area f upperRadius-0.54*sector D (Finset.univ\Q D) f

include P in
theorem need_from_boundary (whole : originalBlock M.root=Q M.diagram) (w : Fin M.diagram.m→ℝ) (t : ℝ)
    (low : t+(∑ f∈layer M.diagram (Q M.diagram) 1,dueAt M.diagram 0.54 f)+
      (∑ f∈layer M.diagram (Q M.diagram) 0,area f upperRadius)≤∑ f : M.diagram.Face,area f upperRadius) :
    t+0.54*(2*Real.pi)+(∑v∈deepSites M.diagram.center,w v)*(2*Real.pi)≤
      (∑f∈layer M.diagram (Q M.diagram) 3,DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels.core M.diagram w f)+
      ∑f∈layer M.diagram (Q M.diagram) 2,outer M.diagram f:=by
  let D:=M.diagram
  let F:=layer D (Q D) 3;let G:=layer D (Q D) 2;let S:=layer D (Q D) 1;let O₀:=layer D (Q D) 0
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have soo:=Finset.sum_le_sum (s:=S) (fun f hf=>one_face D 0.54 ur hU.le hf)
  change (∑f∈S,(area f upperRadius+0.54*sector D (Q D) f))≤∑f∈S,dueAt D 0.54 f at soo
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at soo
  change t+(∑f∈S,dueAt D 0.54 f)+(∑f∈O₀,area f upperRadius)≤_ at low
  have turn:=flux M P whole
  dsimp only at turn;rw [whole] at turn
  change (∑f∈S,sector D (Q D) f)-(∑f∈G,sector D (Finset.univ\Q D) f)=2*Real.pi at turn
  have land:=Classification.B17Profile.Outer.SeventeenProfile.layers D (fun f=>area f upperRadius)
  change (∑f∈O₀,area f upperRadius)+(∑f∈S,area f upperRadius)+(∑f∈G,area f upperRadius)+
    (∑f∈F,area f upperRadius)=_ at land
  rw [DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels.total]
  simp only [outer,Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith only [turn,land,low,soo]

include P in
theorem need (hm : M.diagram.m≤30) (hb : M.diagram.B=17) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (w : Fin M.diagram.m→ℝ) :
    25.685+(∑v∈deepSites M.diagram.center,w v)*(2*Real.pi)≤
      (∑f∈layer M.diagram (Q M.diagram) 3,DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels.core M.diagram w f)+
      ∑f∈layer M.diagram (Q M.diagram) 2,outer M.diagram f:=by
  have h:=need_from_boundary M P whole w 22.293
    (boundary M.diagram hm hb two (M.diagram.rho_lt.trans radius_lt_upperRadius) M.root)
  linarith only [h,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.High
