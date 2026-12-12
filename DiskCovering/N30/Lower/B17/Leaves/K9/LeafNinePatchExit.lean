module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchSets

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchSets.Installation
open Root (upperRadius)

open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePlacement DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchMesh
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRingExit DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineStarBill DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatternBill
open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} {A : Leaf M p x} (Q : Installation M P A)

theorem localLabels {t : Triangle} (row : t∈Q.active) :
    (Q.face t).val={Q.atlas.site t.1,Q.atlas.site t.2.1,Q.atlas.site t.2.2}:=by
  rw [Q.atSite t row]
  simp [verts,vertices,atlas,chart,rawToSite,localToRaw]

theorem distinctThird {n : ℕ} {c : Fin n→Point} {f : VoronoiFace c} {a b v : Fin n}
    (labels : f.val={a,b,v}) : v≠a ∧ v≠b:=by
  have card:=f.card
  rw [labels] at card
  constructor
  · intro eq
    rw [eq,show ({a,b,a}:Finset _)={a,b} by ext j;simp [or_comm]] at card
    have bound : ({a,b}:Finset _).card≤2:=Finset.card_le_two
    omega
  · intro eq
    rw [eq,show ({a,b,b}:Finset _)={a,b} by ext j;simp] at card
    have bound : ({a,b}:Finset _).card≤2:=Finset.card_le_two
    omega

theorem areaAt (t : Triangle) (row : t∈Q.active) (price : ℚ) :
    Energy.Schur.Exact.HermitianSchur.eval (point D A.boundary Q.atlas) (faceCycle price t)=
      (price:ℝ)*M.diagram.rho^2*area (Q.face t) M.diagram.rho:=by
  obtain ⟨j,eq⟩:=List.mem_iff_get.mp row
  have lookup : Q.active[j.val]?=some t:=by rw [List.getElem?_eq_getElem j.isLt];exact congrArg some eq
  have zip : (t,j.val)∈(exteriorSource Q.pattern).faces.zipIdx:=
    List.mk_mem_zipIdx_iff_getElem?.mpr lookup
  have same : Q.atlas.face j.val=Q.face t:=by
    change Q.face (Q.active.getD j.val default)=_
    rw [List.getD_eq_getElem?_getD,lookup];rfl
  have signed:= (face_at M P Q.roles Q.i Q.band A.boundary Q.k Q.r Q.back Q.picks
    Q.kind Q.mark Q.chosen t row).2
  have dir : DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineOriented.order D A.boundary Q.atlas t∈DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (Q.atlas.face j.val)):=same.symm ▸ signed
  obtain ⟨l,r⟩:=distinctThird (Q.localLabels row)
  simpa only [same] using DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineOriented.triangle D A.boundary Q.atlas price zip dir l r

/-- A source using the supplemental one-fifth core fee receives this credit
only from the true central subcomplex of the same physical disk. -/
theorem excludes (hm : M.diagram.m=30) (hu : M.diagram.rho<upperRadius)
    (charged : taxed Q.pattern=true → (1/5:ℝ)≤∑f∈DiskCovering.N30.Lower.B17.Leaf.core M,B16.TwoFiveStars.tax M.diagram.rho f) : False:=by
  let S:=Q.pattern
  have use (ts : List Triangle)
      (h : ts=selected S ∨ ts=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.star S ∨ ts=unionFaces S) : ∀t∈ts,t∈Q.active:=by
    rcases h with rfl|rfl|rfl
    · exact fun _ mem=>mem
    · exact Q.subsets.1
    · exact Q.subsets.2.1
  have credit : (fee S:ℝ)≤∑f∈DiskCovering.N30.Lower.B17.Leaf.core M,B16.TwoFiveStars.tax M.diagram.rho f:=by
    by_cases paid : taxed S=true
    · simpa [fee,paid] using charged paid
    · simpa [fee,paid] using (Finset.sum_nonneg (s:=DiskCovering.N30.Lower.B17.Leaf.core M)
          (fun f _=>B16.TwoFiveStars.tax_nonneg M.diagram.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f))
  exact pay D A.boundary S Q.atlas Q.face Q.sides hm hu A.leaf.leaf_mem
    (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRealFlanks.degree M A Q.roles)
    (Q.unique _ (fun _ h=>h) Q.chosen.unique)
    (Q.unique _ Q.subsets.1 Q.chosen.uniqueStar)
    (Q.unique _ Q.subsets.2.1 Q.chosen.uniqueAll) Q.completeStar Q.completeUnion
    (fun ts h t mem p'=>Q.areaAt t (use ts h t mem) p')
    (DiskCovering.N30.Lower.B17.Leaf.core M) credit (fun ts h=>Q.offCore ts (use ts h))
    (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoftMount.all D A.boundary S Q.atlas hu.le (fun t mem=>⟨Q.face t,Q.localLabels mem⟩))
    Q.chosen.good

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchSets.Installation
