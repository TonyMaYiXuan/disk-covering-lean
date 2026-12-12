module

public import DiskCovering.N24.Lower.B16.ChordSupport
public import DiskCovering.N24.Lower.B14.M23Ledger

@[expose] public section

namespace DiskCovering.N24.Lower.B16.OriginalBoundaryPrices
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi Minimality.B13OwnerArea DiskCovering.N24.Lower.B16.OriginalFacePrice B14.M23Ledger
open scoped Classical
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

/-- The ear pays for the two-step angular domain. The face charged on its chord
is the retained SOO face, with its own original shell vertex. -/
structure Bounds : Prop where
  edge : ∀ i : Fin D.B, Reading D i (D.boundary.next i) (outer D i) (third D i) (gap D i) (gap D i/2)
  twoStep : ∀ (i : Fin D.B) (ear retained : D.Face) (s : Fin D.m),
    let j:=D.boundary.next i
    let k:=D.boundary.next j
    let δ:=gap D i+gap D j
    D.boundary.owner i∈ear.val → D.boundary.owner j∈ear.val → D.boundary.owner k∈ear.val →
    s∈retained.val → D.boundary.owner i∈retained.val → D.boundary.owner k∈retained.val →
    s≠D.boundary.owner i → s≠D.boundary.owner k →
    δ∈Set.Icc (0:ℝ) (2/3) ∧ Reading D i k retained s δ (max 0 (δ/2-31/125))

theorem actual_of_count (hR : R≤comparisonRadius) (hb : D.B=14 ∨ D.B=16) : Bounds D := by
  constructor
  · intro i
    obtain ⟨ij,jq,iq⟩:=distinct D i
    exact ordinary_read D hR i _ _ (third_mem D i) (ends D i).1 (ends D i).2 iq.symm jq.symm ij
  · intro i ear retained s
    dsimp only
    intro ei ej ek fs fi fk si sk
    let j:=D.boundary.next i
    let k:=D.boundary.next j
    let δ:=gap D i+gap D j
    have oj : D.boundary.owner i≠D.boundary.owner j := (distinct D i).1
    have jk : D.boundary.owner j≠D.boundary.owner k := (distinct D j).1
    have count : 3 ≤ D.B := by rcases hb with h | h <;> omega
    have ik : D.boundary.owner i ≠ D.boundary.owner k :=
      (D.owner_injective.ne (D.boundary.next_next_ne_self count i)).symm
    obtain ⟨δb,price⟩ := ear_read D hR i ear ei ej ek oj.symm jk ik
    have θ : δ=polar D i k := by
      exact DiskCovering.N24.Lower.B16.OriginalFacePrice.ear_angle D hR i ear ei ej ek
    exact ⟨δb,reading D hR i k retained s fs fi fk si sk ik θ price.feasible⟩

theorem actual (hR : R≤comparisonRadius) (hb : D.B=16) : Bounds D :=
  actual_of_count D hR (Or.inr hb)

/-- Apply a reference cut to the actual ordinary edge with the common
radial base, the spread limit, and its original opposite site. -/
theorem ordinary_cut (hR : R≤comparisonRadius) (hb : D.B=16) (i : Fin D.B)
    {h u : ℝ} (hp : h∈Set.Icc (-1:ℝ) (3/4)) (hu : u∈Set.Ioo 0 (Real.pi/2))
    (ref : 1/2≤Real.sin u) :
    let δ:=gap D i
    let p₀:=(DiskCovering.N24.Lower.B16.OriginalRadialProduct.root comparisonRadius (δ/2)/comparisonRadius)^2
    let sharp:=DiskCovering.N24.Lower.B16.ChordSupport.lowerAcute p₀ (4/5) (DiskCovering.N24.Lower.B16.ChordSupport.slope h u) (DiskCovering.N24.Lower.B16.ChordSupport.offset h u) δ
    let blunt:=p₀*Real.sin δ/2-max (h*Real.pi) (1+h*Real.pi/2)
    (if h≤0 then sharp else min sharp blunt) ≤
      (cross (p D i) (p D (D.boundary.next i))/2-DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (outer D i))/comparisonRadius^2-
        h*B13.OriginalTriangle.corner (outer D i) (third D i) := by
  let X:=(actual D hR hb).edge i
  have hi := gap_bound D i
  have hj := (angle_bounds D hR i).2
  have hk := (angle_bounds D hR (D.boundary.next i)).2
  have range : gap D i∈Set.Icc (0:ℝ) (2/3) :=
    ⟨positive_gap D (D.rho_lt.le.trans hR) i,by linarith only [hi,hj,hk]⟩
  have sinpos:=Real.sin_nonneg_of_nonneg_of_le_pi range.1 (by linarith only [range.2,Real.pi_gt_three])
  exact DiskCovering.N24.Lower.B16.ChordSupport.original_cost X ⟨hp.1,by linarith only [hp.2]⟩ hu le_rfl X.feasible.spread_bounds.2
    (DiskCovering.N24.Lower.B16.ChordSupport.factor_nonneg hp hu ref range) sinpos

/-- Two owner steps use the original ear and the retained triangle with its
own shell site. The radial input is the two-step endpoint footprint. -/
theorem ear_cut (hR : R≤comparisonRadius) (hb : D.B=16) (i : Fin D.B)
    (ear retained : D.Face) (s : Fin D.m)
    (ei : D.boundary.owner i∈ear.val)
    (ej : D.boundary.owner (D.boundary.next i)∈ear.val)
    (ek : D.boundary.owner (D.boundary.next (D.boundary.next i))∈ear.val)
    (fs : s∈retained.val) (fi : D.boundary.owner i∈retained.val)
    (fk : D.boundary.owner (D.boundary.next (D.boundary.next i))∈retained.val)
    (si : s≠D.boundary.owner i) (sk : s≠D.boundary.owner (D.boundary.next (D.boundary.next i)))
    {h u : ℝ} (hp : h∈Set.Icc (-1:ℝ) (3/4)) (hu : u∈Set.Ioo 0 (Real.pi/2))
    (ref : 1/2≤Real.sin u) :
    let j:=D.boundary.next i
    let k:=D.boundary.next j
    let δ:=gap D i+gap D j
    let γ:=max 0 (δ/2-31/125)
    let p₀:=(DiskCovering.N24.Lower.B16.OriginalRadialProduct.root comparisonRadius γ/comparisonRadius)^2
    let sharp:=DiskCovering.N24.Lower.B16.ChordSupport.lowerAcute p₀ (4/5) (DiskCovering.N24.Lower.B16.ChordSupport.slope h u) (DiskCovering.N24.Lower.B16.ChordSupport.offset h u) δ
    let blunt:=p₀*Real.sin δ/2-max (h*Real.pi) (1+h*Real.pi/2)
    (if h≤0 then sharp else min sharp blunt) ≤
      (cross (p D i) (p D k)/2-DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area retained)/comparisonRadius^2-
        h*B13.OriginalTriangle.corner retained s := by
  obtain ⟨range,X⟩:=(actual D hR hb).twoStep i ear retained s ei ej ek fs fi fk si sk
  have sinpos:=Real.sin_nonneg_of_nonneg_of_le_pi range.1
    (show gap D i+gap D (D.boundary.next i)≤Real.pi by linarith only [range.2,Real.pi_gt_three])
  exact DiskCovering.N24.Lower.B16.ChordSupport.original_cost X ⟨hp.1,by linarith only [hp.2]⟩ hu le_rfl X.feasible.spread_bounds.2
    (DiskCovering.N24.Lower.B16.ChordSupport.factor_nonneg hp hu ref range) sinpos

end
end DiskCovering.N24.Lower.B16.OriginalBoundaryPrices
