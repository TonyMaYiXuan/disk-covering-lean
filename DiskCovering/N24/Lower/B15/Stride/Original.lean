module

public import DiskCovering.N24.Lower.B15.Stride.Response
public import DiskCovering.N24.Lower.B15.Rings.ActualLayouts
public import DiskCovering.N24.Lower.B15.Rings.UniformPrice
public import DiskCovering.N24.Lower.B15.Rings.StridePhases

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Circle Circle.CoreLabels Circle.CoreCatalogue DiskCovering.N24.Lower.B14 DiskCovering.N24.Lower.B15.Rings Rings.ActualClock
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)

def widthAt (a : Action) (j : Fin 8) := (row D C H a j).sum

theorem positive (hr : R≤comparisonRadius) (hb : D.B=15) (a : Action) (i : Fin 8) (k : ℕ)
    (member : k∈row D C H a i) : 0<k := by
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp member
  exact (DiskCovering.N24.Lower.B15.OuterPrices.short D C H hr hb (physical D C H a i j)).1

theorem read_steps (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24)
    (a b : Action) :
    Rings.Layout.strideWord b (Rings.Wedges.profile D C H a)=digits 5 (widthAt D C H (Rings.UniformPrice.compose a b)) := by
  apply congrArg (digits 5)
  funext j
  dsimp only [moved]
  let i:=site8 b j
  have d:=Rings.ActualLayouts.digits D C H a hr hb hm i
  change tDigit (Rings.Wedges.profile D C H a) i.val+earDigit (Rings.Wedges.profile D C H a) i.val=_
  rw [d.1,d.2]
  have E:=(DiskCovering.N24.Lower.B15.OuterSizes.actual D C H hr hb hm).byFan (Rings.ActualClock.order D C H a i)
  have w:=Rings.Admissible.row_width D C H hb (Rings.UniformPrice.compose a b) hr j
  have eq:=Rings.UniformPrice.ray_order D C H a b j
  change Rings.ActualClock.order D C H (Rings.UniformPrice.compose a b) j=Rings.ActualClock.order D C H a i at eq
  change _=(row D C H (Rings.UniformPrice.compose a b) j).sum
  rw [w,eq]
  exact E

structure Budget (hb : D.B=15) (a : Action) (L : Labels D C) (g : Core) where
  place : Placed D hb (Rings.OriginalMesh.codes g (row D C H a))
  site_eq : place.site=Rings.OriginalMesh.site D C H hb a L
  upper : ∀ (c : Cell),modelCore (cellModel c)=g → cellWord c 1=digits 5 (widthAt D C H a) →
    let n:=cellModel c
    let z:=position (D:=D) n (word c) place.site
    (∑ p,(stiffness n p:ℝ)*sqDist (z (ends n p).1) (z (ends n p).2))≤(DiskCovering.N24.Lower.B15.Circle.massScale:ℝ)

theorem placed (hr : R≤comparisonRadius) (hb : D.B=15)
    (a : Action) (L : Labels D C) (g : Core) (classified : (family D C L).image vertices=pattern g a) :
    Nonempty (Budget D C H hb a L g) := by
  obtain ⟨P,sites,_⟩:=Rings.OriginalMesh.realized D C H hb a L hr g classified
  refine ⟨⟨P,sites,?_⟩⟩
  intro c tag hit
  have width (j : Fin 8) : (row D C H a j).sum=word c j := by
    rw [word,hit]
    symm
    exact Rings.Wedges.read_digit 5 (by decide) (widthAt D C H a) (fun i=>by
      have s:=DiskCovering.N24.Lower.B15.OriginalFans.span_le D hr hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H) (Rings.ActualClock.order D C H a i)
      have w:=Rings.Admissible.row_width D C H hb a hr i
      change (row D C H a i).sum<5;omega) j
  subst g
  exact energy c P (D.rho_lt.le.trans hr) width (positive D C H hr hb a)

end
end DiskCovering.N24.Lower.B15.Stride
