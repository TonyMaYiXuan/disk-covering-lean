module

public import DiskCovering.N28.Lower.B17.Sectors.Ledger
public import DiskCovering.N28.Lower.B17.Sectors.Price

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Sectors
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Minimality.FiveStar Minimality.OwnerEdgeTax
open DiskCovering.N28.Lower.B17.Several DiskCovering.N28.Lower.B17.FanSpan
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

/-- A leaf would require two additional faces inside its original sector.
The two support legs and the complementary owner path already exhaust the
remaining face capacity for every possible span and ear placement. -/
theorem saturated (h : C.count=17) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) :
    originalBlock A.root=interiorSites d :=by
  by_contra missing
  obtain ⟨L⟩:=original A h hn hp missing
  let a:=L.start
  let M:=marks h a
  let s:Price.Span:=⟨L.width-2,by have:=L.five;omega⟩
  have span:Price.span s=L.width:=by dsimp [s,Price.span];have:=L.two;omega
  have outer:Price.ext s=extent L.width:=by simp only [Price.ext,extent,span]
  have count : M.card≤2:=(mark_count h a hn).le.trans (at_most_two h hn)
  have ears:((Price.ext s)∩M).card≤2:=(Finset.card_le_card Finset.inter_subset_right).trans count
  obtain ⟨l,r,ls,rs,lv,rv⟩:=legs L hn
  have last:(↑(Price.span s-1:Nat):I)∉M:=by rw [span];exact no_first_tip L h hn
  have none:(16:I)∉M:=no_wrap L h hn
  have hard:=Price.whole h a hn s (A.rim.vertex L.shell) l r ls (by simpa only [span] using rs) last none ears
  let e:=((extent L.width)∩M).card
  have upper:=actual L h hn
  have e2 : e≤2:=by simpa [e,outer] using ears
  have m2:=L.two; have m5:=L.five;have bonus:=L.count
  have enough : 37≤Price.faces s e+L.faces.card+e:=by
    unfold Price.faces
    rw [span]
    split <;> omega
  have more : (37:ℝ)-(L.faces.card:ℝ)-(e:ℝ)≤(Price.faces s e:ℝ):=by
    have w:(37:ℝ)≤(Price.faces s e:ℝ)+L.faces.card+e:=by exact_mod_cast enough
    linarith only [w]
  have pay:=mul_le_mul_of_nonneg_right more (show 0≤Minimality.OwnerEdgeTax.A by unfold Minimality.OwnerEdgeTax.A;positivity)
  simp only [outer,span,lv,rv] at hard
  dsimp only at upper
  dsimp only [a,M,e] at pay hard
  linarith only [hard,upper,pay]
end
end DiskCovering.N28.Lower.B17.Sectors
