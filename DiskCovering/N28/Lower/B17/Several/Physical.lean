module

public import DiskCovering.N28.Lower.B17.Several.Costs

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several
open Root (upperRadius)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax DiskCovering.N28.Lower.B17.FanSpan
open B16.OwnerCaps.Radial (rad)
open DiskCovering.N28.Lower.B17.FourCut (row row_edge)
open DiskCovering.N28.Lower.B17.OneEar (cells)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}
variable (h : C.count=17) (a : Fin C.count) (hn : NormalizedCover d upperRadius)

def bin (i : I):=Price.toBin (cell h a hn i)
theorem bin_real (i : I) :
    (0:ℝ)<Price.low (bin h a hn i) ∧
    (Price.low (bin h a hn i):ℝ)≤rad C (rotate h a i) ∧
    rad C (rotate h a i)≤(Price.high (bin h a hn i):ℝ) ∧
    DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner (rotate h a i)))≤(Price.foot (bin h a hn i):ℝ) ∧
    (Price.foot (bin h a hn i):ℝ)≤228/1000 :=by
  obtain ⟨l,u,v⟩:=(cells hn (rotate h a i)).choose_spec
  obtain ⟨nn,lo,hi,ff,cap⟩:=Price.bins (cell h a hn i)
  refine ⟨by exact_mod_cast nn,le_trans ?_ l,le_trans u ?_,le_trans v ?_,?_⟩
  · exact_mod_cast lo
  · exact_mod_cast hi
  · exact_mod_cast ff
  · change (Price.foot (Price.toBin (cell h a hn i)) : ℝ) ≤ 228 / 1000
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 cap

theorem paid_edge (i : I) :
    (Price.edge (bin h a hn i) (bin h a hn (i+1)):ℝ)≤cost h a hn i-(Price.slope:ℝ)*angle h a i :=by
  let b:=bin h a hn
  obtain ⟨i0,il,iu,ifoot,imax⟩:=bin_real h a hn i
  obtain ⟨j0,jl,ju,jfoot,jmax⟩:=bin_real h a hn (i+1)
  have span:=B16.OwnerCaps.Radial.footprint_edge hn (rotate h a i)
  rw [rotate_next] at span
  apply ((Rat.cast_le (K := ℝ)).2 (Price.edge_bound (b i) (b (i+1)))).trans
  apply B18.K8.EightShell.Price.regular_box Price.slope (Price.low (b i)) (Price.low (b (i+1)))
    (Price.high (b i)) (Price.high (b (i+1))) (Price.width (b i) (b (i+1))) (Price.tag (b i) (b (i+1)))
    hn (rotate h a i) (row hn (rotate h a i)) (row_edge hn _)
    ⟨il,iu⟩ (by rw [rotate_next];exact ⟨jl,ju⟩) _ _ i0 j0
  · unfold Price.width
    push_cast
    exact span.trans (add_le_add ifoot jfoot)
  · unfold Price.width
    push_cast
    change (Price.foot (bin h a hn i) : ℝ) + Price.foot (bin h a hn (i+1)) ≤ 1/2
    linarith only [imax,jmax]

theorem paid_jump (i : I) (hm : i∈marks h a) :
    (Price.cut (bin h a hn i) (bin h a hn (i+2)):ℝ)≤cutCost h a hn i-(Price.slope:ℝ)*double h a i :=by
  let b:=bin h a hn
  obtain ⟨leg,x0,x1,xc,ch,ev⟩:=cut_geometry h a hn i hm
  obtain ⟨l0,l,g,_,_⟩:=bin_real h a hn i
  obtain ⟨r0,r,t,_,_⟩:=bin_real h a hn (i+2)
  obtain ⟨j,θ,z,cr⟩:=edge_window leg (Price.low (b i)) (Price.high (b i)) (Price.low (b (i+2)))
    (Price.high (b (i+2))) Price.slope l0.le r0.le l g r t (by exact_mod_cast Price.products (b i) (b (i+2))) x0 x1 ch
  obtain ⟨_,_,_,ifoot,_⟩:=Price.bins (cell h a hn i)
  obtain ⟨_,_,_,jfoot,_⟩:=Price.bins (cell h a hn (i+2))
  have reach : double h a i≤(Price.foot (b i):ℝ)+Price.foot (b (i+2))+456/1000:=by
    have l' : (DiskCovering.N28.Lower.B17.OneEar.S (cell h a hn i):ℝ)≤Price.foot (b i):=by exact_mod_cast ifoot
    have r' : (DiskCovering.N28.Lower.B17.OneEar.S (cell h a hn (i+2)):ℝ)≤Price.foot (b (i+2)):=by exact_mod_cast jfoot
    linarith only [xc,l',r']
  rcases Price.cut_bound (b i) (b (i+2)) j with bad|bad|bound
  · have h' : (Price.foot (b i):ℝ)+Price.foot (b (i+2))+456/1000<DiskCovering.N28.Lower.B17.OneEar.t j := by
      simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 bad
    linarith only [reach,θ,h']
  · have h' : (4:ℝ) < DiskCovering.N28.Lower.B17.OneEar.lowerBox (Price.low (b i)) (Price.high (b i))
        (Price.low (b (i+2))) (Price.high (b (i+2))) j := by exact_mod_cast bad
    linarith only [h',z,leg.cap]
  · rw [ev]
    have cash := (Rat.cast_le (K := ℝ)).2 bound
    push_cast at cash
    exact cash.trans cr

end
end DiskCovering.N28.Lower.B17.Several
