module

public import DiskCovering.N28.Lower.B17.Sectors.PriceLegs
public import DiskCovering.N28.Lower.B17.Sectors.Coarse
public import DiskCovering.N28.Lower.B17.FourCutActual

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Sectors.Price
open Root (upperRadius)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax DiskCovering.N28.Lower.B17.FanSpan
open B16.OwnerCaps.Radial (rad)
open DiskCovering.N28.Lower.B17.FourCut (row row_edge)
open DiskCovering.N28.Lower.B17.OneEar (cells)
open DiskCovering.N28.Lower.B17.Several (I cell angle cost cutCost double marks cut_geometry)
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}
variable (h : C.count=17) (a : Fin C.count) (hn : NormalizedCover d upperRadius)

def bin (i : I):=toBin (cell h a hn i)
theorem bin_real (i : I) :
    (0:ℝ)<low (bin h a hn i) ∧
    (low (bin h a hn i):ℝ)≤rad C (rotate h a i) ∧
    rad C (rotate h a i)≤(high (bin h a hn i):ℝ) ∧
    DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner (rotate h a i)))≤(foot (bin h a hn i):ℝ) ∧
    (foot (bin h a hn i):ℝ)≤228/1000 :=by
  obtain ⟨l,u,v⟩:=(cells hn (rotate h a i)).choose_spec
  obtain ⟨nn,lo,hi,ff,cap⟩:=bins (cell h a hn i)
  refine ⟨by exact_mod_cast nn,le_trans ?_ l,le_trans u ?_,le_trans v ?_,?_⟩
  · exact_mod_cast lo
  · exact_mod_cast hi
  · exact_mod_cast ff
  · change (foot (toBin (cell h a hn i)) : ℝ) ≤ 228 / 1000
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 cap

theorem paid_edge (s : Span) (i : I) :
    (ordinary s (bin h a hn i) (bin h a hn (i+1)):ℝ)≤cost h a hn i-((slope s):ℝ)*angle h a i :=by
  let b:=bin h a hn
  obtain ⟨i0,il,iu,ifoot,imax⟩:=bin_real h a hn i
  obtain ⟨j0,jl,ju,jfoot,jmax⟩:=bin_real h a hn (i+1)
  have span:=B16.OwnerCaps.Radial.footprint_edge hn (rotate h a i)
  rw [rotate_next] at span
  apply ((Rat.cast_le (K := ℝ)).2 (ordinary_bound s (b i) (b (i+1)))).trans
  apply B18.K8.EightShell.Price.regular_box (slope s) (low (b i)) (low (b (i+1))) (high (b i)) (high (b (i+1)))
    (width (b i) (b (i+1))) (tangent (b i) (b (i+1))) hn (rotate h a i) (row hn (rotate h a i)) (row_edge hn _)
    ⟨il,iu⟩ (by rw [rotate_next];exact ⟨jl,ju⟩) _ _ i0 j0
  · unfold width
    push_cast
    exact span.trans (add_le_add ifoot jfoot)
  · unfold width
    push_cast
    change (foot (bin h a hn i):ℝ) + foot (bin h a hn (i+1)) ≤ 1/2
    linarith only [imax,jmax]

theorem paid_jump (s : Span) (i : I) (mem : i∈marks h a) :
    (jump s (band (bin h a hn i) (bin h a hn (i+2))):ℝ)≤cutCost h a hn i-(slope s:ℝ)*double h a i:=by
  obtain ⟨leg,zl,zh,reach,sq,eq⟩:=cut_geometry h a hn i mem
  obtain ⟨i0,il,_,_,_⟩:=bin_real h a hn i
  obtain ⟨_,jl,_,_,_⟩:=bin_real h a hn (i+2)
  have js:(0:ℝ)≤low (bin h a hn (i+2)) := (bin_real h a hn (i+2)).1.le
  have x:double h a i≤(width (bin h a hn i) (bin h a hn (i+2)):ℝ)+cap:=by
    have p:(DiskCovering.N28.Lower.B17.OneEar.S (cell h a hn i):ℝ)≤foot (bin h a hn i):=by exact_mod_cast (bins (cell h a hn i)).2.2.2.1
    have q:(DiskCovering.N28.Lower.B17.OneEar.S (cell h a hn (i+2)):ℝ)≤foot (bin h a hn (i+2)):=by exact_mod_cast (bins (cell h a hn (i+2))).2.2.2.1
    unfold width cap;push_cast;linarith only [reach,p,q]
  rw [eq]
  exact one_leg s _ _ leg zl zh x (mul_le_mul il jl js (i0.le.trans il))
    (by rw [sq];linarith only [sq_nonneg (rad C (rotate h a i)-rad C (rotate h a (i+2)))])

private theorem root_foot (s : Span) :
    turn a (span s)≤(width (bin h a hn 0) (bin h a hn (span s:I)):ℝ)+((span s-1:Nat):ℝ)*cap:=by
  let f (j : Fin C.count):ℝ:=foot (toBin (cells hn j).choose)
  have one (j : Fin C.count):delta C j≤f j+f (C.next j):=by
    apply (B16.OwnerCaps.Radial.footprint_edge hn j).trans
    apply add_le_add
    all_goals exact (cells hn _).choose_spec.2.2.trans ((Rat.cast_le (K := ℝ)).2 (bins (cells hn _).choose).2.2.2.1)
  have high (j : Fin C.count):2*f j≤(cap:ℝ):=by
    have q : f j ≤ 228/1000 := by
      change (foot (toBin (cells hn j).choose):ℝ) ≤ 228/1000
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).2 (bins (cells hn j).choose).2.2.2.2
    unfold cap;push_cast;linarith only [q]
  have price (n : Nat):turn a (n+1)≤f a+f (visit a (n+1))+(n:ℝ)*cap:=by
    induction n with
    | zero=>simpa [turn,visit] using one a
    | succ n ih=>
      rw [turn_succ,visit_succ a (n+1)]
      have q:=one (visit a (n+1))
      push_cast;linarith only [ih,q,high (visit a (n+1))]
  have first:(f a)=foot (bin h a hn 0):=by simp [f,bin,DiskCovering.N28.Lower.B17.Several.cell,DiskCovering.N28.Lower.B17.OneEar.rotate_zero]
  let j:I:=⟨span s,by dsimp [span];omega⟩
  have same:(span s:I)=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have last:(f (visit a (span s)))=foot (bin h a hn (span s:I)):=by
    rw [same,show visit a (span s)=rotate h a j from visit_rotate h a j];rfl
  have q:=price (span s-1)
  rw [Nat.sub_add_cancel (show 1≤span s by dsimp [span];omega),first,last] at q
  simpa only [width,Rat.cast_add] using q

private theorem lens (o p x : Point) :
    let z:=sqDist o p/4
    let w:=(sqDist o x+sqDist p x)/2
    z≤w ∧ (faceArea p x o)^2≤z*(w-z):=by
  dsimp only
  constructor
  · dsimp [sqDist];nlinarith only [sq_nonneg (o.1+p.1-2*x.1),sq_nonneg (o.2+p.2-2*x.2)]
  · have eq:16*(faceArea p x o)^2+(sqDist o x-sqDist p x)^2=
        sqDist o p*(2*(sqDist o x+sqDist p x)-sqDist o p):=by dsimp [faceArea,cross,sqDist];ring
    nlinarith only [eq,sq_nonneg (sqDist o x-sqDist p x)]

theorem root_price (s : Span) (x : Fin 28) (l r : DiskCovering.N28.Lower.B17.FourCut.Leg)
    (xs : l.squared=sqDist (node a 0) (point (d x))) (ys : r.squared=sqDist (node a (span s)) (point (d x))) :
    (root s (band (bin h a hn (span s:I)) (bin h a hn 0)):ℝ)≤B16.OwnerCaps.edge a (span s)-
      (slope s:ℝ)*turn a (span s)-faceArea (node a (span s)) (point (d x)) (node a 0)+(2*A-l.area-r.area):=by
  let m:=span s
  let j:I:=⟨m,by dsimp [m,span];omega⟩
  have je:(m:I)=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have right:rotate h a (span s:I)=visit a m:=by rw [je];exact (visit_rotate h a j).symm
  let q:=rad C a*rad C (visit a m)
  let θ:=turn a m
  have zl:0≤θ:=Finset.sum_nonneg (fun i _=>(DiskCovering.N28.Lower.B17.FanSpan.gap hn (visit a i)).1)
  have zh:=short hn a (by dsimp [m,span];omega : m≤6) x (xs ▸ l.cap) (ys ▸ r.cap)
  obtain ⟨w,P⟩:=phase hn a
  have p:=P 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at p
  obtain ⟨crossing,dist⟩:=B16.OwnerCaps.Radial.pair_polar p (P m)
  have coord:B16.OwnerCaps.edge a m=q*Real.sin θ/2:=congrArg (·/2) crossing
  have z:q*(Real.sin (θ/2))^2≤sqDist (node a 0) (node a m)/4:=by
    change _≤sqDist (point (d (C.owner a))) (point (d (C.owner (visit a m))))/4
    rw [dist];dsimp [q,θ];nlinarith only [sq_nonneg (rad C a-rad C (visit a m))]
  obtain ⟨zw,hh⟩:=lens (node a 0) (node a m) (point (d x))
  rw [←xs,←ys] at zw hh
  obtain ⟨p0,pl,_,_,_⟩:=bin_real h a hn 0
  obtain ⟨p1,pr,_,_,_⟩:=bin_real h a hn (span s:I)
  rw [DiskCovering.N28.Lower.B17.OneEar.rotate_zero] at pl
  rw [right] at pr
  rw [band_comm,coord]
  exact two_leg s _ _ l r zl zh (root_foot h a hn s) (mul_le_mul pl pr p1.le (p0.le.trans pl)) z
    (div_nonneg (Geometry.Radial.RadialCapCore.sqDist_nonneg _ _) (by norm_num)) zw hh

end
end DiskCovering.N28.Lower.B17.Sectors.Price
