module

public import DiskCovering.N30.Lower.B18.K10.Ears.Directed
public import DiskCovering.N30.Lower.B17.Mothers.OneEarFaces

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius
open scoped BigOperators

abbrev Book (cut : Bool) := ∀i k : Fin 79,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDirected.tree cut i.val k.val 48 (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDirected.box cut i.val k.val)=true

noncomputable section
variable {n : Nat} (D : RadialStrictVoronoiCover n radius)

theorem half (i j : Fin D.B) : Real.sqrt (square D i j)=length (vsub (D.center (O D j)) (D.center (O D i)))/(2*upperRadius):=by
  let t:=length (vsub (D.center (O D j)) (D.center (O D i)))/upperRadius
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have t0 : 0≤t:=div_nonneg (length_nonneg _) U.le
  have wire : square D i j=(t/2)^2:=by dsimp only [square,TwoEars.Fan.Zero.sideSq,t];ring
  rw [wire,Real.sqrt_sq (div_nonneg t0 (by norm_num))]
  dsimp only [t];ring

def flux (i : Fin D.B) := edgeCross D i/(2*upperRadius^2)-chordCapacity (9/20) (Classification.B17Profile.Switch.SeventeenProfile.chord D i)-7.85*edgeTurn D i
def V (j : Fin 4) (i : Fin D.B) := potential j (outerRadius D i)

theorem regular (accepted : Book false) (i : Fin D.B) (j : Fin 3) :
    -1.65146+V D j.succ i-V D j.castSucc (N D i)≤flux D i ∧
    -1.65146+V D j.succ (N D i)-V D j.castSucc i≤flux D i:=by
  let k:=N D i
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have edge:=ordinary_edge D hU i
  have diff:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance.square_gap D hU.le i k
  have rev : (outerRadius D k-outerRadius D i)^2≤81/100:=by
    rw [show (outerRadius D k-outerRadius D i)^2=(outerRadius D i-outerRadius D k)^2 by ring];exact diff
  have H:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance.original_ordinary D hU i
  have feet : ∃a b : ℝ,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance.Foot (outerRadius D i) a ∧ DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance.Foot (outerRadius D k) b ∧
      edgeTurn D i≤a+b+(if false then 0.44 else 0 : ℝ):=by simpa using H
  have reversed : ∃a b : ℝ,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance.Foot (outerRadius D k) a ∧ DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance.Foot (outerRadius D i) b ∧
      edgeTurn D i≤a+b+(if false then 0.44 else 0 : ℝ):=by
    obtain ⟨a,b,F,G,g⟩:=feet;exact ⟨b,a,G,F,by linarith only [g]⟩
  have wire:Real.sqrt (square D i k)=Classification.B17Profile.Switch.SeventeenProfile.chord D i:=half D i k
  have plain : false=false → 7.85*edgeTurn D i-1.65146≤K9.Shell.Ears.NinePath.Retained.wedge D i k-chordCapacity (9/20) (Real.sqrt (square D i k)):=by
    intro _;rw [wire];exact DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOrdinary.ordinary D i
  have L:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDirected.root edge diff feet plain 48 accepted j
  have R:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDirected.root edge.mirror rev reversed plain 48 accepted j
  rw [wire] at L R
  dsimp only [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDirected.ask] at L R
  change 7.85*edgeTurn D i+(-1.65146+V D j.succ i-V D j.castSucc k)≤edgeCross D i/(2*upperRadius^2)-_ at L
  change 7.85*edgeTurn D i+(-1.65146+V D j.succ k-V D j.castSucc i)≤edgeCross D i/(2*upperRadius^2)-_ at R
  dsimp only [flux];constructor <;> linarith only [L,R]

theorem cut_price (accepted : Book true) {i : Fin D.B} {f : Subscribers D} (e : Ear D f.val i) :
    let k:=N D (N D i)
    7.85*(edgeTurn D i+edgeTurn D (N D i))-2.3345-V D 3 i-V D 3 k≤K9.Shell.Ears.NinePath.Retained.wedge D i k-dueAt D (9/20) f.val:=by
  let k:=N D (N D i)
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have edge:=cut_edge D hU e
  have diff:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance.square_gap D hU.le i k
  have F:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarVariance.original_cut D hU i
  have raw:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDirected.root edge diff F (fun h=>by cases h) 48 accepted 0
  have ends:=chord_of_pair D (Finset.mem_filter.mp f.property).2 e.distinct e.endpoints.1 e.endpoints.2
    (out D _) (out D _) upperRadius
  have same:Real.sqrt (square D i k)=normalizedChord D upperRadius (Q D) f.val:=(half D i k).trans ends.symm
  rw [same] at raw
  change 7.85*(edgeTurn D i+edgeTurn D (N D i))+(-2.3345-V D 3 i-V D 3 k)≤K9.Shell.Ears.NinePath.Retained.wedge D i k-dueAt D (9/20) f.val at raw
  linarith only [raw]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal
