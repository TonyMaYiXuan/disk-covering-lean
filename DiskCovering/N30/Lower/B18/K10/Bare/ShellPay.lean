module

public import DiskCovering.N30.Lower.B18.K10.Bare.Shell
public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Earnings
public import DiskCovering.N30.Lower.B18.K10.Bare.Walk
meta import DiskCovering.N30.Lower.B18.K10.Bare.Shell

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShellPay
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.EighteenFan.OuterPairs B16.StarFaceGeometry K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars K9.Shell.Ears.TwoEars.Fan TwoEars.Fan K9.Shell.Ears.NinePath.Ring
open DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell Circles.B18Actual.TenBareCircleBounds Ears.B18Actual.TenEarRealEdges Ears.B18Actual.TenEarVariance ShellGeometry.B18Actual.TenShellBoundGeometry
open B15.PositiveCells.ShellFan
open scoped BigOperators Classical

def Book := ∀j : Band,tree j 52 (box j)=true

noncomputable section
def mass (s : ℝ):=(Circles.B18Actual.TenBareCircleData.plain.map fun (t,w)=>(w:ℝ)/1000000*DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareCircles.arc (unit t) s).sum

theorem inside_mass (j : Band) {s : ℝ} (pos : 0≤s) (lo : (unit (lowRad j):ℝ)≤s) (hi : s≤(unit (highRad j):ℝ)) :
    mass s≤(shellCharge j:ℝ):=by
  unfold mass shellCharge
  generalize Circles.B18Actual.TenBareCircleData.plain=L
  induction L with
  | nil=>simp
  | cons p tail ih=>
    obtain ⟨t,w⟩:=p
    simp only [List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    exact add_le_add (mul_le_mul_of_nonneg_left (quoted t _ _ pos lo hi) (by positivity)) ih

theorem mass_zero {s : ℝ} (far : 2.126≤s) : mass s=0:=by
  have all : ∀p∈Circles.B18Actual.TenBareCircleData.plain,0<p.1 ∧ p.1≤1125:=by decide
  unfold mass
  generalize Circles.B18Actual.TenBareCircleData.plain=L at all ⊢
  induction L with
  | nil=>simp
  | cons p tail ih=>
    obtain ⟨q,w⟩:=p
    obtain ⟨qp,qc⟩:=all (q,w) List.mem_cons_self
    have small:(q:ℝ)≤1125:=by exact_mod_cast qc
    have positive:(0:ℝ)<q:=by exact_mod_cast qp
    have empty:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareCircles.empty (q:=(unit q:ℝ)) (d:=s)
      (by dsimp [unit];push_cast;positivity) (by dsimp [unit];push_cast;linarith only [small,far])
    simp only [List.map_cons,List.sum_cons,empty,mul_zero,zero_add]
    exact ih (fun p hp=>all p (List.mem_cons_of_mem _ hp))

theorem band_or_far {s : ℝ} (lo:1.586≤s) :
    (∃j : Band,(unit (lowRad j):ℝ)≤s ∧ s≤(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell.radius j:ℝ)) ∨ mass s=0:=by
  by_cases h:s<2.126
  · let j:=⌊500*(s-1.586)⌋₊
    have a:(j:ℝ)≤500*(s-1.586):=Nat.floor_le (by linarith)
    have b:500*(s-1.586)<(j:ℝ)+1:=Nat.lt_floor_add_one _
    have v:(j:ℝ)<270:=by linarith only [a,h]
    refine Or.inl ⟨⟨j,by exact_mod_cast v⟩,?_,?_⟩ <;> dsimp [lowRad,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell.radius,highRad,unit] <;> push_cast <;> linarith only [a,b]
  · exact Or.inr (mass_zero (le_of_not_gt h))

variable {n : Nat} (D : RadialStrictVoronoiCover n Root.radius)
theorem one_edge (book : Book) (j : Band) (i : Fin D.B) (s : Fin D.m)
    (faceOn : Classification.BoundaryFacePrices.face D i∈layer D (Q D) 1) (member : s∈(Classification.BoundaryFacePrices.face D i).val∩Q D)
    (low : shellLength D s≤(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell.radius j:ℝ)) : (add j:ℝ)≤DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.gain D i:=by
  let k:=N D i
  have rhi:DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell.radius j≤2.126:=by
    have v:(j.val:ℚ)≤269:=by exact_mod_cast (show j.val≤269 by omega)
    dsimp [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell.radius,highRad,unit];push_cast;linarith only [v]
  obtain ⟨a,b,ne⟩:=boundary_labels D i
  have physical:=from_face D false (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell.radius j) (by dsimp [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell.radius,highRad,unit];positivity) rhi i k s (Classification.BoundaryFacePrices.face D i)
    faceOn member a b ne low (fun _=>⟨rfl,rfl⟩)
  have angle:edgeTurn D i=turn D i k:=ite_eq_left (Classification.OwnerEdgeGeometry.owner_gap_positive D i).le
  rw [←angle] at physical
  have U:=D.rho_lt.trans radius_lt_upperRadius
  have e:=ordinary_edge D U i
  have dr:=square_gap D U.le i k
  have fq:=original_ordinary D U i
  have foot:∃a b : ℝ,Foot (outerRadius D i) a ∧ Foot (outerRadius D k) b ∧ edgeTurn D i≤a+b+(if false then 0.44 else 0):=by simpa using fq
  obtain ⟨z,_,_,_,_⟩:=e.located
  have fit : K9.Shell.Ears.TwoEars.Fan.Double.Fits (box j) (outerRadius D i) (outerRadius D k) (edgeTurn D i):=by
    dsimp only [K9.Shell.Ears.TwoEars.Fan.Double.Fits, box]
    push_cast
    refine ⟨⟨e.xrange.1,?_⟩,⟨e.yrange.1,?_⟩,z.tx.le,?_⟩
    · exact le_min e.xrange.2 physical.left
    · exact le_min e.yrange.2 physical.right
    · have hs := e.short
      simp only [Bool.false_eq_true, ite_false] at hs
      norm_num at hs ⊢
      exact hs
  have buy:=sound e j physical dr foot 52 _ fit (book j)
  change 7.2*edgeTurn D i-1.415+(add j:ℝ)≤edgeCross D i/(2*upperRadius^2)-bill D (Classification.BoundaryFacePrices.face D i) at buy
  unfold DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.gain amount
  rw [ite_eq_left faceOn]
  linarith only [buy]

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShellPay
