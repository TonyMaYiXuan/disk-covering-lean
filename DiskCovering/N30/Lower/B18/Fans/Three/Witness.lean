module

public import DiskCovering.N30.Lower.B18.Fans.Three.Feet
public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan
open Four.B18Actual.FourFanWalk
open scoped Classical BigOperators
noncomputable section

def middle (A C : Point) : Point:=((A.1+C.1)/2,(A.2+C.2)/2)
def offset (W A S : Point):=vsub W (middle A S)
def legSq (A S : Point):=sqDist A S

/-- One actual face disk containing the two endpoints gives both the
midpoint displacement budget and its radial cross term. -/
theorem endpoint {W A S : Point} {U : ℝ} (a : sqDist W A≤U^2) (s : sqDist W S≤U^2) :
    4*(length (offset W A S))^2+legSq A S≤4*U^2 ∧
    (length W)^2≤U^2+dot A S+2*length (offset W A S)*length S:=by
  have mid : 4*(length (offset W A S))^2+legSq A S=2*sqDist W A+2*sqDist W S:=by
    rw [length_sq];dsimp [sqNorm,sqDist,offset,middle,vsub,legSq];ring
  have inv : (length W)^2=sqDist W S+dot A S+2*dot (offset W A S) S:=by
    rw [length_sq];dsimp [sqNorm,sqDist,dot,offset,middle,vsub];ring
  exact ⟨by linarith only [mid,a,s],by linarith only [inv,s,dot_le_length_mul (offset W A S) S]⟩

theorem mean_le (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : Real.sqrt (a*b)≤(a+b)/2:=by
  have s:=Real.sq_sqrt (mul_nonneg ha hb)
  have non:=Real.sqrt_nonneg (a*b)
  by_contra! bad
  nlinarith only [s,sq_nonneg (a-b),mul_pos (sub_pos.mpr bad) (show 0<Real.sqrt (a*b)+(a+b)/2 by linarith only [ha,hb,bad])]

theorem radial {A W : Point} {U : ℝ} (positive : 0≤U) (rod : sqDist W A≤U^2) :
    length A≤U+length W:=by
  have L : length (vsub A W)≤U:=length_le_of_sq_le positive (by
    change sqDist A W≤_
    rwa [sqDist_swap])
  have k:=length_vsub_triangle A W (0,0)
  have zero (p : Point) : vsub p (0,0)=p:=by ext <;> simp [vsub]
  rw [zero,zero] at k
  linarith only [k,L]

/-- Both intermediate owners are paid by their own three-leg witnesses.
The bound keeps the common shell and the two different witnesses. -/
theorem pair {A B C E S X Y : Point} {U : ℝ} (U0 : 0<U)
    (xa : sqDist X A≤U^2) (xb : sqDist X B≤U^2) (xs : sqDist X S≤U^2)
    (ye : sqDist Y E≤U^2) (yc : sqDist Y C≤U^2) (ys : sqDist Y S≤U^2) :
    let L:=(legSq A S+legSq E S)/2
    let V:=U^2+dot (middle A E) S+length S*Real.sqrt (4*U^2-L)
    0≤4*U^2-L ∧ 0≤V ∧ Real.sqrt (length B*length C)≤U+Real.sqrt V:=by
  let L:=(legSq A S+legSq E S)/2
  let V:=U^2+dot (middle A E) S+length S*Real.sqrt (4*U^2-L)
  let px:=length (offset X A S)
  let py:=length (offset Y E S)
  obtain ⟨xl,xh⟩:=endpoint xa xs
  obtain ⟨yl,yh⟩:=endpoint ye ys
  change 4*px^2+_≤_ at xl
  change 4*py^2+_≤_ at yl
  have combined : (px+py)^2≤4*U^2-L:=by dsimp [L];nlinarith only [xl,yl,sq_nonneg (px-py)]
  have L0 : 0≤4*U^2-L:=(sq_nonneg (px+py)).trans combined
  have sumpos : 0≤px+py:=add_nonneg (length_nonneg _) (length_nonneg _)
  have amount : px+py≤Real.sqrt (4*U^2-L):=by
    apply (sq_le_sq₀ sumpos (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt L0]
  have adjust : 2*dot (middle A E) S=dot A S+dot E S:=by dsimp [middle,dot];ring
  have avg : ((length X)^2+(length Y)^2)/2≤V:=by
    dsimp only [V]
    change _≤U^2+dot A S+2*px*length S at xh
    change _≤U^2+dot E S+2*py*length S at yh
    nlinarith only [xh,yh,adjust,mul_le_mul_of_nonneg_left amount (length_nonneg S)]
  have V0 : 0≤V:=(by positivity : 0≤((length X)^2+(length Y)^2)/2).trans avg
  have r : (length X+length Y)/2≤Real.sqrt V:=by
    apply (sq_le_sq₀ (div_nonneg (add_nonneg (length_nonneg _) (length_nonneg _)) (by norm_num)) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt V0]
    nlinarith only [avg,sq_nonneg (length X-length Y)]
  dsimp only
  refine ⟨L0,V0,?_⟩
  linarith only [mean_le (length B) (length C) (length_nonneg _) (length_nonneg _),
    radial U0.le xb,radial U0.le yc,r]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=interiorSites M.diagram.center) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => width M P whole s

theorem original (size : w=3) :
    let A:=loc M P whole s 0; let B:=loc M P whole s 1; let C:=loc M P whole s 2; let E:=loc M P whole s 3
    let S:=M.diagram.center (P.vertex s)
    let L:=(legSq A S+legSq E S)/2
    let V:=upperRadius^2+dot (middle A E) S+length S*Real.sqrt (4*upperRadius^2-L)
    0≤4*upperRadius^2-L ∧ 0≤V ∧ Real.sqrt (length B*length C)≤upperRadius+Real.sqrt V:=by
  have U0 : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have upper:=pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2
  have rods (k : ℕ) (small : k<w) :
      ∃ W : Point, sqDist W (loc M P whole s k)≤upperRadius^2 ∧
      sqDist W (loc M P whole s (k+1))≤upperRadius^2 ∧ sqDist W (M.diagram.center (P.vertex s))≤upperRadius^2:=by
    let j : Fin w:=⟨k,small⟩
    let f:=atom M P whole s j
    have labels:=(atom_incidence M P whole s j).1
    have one:=idx_at M P whole s small.le
    have two:=idx_at M P whole s (show k+1≤w from small)
    refine ⟨M.diagram.witness f,?_,?_,?_⟩
    · rw [loc,one]
      apply (M.diagram.witness_rods f _).trans upper
      rw [show f.val=_ from labels];simp [left,j]
    · rw [loc,two]
      apply (M.diagram.witness_rods f _).trans upper
      rw [show f.val=_ from labels];simp [right,j]
    · apply (M.diagram.witness_rods f _).trans upper
      rw [show f.val=_ from labels];simp
  obtain ⟨x,xa,xb,xs⟩:=rods 0 (by omega)
  obtain ⟨y,yc,ye,ys⟩:=rods 2 (by omega)
  exact pair U0 xa xb xs ye yc ys

end
end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness
