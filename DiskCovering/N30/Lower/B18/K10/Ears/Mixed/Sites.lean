module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Height
public import DiskCovering.N30.Lower.B18.K10.Ears.Attached

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq sqDist_pos sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan K9.Shell.Ears.NinePath K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.TwoEars
open K9.Shell.Ears.TwoEars.Fan TwoEars.Fan Fans.Three.B18Actual.ThreeFanOriginal Fans.Four.B18Actual.FourFanWalk Fans.Three.B18Actual.ThreeFanFrame Fans.Three.B18Actual.ThreeFanWitness Fans.Three.B18Actual.ThreeFanMetric
open scoped BigOperators Classical
noncomputable section

theorem polar_join {A B C : Point} {e f : ℝ} (b0:0<length B)
    (ce:cross A B=length A*length B*Real.sin e) (de:dot A B=length A*length B*Real.cos e)
    (cf:cross B C=length B*length C*Real.sin f) (df:dot B C=length B*length C*Real.cos f) :
    cross A C=length A*length C*Real.sin (e+f) ∧ dot A C=length A*length C*Real.cos (e+f):=by
  have pa:(length B)^2*cross A C=dot A B*cross B C+cross A B*dot B C:=by
    rw [length_sq];dsimp [dot,cross,sqNorm];ring
  have pb:(length B)^2*dot A C=dot A B*dot B C-cross A B*cross B C:=by
    rw [length_sq];dsimp [dot,cross,sqNorm];ring
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 b0.ne')
    rw [pa,ce,de,cf,df,Real.sin_add];ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 b0.ne')
    rw [pb,ce,de,cf,df,Real.cos_add];ring

structure Original (A B C S : Point) (z θ V : ℝ) where
  x : ℝ
  h : ℝ
  heightB : ℝ
  xpos : 0<x
  outerLegs : x^2+h^2≤4
  diskHeight : h≤1+heightB/2+min (Real.sqrt (1-sqDist A B/4)) (Real.sqrt (1-sqDist B C/4))
  middle : 2*x*heightB=cross A C-cross A B-cross B C
  chord : 4*x^2=sqDist A C
  endpoints : V=cross A C/2-x*h
  shell : 0≤θ ∧ θ≤2*Real.pi
  angles : Fans.Three.B18Actual.ThreeFanAngles.Geometry x z h θ

private theorem four {X A S : Point} (a:sqDist X A≤1) (s:sqDist X S≤1) : legSq A S≤4:=by
  have h:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk (by norm_num : (0:ℝ)≤1) (by simpa using a) (by simpa using s)
  have sq:=pow_le_pow_left₀ (length_nonneg _) h 2
  rw [length_sq] at sq
  exact sq.trans (by norm_num)

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => width M P whole s

def center (k : Nat):=Fans.Three.B18Actual.ThreeFanOriginal.norm (loc M P whole s k)
def site:=Fans.Three.B18Actual.ThreeFanOriginal.norm (M.diagram.center (P.vertex s))
def total := (∑k∈Finset.range w,(cross (loc M P whole s k) (loc M P whole s (k+1))/(2*upperRadius^2)-areaAt M P whole s k))

theorem witness (k : Nat) (h:k<w) :
    ∃X : Point,sqDist X (center M P whole s k)≤1 ∧ sqDist X (center M P whole s (k+1))≤1 ∧ sqDist X (site M P s)≤1:=by
  let j : Fin w:=⟨k,h⟩
  let f:=atom M P whole s j
  have inc:=(atom_incidence M P whole s j).1
  have l:=idx_at M P whole s h.le
  have r:=idx_at M P whole s (show k+1≤w from h)
  have bound (v:Fin M.diagram.m) (mem:v∈f.val):sqDist (Fans.Three.B18Actual.ThreeFanOriginal.norm (M.diagram.witness f)) (Fans.Three.B18Actual.ThreeFanOriginal.norm (M.diagram.center v))≤1:=by
    have U:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
    rw [scale_dist,div_le_one (sq_pos_of_pos U)]
    exact (M.diagram.witness_rods f mem).trans (pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2)
  refine ⟨Fans.Three.B18Actual.ThreeFanOriginal.norm (M.diagram.witness f),?_,?_,?_⟩
  · dsimp only [center,loc];rw [l];apply bound;rw [show f.val=_ from inc];simp [Classification.EighteenFan.OuterPairs.left,j]
  · dsimp only [center,loc];rw [r];apply bound;rw [show f.val=_ from inc];simp [Classification.EighteenFan.OuterPairs.right,j]
  · apply bound;rw [show f.val=_ from inc];simp

theorem physical (hb : M.diagram.B=18) (few : ears D≤1) (cnt : Planar.B18Actual.RunGeometry.steps M P whole s=3) (two : w=2) :
    let A:=center M P whole s 0
    let B:=center M P whole s 1
    let C:=center M P whole s 2
    let S:=site M P s
    Nonempty (Original A B C S (length (vsub A S)*length (vsub C S))
      (totalAngle M P whole s w) (total M P whole s)):=by
  let A:=center M P whole s 0
  let B:=center M P whole s 1
  let C:=center M P whole s 2
  let S:=site M P s
  let z:=length (vsub A S)*length (vsub C S)
  let θ:=totalAngle M P whole s w
  let g:=Planar.B18Actual.RunGeometry.first M P s
  have first:idx M P whole s 0=g:=by
    rw [idx_at M P whole s (k:=0) (Nat.zero_le _)];exact first_serial M P whole s
  have last:idx M P whole s 2=path D g 3:=by
    rw [←two,idx_at M P whole s le_rfl,Planar.B18Actual.RunGeometry.serial_at M P whole few s _ le_rfl]
    change path D g (Planar.B18Actual.RunGeometry.steps M P whole s)=_;rw [cnt]
  have distinct : path D g 3≠g:=by
    intro same
    have clash:=path_injOn D g (k:=4) (by omega)
      (Finset.mem_range.mpr (by decide : 3<4)) (Finset.mem_range.mpr (by decide : 0<4)) same
    omega
  have diff : loc M P whole s 2≠loc M P whole s 0:=by
    dsimp only [loc];rw [last,first]
    exact M.diagram.normalizedCover.distinct.ne (M.diagram.boundary.owner_injective.ne distinct)
  have gap : 0<sqDist C A:=by
    dsimp only [C,A,center];rw [scale_dist];exact div_pos (sqDist_pos diff) (by norm_num [upperRadius,upperRadiusQ])
  have nonzero : 0<length (vsub C A):=by
    have eq:(length (vsub C A))^2=sqDist C A:=length_sq _
    nlinarith only [eq,gap,length_nonneg (vsub C A)]
  let F:=frame S nonzero
  obtain ⟨X,xa,xb,xs⟩:=witness M P whole s 0 (by omega)
  obtain ⟨Y,yb,yc,ys⟩:=witness M P whole s 1 (by omega)
  have height:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedHeight.shared F xa xb xs yb yc ys
  have legs:legSq A S≤4 ∧ legSq C S≤4:=⟨four xa xs,four yc ys⟩
  have used:=(budget F legs).2.1
  have start:=represented (DiskCovering.Geometry.Basic.VectorAngle.lengths_pos_of_cross_pos (atom_data M P whole s (by omega : 0<w)).1).1
  have walk:=star_turn M P whole s (by omega) w le_rfl
  rw [two] at walk
  have forms:=Fans.Four.B18Actual.FourFanEnds.components start walk
  have orientEq : orient S A C=z*Real.sin θ:=by
    change cross (vsub (Fans.Three.B18Actual.ThreeFanOriginal.norm _) (Fans.Three.B18Actual.ThreeFanOriginal.norm _)) (vsub (Fans.Three.B18Actual.ThreeFanOriginal.norm _) (Fans.Three.B18Actual.ThreeFanOriginal.norm _))=_
    dsimp only [z,A,C,S,center,site,θ]
    rw [scale_sub,scale_sub,scale_cross,scale_length,scale_length,two]
    change cross (vec M P whole s 0) (vec M P whole s 2)/upperRadius^2=_
    rw [forms.2];dsimp only [vec];ring
  have dotEq : dot (vsub A S) (vsub C S)=z*Real.cos θ:=by
    dsimp only [z,A,C,S,center,site,θ]
    rw [scale_sub,scale_sub,scale_dot,scale_length,scale_length,two]
    change dot (vec M P whole s 0) (vec M P whole s 2)/upperRadius^2=_
    rw [forms.1];dsimp only [vec];ring
  have lens:=product_lens F legs rfl dotEq
  have chord : 4*F.a^2=sqDist A C:=by
    change _=sqNorm (vsub A C)
    rw [←norm_coords F.e F.unit (vsub A C),sub_coords,F.left,F.right]
    dsimp [vsub,sqNorm];ring
  have raw : orient S A C=orient (M.diagram.center (P.vertex s)) (loc M P whole s 0) (loc M P whole s 2)/upperRadius^2:=by
    dsimp only [A,C,S,site,center,orient];rw [scale_sub,scale_sub,scale_cross]
  have amount : total M P whole s=cross A C/2-F.a*F.h:=by
    have halfOrient : F.a*F.h=orient S A C/2:=by rw [(data F).2.1];ring
    rw [total,telescope M P whole s w le_rfl,two,halfOrient,raw]
    dsimp only [A,C,center]
    rw [scale_cross];ring
  exact ⟨⟨F.a,F.h,(coords F.e B).2+F.c,F.a0,used,height.2,height.1,chord,amount,
    angle_cap M P whole s,⟨F.a0.le,lens.1,lens.2.1,(data F).2.1.symm.trans orientEq,lens.2.2.1,lens.2.2.2⟩⟩⟩

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites
