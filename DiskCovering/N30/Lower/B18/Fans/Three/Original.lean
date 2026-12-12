module

public import DiskCovering.N30.Lower.B18.Fans.Three.Bounds
public import DiskCovering.N30.Lower.B18.Fans.Three.Projection

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanOriginal
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq vsmul vsub)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan
open Four.B18Actual.FourFanWalk DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanFrame DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness K9.Shell.Ears.TwoEars.Fan TwoEars.Fan DiskCovering.Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section

def norm (p : Point):=vsmul (1/upperRadius) p

theorem scale_length (p : Point) : length (norm p)=length p/upperRadius:=by
  rw [norm,length_vsmul_nonneg _ _ (by norm_num [upperRadius,upperRadiusQ])];ring

theorem scale_sub (p q : Point) : vsub (norm p) (norm q)=norm (vsub p q):=by
  apply Prod.ext <;> dsimp [norm,vsmul,vsub] <;> ring

theorem scale_dist (p q : Point) : sqDist (norm p) (norm q)=sqDist p q/upperRadius^2:=by
  rw [norm,norm,sqDist_vsmul];ring

theorem scale_dot (p q : Point) : dot (norm p) (norm q)=dot p q/upperRadius^2:=by
  dsimp [dot,norm,vsmul];ring

theorem scale_cross (p q : Point) : cross (norm p) (norm q)=cross p q/upperRadius^2:=by
  dsimp [cross,norm,vsmul];ring

theorem scale_mean (p q : Point) : Real.sqrt (length (norm p)*length (norm q))=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanFeet.meanRadius p q:=by
  have U0 : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  rw [scale_length,scale_length,show length p/upperRadius*(length q/upperRadius)=length p*length q/upperRadius^2 by ring]
  rw [Real.sqrt_div (mul_nonneg (length_nonneg _) (length_nonneg _)),Real.sqrt_sq U0.le]
  rfl

/-- Geometric hypotheses extracted below from the original three consecutive
ordinary subscribers. The middle owner radii are linked to the very same shell
and the very same pair of end witnesses used in the area comparison. -/
structure Live (A B C E S : Point) (d θ : ℝ) : Prop where
  dpos : 0<d
  dup : d≤1.32
  theta : 0≤θ ∧ θ≤2*Real.pi
  left : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤length A ∧ length A≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)
  right : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤length E ∧ length E≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)
  crossEq : cross A E=length A*length E*Real.sin d
  dotEq : dot A E=length A*length E*Real.cos d
  shellCross : orient S A E=length (vsub A S)*length (vsub E S)*Real.sin θ
  shellDot : dot (vsub A S) (vsub E S)=length (vsub A S)*length (vsub E S)*Real.cos θ
  legs : sqDist A S≤4 ∧ sqDist E S≤4
  footprints : ∃ e m k : ℝ, Ears.B18Actual.TwoEars.Fan.Single.Foot (Real.sqrt (length A*length E)) e ∧
    Ears.B18Actual.TwoEars.Fan.Single.Foot (Real.sqrt (length B*length C)) m ∧
    Ears.B18Actual.TwoEars.Fan.Single.Foot (Real.sqrt (length B*length C)) k ∧ d≤2*e+2*m+2*k
  middleRadii :
    let L:=(legSq A S+legSq E S)/2
    let V:=1+dot (middle A E) S+length S*Real.sqrt (4-L)
    0≤4-L ∧ 0≤V ∧ Real.sqrt (length B*length C)≤1+Real.sqrt V

  bisectors : ∀(l t : ℝ),0<l → 0≤t → l^2≤legSq A S → l^2≤legSq E S →
    (cross A S)^2+(cross E S)^2≤2*t^2*l^2 →
    let L:=(legSq A S+legSq E S)/2
    let V:=1+dot (middle A E) S+t*Real.sqrt (4-L)
    0≤V ∧ Real.sqrt (length B*length C)≤1+Real.sqrt V

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=interiorSites M.diagram.center) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => width M P whole s

theorem three_width (count : Planar.B18Actual.RunGeometry.steps M P whole s=3) (ordinary : ∀j,jump M P whole s j=1) : w=3:=by
  rw [Planar.B18Actual.RunGeometry.sum_steps] at count
  simpa only [ordinary,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] using count

theorem from_ring (few : ears D≤1) (count : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (ordinary : ∀j,jump M P whole s j=1) :
    let p:=loc M P whole s
    let i:=Planar.B18Actual.RunGeometry.first M P s
    let d:=∑k∈Finset.range 3,edgeTurn D (path D i k)
    Live (norm (p 0)) (norm (p 1)) (norm (p 2)) (norm (p 3)) (norm (M.diagram.center (P.vertex s)))
      d (totalAngle M P whole s w):=by
  let p:=loc M P whole s
  let i:=Planar.B18Actual.RunGeometry.first M P s
  let d:=∑k∈Finset.range 3,edgeTurn D (path D i k)
  let θ:=totalAngle M P whole s w
  let S:=M.diagram.center (P.vertex s)
  have size:=three_width M P whole s count ordinary
  have U0 : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have Ur : M.diagram.rho<upperRadius:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have qq : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius:=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]
  have eq (k : ℕ) (hk : k≤3) : idx M P whole s k=path D i k:=by
    have fit : k≤w:=by omega
    rw [idx_at M P whole s fit,Planar.B18Actual.RunGeometry.serial_at M P whole few s k fit]
    congr 1
    unfold Planar.B18Actual.RunGeometry.offset
    trans ∑_j∈Finset.range k,(1:ℕ)
    · apply Finset.sum_congr rfl
      intro j hj
      have good : j<w:=(Finset.mem_range.mp hj).trans_le fit
      simp only [Planar.B18Actual.RunGeometry.cost,dite_eq_left good,ordinary]
    · simp
  have point_ (k : ℕ) (hk : k≤3) : p k=point D i k:=by dsimp only [p,loc,point];rw [eq k hk]
  have adj (k : ℕ) : VoronoiAdjacent M.diagram.center (P.vertex s) (O D (idx M P whole s k)):=Planar.B18Actual.RunGeometry.serial_edge M P whole s _
  have sep : Bridge D i (path D i 3):=⟨P.vertex s,originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem s)).1,
    by have h := (adj 0).symm; rw [eq 0 (by decide)] at h; exact h,
    by have h := adj 3; rw [eq 3 (by decide)] at h; exact h⟩
  have close:=Classification.ShortSeparator.no_jump D Ur (by decide : 3≤11) sep
  unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» DiskCovering.Geometry.Basic.SignedAngle.turn at close
  rw [←Finset.sum_div] at close
  have de : d=DiskCovering.Geometry.Basic.SignedAngle.value (p 0) (p 3):=by
    rw [point_ 0 (by decide),point_ 3 (by decide)]
    simpa only [d,edgeTurn,point,path_step] using (div_left_inj₀ (by positivity : 2*Real.pi≠0)).mp close
  have gp (k : ℕ) : 0<edgeTurn D (path D i k):=by
    have q:=Classification.OwnerEdgeGeometry.owner_gap_positive D (path D i k)
    rw [edgeTurn,DiskCovering.Geometry.Basic.SignedAngle.value,ite_eq_left q.le]
    exact (DiskCovering.Geometry.Basic.VectorAngle.angle_pos_lt_pi_of_cross_pos q).1
  have d0 : 0<d:=Finset.sum_pos (fun k _=>gp k) (Finset.nonempty_range_iff.mpr (by decide))
  have d1 : d≤1.32:=calc
    _≤∑_k∈Finset.range 3,(0.44:ℝ):=Finset.sum_le_sum (fun k _=>by
      linarith only [(abs_le.mp (outer_gap D Ur (path D i k))).2])
    _=1.32:=by norm_num
  have radii (k : ℕ) : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤length (norm (p k)) ∧ length (norm (p k))≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by
    rw [scale_length,qq,le_div_iff₀ U0,show (1/upperRadius-1)*upperRadius=1-upperRadius by field_simp [U0.ne']]
    refine ⟨(sub_le_sub_left Ur.le 1).trans (boundary_center_far M.diagram.covering (M.diagram.boundary.owner_boundary _)),?_⟩
    apply (div_le_div_iff_of_pos_right U0).mpr
    apply (sq_le_sq₀ (length_nonneg _) (by norm_num)).mp
    rw [length_sq]; dsimp only [p, loc]; nlinarith only [M.diagram.radial_wall (O D (idx M P whole s k)),sq_nonneg M.diagram.rho]
  have cap:=angle_cap M P whole s
  have start:=represented (lengths_pos_of_cross_pos (atom_data M P whole s (by omega : 0<w)).1).1
  have last:=star_turn M P whole s (by omega) w le_rfl
  rw [size] at last
  have cost:=Four.B18Actual.FourFanEnds.components start last
  have ro (k : ℕ) (hk : k<w) :
      ∃ W : Point, sqDist W (norm (p k))≤1 ∧ sqDist W (norm (p (k+1)))≤1 ∧ sqDist W (norm S)≤1 ∧
      sqDist W (norm (p k))=sqDist W (norm S) ∧ sqDist W (norm (p (k+1)))=sqDist W (norm S):=by
    let j : Fin w:=⟨k,hk⟩
    let f:=atom M P whole s j
    have labels:=(atom_incidence M P whole s j).1
    have e:=idx_at M P whole s hk.le
    have f':=idx_at M P whole s (show k+1≤w from hk)
    have bound (v : Fin M.diagram.m) (hv : v∈f.val) : sqDist (norm (M.diagram.witness f)) (norm (M.diagram.center v))≤1:=by
      rw [scale_dist,div_le_one (sq_pos_of_pos U0)]
      exact (M.diagram.witness_rods f hv).trans (pow_le_pow_left₀ M.diagram.radius_nonneg Ur.le 2)
    have tie (u v : Fin M.diagram.m) (hu : u∈f.val) (hv : v∈f.val) :
        sqDist (norm (M.diagram.witness f)) (norm (M.diagram.center u))=sqDist (norm (M.diagram.witness f)) (norm (M.diagram.center v)):=by
      rw [scale_dist,scale_dist]
      exact congrArg (fun x : ℝ=>x/upperRadius^2) (le_antisymm ((M.diagram.witness_nearest f hu).2 v) ((M.diagram.witness_nearest f hv).2 u))
    refine ⟨norm (M.diagram.witness f),?_,?_,?_,?_,?_⟩
    · dsimp only [p,loc];rw [e];apply bound;rw [show f.val=_ from labels];simp [left,j]
    · dsimp only [p,loc];rw [f'];apply bound;rw [show f.val=_ from labels];simp [right,j]
    · apply bound;rw [show f.val=_ from labels];simp
    · dsimp only [p,loc];rw [e];apply tie <;> rw [show f.val=_ from labels] <;> simp [left,j]
    · dsimp only [p,loc];rw [f'];apply tie <;> rw [show f.val=_ from labels] <;> simp [right,j]
  obtain ⟨X,xa,xb,xs,xEqual,_⟩:=ro 0 (by omega)
  obtain ⟨Y,yc,ye,ys,_,yEqual⟩:=ro 2 (by omega)
  have rod {z c t : Point} (a : sqDist z c≤1) (b : sqDist z t≤1) : sqDist c t≤4:=by
    have L:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk (by norm_num : (0:ℝ)≤1) (by simpa using a) (by simpa using b)
    dsimp only [Energy.SupportCapacity.SupportCapacityGeometry.edgeLength] at L
    have power:=pow_le_pow_left₀ (length_nonneg _) L 2
    rw [length_sq] at power
    dsimp only [sqDist]; norm_num at power; exact power
  dsimp only [d, p, i] at de
  dsimp only [p] at point_
  refine ⟨d0,d1,cap,radii 0,radii 3,?_,?_,?_,?_,⟨rod xa xs,rod ye ys⟩,?_,?_,?_⟩
  · rw [scale_cross,scale_length,scale_length,de,DiskCovering.Geometry.Basic.SignedAngle.cross_value];ring
  · rw [scale_dot,scale_length,scale_length,de,DiskCovering.Geometry.Basic.SignedAngle.gram_value];ring
  · change cross (vsub (norm (p 0)) (norm S)) (vsub (norm (p 3)) (norm S))=_
    rw [scale_sub,scale_sub,scale_cross,scale_length,scale_length]
    change cross (vec M P whole s 0) (vec M P whole s 3)/upperRadius^2=_
    rw [cost.2,size]; dsimp only [vec,p,S]; ring
  · rw [scale_sub,scale_sub,scale_dot,scale_length,scale_length]
    change dot (vec M P whole s 0) (vec M P whole s 3)/upperRadius^2=_
    rw [cost.1,size]; dsimp only [vec,p,S]; ring
  · obtain ⟨e,m,k,ep,mp,kp,bill⟩:=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanFeet.switches D i
    refine ⟨e,m,k,?_,?_,?_,?_⟩
    · rw [scale_mean,point_ 0 (by decide),point_ 3 (by decide)];exact ep
    · rw [scale_mean,point_ 1 (by decide),point_ 2 (by decide)];exact mp
    · rw [scale_mean,point_ 1 (by decide),point_ 2 (by decide)];exact kp
    · simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
      simpa only [point,path_step,edgeTurn] using bill
  · simpa only [one_pow,mul_one] using DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness.pair (by norm_num : (0:ℝ)<1)
      (by simpa using xa) (by simpa using xb) (by simpa using xs)
      (by simpa using ye) (by simpa using yc) (by simpa using ys)

  · intro l t l0 t0 left right det
    exact DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanProjection.pair xa xb xs ye yc ys xEqual yEqual l0 t0 left right det

end
end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanOriginal
