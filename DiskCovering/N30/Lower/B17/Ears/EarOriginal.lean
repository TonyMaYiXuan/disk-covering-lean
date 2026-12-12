module

public import DiskCovering.N30.Lower.B17.Ears.EarLens
public import DiskCovering.N30.Lower.Classification.OwnerRealizations
public import DiskCovering.N30.Lower.B17.Ears.EarTangent

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.EarOriginal
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.N30.Lower.B17.Ears.EarLens DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open Classification.OwnerRealizations Classification.OwnerWindows Classification.ShortCaps Classification.ShortSeparator
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=17)
abbrev I := Fin 17
def ix (i : I) : Fin D.B := i.cast hb.symm

theorem nextIx (i : I) : N D (ix D hb i)=ix D hb (i+1) := by
  rw [show N D (ix D hb i)=finRotate D.B (ix D hb i) from DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary _]
  apply Fin.ext
  simp only [ix,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,hb,Fin.val_add,Fin.val_one]

def g (i : I) := gap (turn D hb) i

theorem g_bounds (hU : D.rho<upperRadius) (i : I) : 0≤g D hb i ∧ g D hb i≤69967/10^6 := by
  obtain ⟨lo,hi⟩:=gap_bounds D hb (by decide) hU i
  exact ⟨lo,hi.trans (by norm_num [maxTurn])⟩

theorem sum : (∑ i,g D hb i)=1 := gap_sum D hb (by decide)

theorem advance (i : I) : boundaryPoint (turn D hb i+g D hb i)=D.boundary.switch (ix D hb (i+1)) := by
  change boundaryPoint (turn D hb i+gap (turn D hb) i)=boundaryPoint (turn D hb (i+1))
  unfold gap
  split_ifs
  · rw [show turn D hb i+(turn D hb (i+1)-turn D hb i+1)=turn D hb (i+1)+1 by ring]
    unfold boundaryPoint
    simp [mul_add,Real.cos_add_two_pi,Real.sin_add_two_pi]
  · congr 1; ring

theorem advance_lift (u : ℝ) (i : I) (h : boundaryPoint u=D.boundary.switch (ix D hb i)) :
    boundaryPoint (u+g D hb i)=D.boundary.switch (ix D hb (i+1)) := by
  have eq:=congrArg (rotatePoint (g D hb i)) h
  change rotatePoint _ (boundaryPoint u)=rotatePoint _ (boundaryPoint (turn D hb i)) at eq
  rw [rotatePoint_boundaryPoint,rotatePoint_boundaryPoint] at eq
  exact eq.trans (advance D hb i)

private theorem rotate_sq (b : ℝ) (p q : Point) : sqDist (rotatePoint b p) (rotatePoint b q)=sqDist p q := by
  change sqNorm (vsub (rotatePoint b p) (rotatePoint b q))=sqNorm (vsub p q)
  rw [rotatePoint_vsub,sqNorm_rotatePoint]

private theorem rotate_ne (b : ℝ) {p q : Point} (h : p≠q) : rotatePoint b p≠rotatePoint b q := by
  intro e
  have k:=rotate_sq b p q
  rw [e] at k
  have s : sqDist p q=0:=by simpa only [sqDist,sub_self,zero_pow (by decide : 2≠0),add_zero] using k.symm
  apply h
  apply Prod.ext <;> unfold sqDist at s <;> nlinarith only [s,sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]

structure Located (j : I) where
  frame : Frame
  cosine : frame.cosine=Real.cos (Real.pi*(g D hb j+g D hb (j+1)+g D hb (j+1+1)))
  sine : frame.sine=Real.sin (Real.pi*(g D hb j+g D hb (j+1)+g D hb (j+1+1)))
  leftSwitch : frame.A=boundaryPoint (g D hb j-(g D hb j+g D hb (j+1)+g D hb (j+1+1))/2)
  rightSwitch : frame.B=boundaryPoint ((g D hb j+g D hb (j+1)+g D hb (j+1+1))/2-g D hb (j+1+1))
  radius : frame.r=D.rho
  span : g D hb j+g D hb (j+1)+g D hb (j+1+1)≤143634/10^6

theorem from_face {f : D.Face} {j : I} (hU : D.rho<upperRadius) (ear : Ear D f (ix D hb (j+1))) :
    Nonempty (Located D hb j) := by
  let i:=ix D hb (j+1)
  let k:=ix D hb (j+1+1)
  let e:=ix D hb (j+1+1+1)
  have nk:N D i=k:=nextIx D hb _
  have ne:N D k=e:=nextIx D hb _
  let F:=face D i
  have Xmem:O D i∈F.val:=(boundary_labels D i).1
  have Omem:O D k∈F.val:=nk ▸ (boundary_labels D i).2.1
  have Ymem:O D e∈F.val:=by rw [←ne,show F=face D k from (nk ▸ ear.same).symm];exact (boundary_labels D k).2.1
  let W:=D.witness F
  let X:=D.center (O D i)
  let O':=D.center (O D k)
  let Y:=D.center (O D e)
  let l:=g D hb j
  let m:=g D hb (j+1)
  let h:=g D hb (j+1+1)
  let t:=l+m+h
  let u:=turn D hb j
  let mid:=u+t/2
  let loc:=rotatePoint (-mid)
  let s:=length (vsub W O')
  have ss : sqDist W O'=s^2:=(slen W O').symm
  have sx : sqDist W X=s^2:=(D.witness_equal_distance F Xmem Omem).trans ss
  have sy : sqDist W Y=s^2:=(D.witness_equal_distance F Ymem Omem).trans ss
  have dataL:boundaryPoint u=D.boundary.switch (ix D hb j):=rfl
  have dataA:boundaryPoint (u+l)=D.boundary.switch i:=advance D hb j
  have dataB:boundaryPoint (u+l+m)=D.boundary.switch k:=advance_lift D hb _ _ dataA
  have dataR:boundaryPoint (u+t)=D.boundary.switch e:=by
    rw [show u+t=u+l+m+h by dsimp only [t];ring]
    exact advance_lift D hb _ _ dataB
  have aL : sqDist (boundaryPoint u) X≤D.rho^2:=by
    rw [dataL,show X=D.center (O D (N D (ix D hb j))) by rw [nextIx]]
    exact (Incident.after (D:=D) _).bound
  have aR : sqDist (boundaryPoint (u+t)) Y≤D.rho^2:=by rw [dataR];exact (D.anchor_rods e).2
  have la:=within D.radius_nonneg aL
  have ry:=within D.radius_nonneg aR
  have wx:=D.witness_rod_length F Xmem
  have wy:=D.witness_rod_length F Ymem
  have sR:=D.witness_rod_length F Omem
  have tl:=g_bounds D hb hU j
  have tm:=g_bounds D hb hU (j+1)
  have th:=g_bounds D hb hU (j+1+1)
  change 0≤l ∧ l≤_ at tl
  change 0≤m ∧ m≤_ at tm
  change 0≤h ∧ h≤_ at th
  have pos:0≤t:=by dsimp [t];linarith
  have upper:t<21/100:=by dsimp [t];linarith
  have four : length (vsub (boundaryPoint u) (boundaryPoint (u+t)))≤4*D.rho:=by
    have a:=length_vsub_triangle (boundaryPoint u) X W
    have b:=length_vsub_triangle W Y (boundaryPoint (u+t))
    have c:=length_vsub_triangle (boundaryPoint u) W (boundaryPoint (u+t))
    rw [length_vsub_swap X W] at a
    rw [length_vsub_swap Y (boundaryPoint (u+t))] at b
    change length (vsub W X)≤D.rho at wx
    change length (vsub W Y)≤D.rho at wy
    linarith only [la,ry,wx,wy,a,b,c]
  have cape:=DiskCovering.Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length 4 upperRadius (LengthBand.four.cap : ℝ) D.rho u (u+t)
    (by norm_num [Classification.OwnerWindows.LengthBand.cap]) (by norm_num [Classification.OwnerWindows.LengthBand.cap]) hU.le (by linarith)
    (by norm_num [Classification.OwnerWindows.LengthBand.cap]; linarith) (by norm_num [Classification.OwnerWindows.LengthBand.cap]; linarith) four (margin .four)
  have cape' : u + t - u ≤ 143634 / 10 ^ 6 := by
    norm_num [Classification.OwnerWindows.LengthBand.cap] at cape; linarith only [cape]
  have sin0 : 0≤Real.sin (Real.pi*t):=Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le pos)
    (by nlinarith only [mul_nonneg Real.pi_pos.le (show 0≤1-t by linarith)])
  have first : loc (boundaryPoint u)=(Real.cos (Real.pi*t),-Real.sin (Real.pi*t)) := by
    change rotatePoint (-mid) (boundaryPoint u)=_
    rw [rotatePoint_boundaryPoint]
    unfold boundaryPoint;dsimp only [mid];rw [show 2*Real.pi*(u+ -(u+t/2))= -(Real.pi*t) by ring,Real.cos_neg,Real.sin_neg]
  have last : loc (boundaryPoint (u+t))=(Real.cos (Real.pi*t),Real.sin (Real.pi*t)):=by
    change rotatePoint (-mid) (boundaryPoint (u+t))=_
    rw [rotatePoint_boundaryPoint]
    unfold boundaryPoint;dsimp only [mid];rw [show 2*Real.pi*(u+t+ -(u+t/2))=Real.pi*t by ring]
  let A:=D.boundary.switch i
  let B:=D.boundary.switch k
  have aO : sqDist A O'≤D.rho^2:=by rw [show O'=D.center (O D (N D i)) by rw [nk]];exact (Incident.after (D:=D) i).bound
  have bO : sqDist B O'≤D.rho^2:=(D.anchor_rods k).2
  have aMid : sqDist A X=sqDist A O':=by rw [show O'=D.center (O D (N D i)) by rw [nk]];exact D.boundary.switch_equidistant i
  have bMid : sqDist B Y=sqDist B O':=by rw [show Y=D.center (O D (N D k)) by rw [ne]];exact (D.boundary.switch_equidistant k).symm
  let G : Frame := {
    cosine:=Real.cos (Real.pi*t),sine:=Real.sin (Real.pi*t)
    X:=loc X,O:=loc O',Y:=loc Y,W:=loc W,A:=loc A,B:=loc B,r:=D.rho,s:=s
    r0:=D.radius_nonneg,s0:=length_nonneg _,small:=sR,sine0:=sin0
    outer_left:=by rw [←first,rotate_sq];exact aL
    outer_right:=by rw [←last,rotate_sq];exact aR
    a_rod:=by rw [rotate_sq];exact aO
    b_rod:=by rw [rotate_sq];exact bO
    x_face:=by rw [rotate_sq];exact sx
    o_face:=by rw [rotate_sq];exact ss
    y_face:=by rw [rotate_sq];exact sy
    a_bisects:=by simpa only [loc,rotate_sq] using aMid
    b_bisects:=by simpa only [loc,rotate_sq] using bMid
    distinct_left:=rotate_ne _ (D.distinct.ne (nk ▸ (boundary_labels D i).2.2))
    distinct_right:=rotate_ne _ (D.distinct.ne (ne ▸ (boundary_labels D k).2.2).symm)
    wall:=by rw [sqNorm_rotatePoint];exact (D.radial_wall _).le }
  have hspan : g D hb j+g D hb (j+1)+g D hb (j+1+1)≤143634/10^6 := by
    change t ≤ _; linarith only [cape']
  have hA : loc A = boundaryPoint (g D hb j-(g D hb j+g D hb (j+1)+g D hb (j+1+1))/2) := by
    change rotatePoint (-mid) A=_
    rw [show A=boundaryPoint (u+l) from dataA.symm,rotatePoint_boundaryPoint]
    congr 1;dsimp only [mid,t,l,m,h];ring
  have hB : loc B = boundaryPoint ((g D hb j+g D hb (j+1)+g D hb (j+1+1))/2-g D hb (j+1+1)) := by
    change rotatePoint (-mid) B=_
    rw [show B=boundaryPoint (u+l+m) from dataB.symm,rotatePoint_boundaryPoint]
    congr 1;dsimp only [mid,t,l,m,h];ring
  exact ⟨⟨G,rfl,rfl,hA,hB,rfl,hspan⟩⟩

theorem physical {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=30) (hB : M.diagram.B=17)
    (one : ears M.diagram=1) : ∃j : I,Nonempty (Located M.diagram hB j) := by
  let G:=M.diagram
  have hu:=G.rho_lt.trans radius_lt_upperRadius
  obtain ⟨A⟩:=Mothers.OneEar.exists_cut G (mixed_span_seventeen G hB hm.le hu) M.root one
  let j:I:=A.i.cast hB-1
  have eq:ix G hB (j+1)=A.i:=by dsimp [ix,j];simp
  exact ⟨j,from_face G hB hu (eq.symm ▸ A.link)⟩

end
end DiskCovering.N30.Lower.B17.Ears.EarOriginal
