module

public import DiskCovering.N30.Lower.B17.Ears.EarOriginal
meta import DiskCovering.N30.Lower.B17.Ears.EarOriginal

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.EarGaps
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.N30.Lower.B17.Ears.EarLens DiskCovering.N30.Lower.B17.Ears.EarOriginal DiskCovering.N30.Lower.B17.Ears.EarTangent DiskCovering.N30.Lower.B17.Ears.EarBox DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open BareCollar.ChordFloor DiskCovering.Geometry.CentralPatch.CentralRootBlock

def hit (j : Fin 17) : Finset (Fin 17) := {j,j+1,j+1+1}
def others (j : Fin 17) := Finset.univ\hit j

private theorem sizes : ∀j : Fin 17,(others j).card=14 ∧ j≠j+1 ∧ j≠j+1+1 ∧ j+1≠j+1+1 := by native_decide

noncomputable section
def tariff (x : ℝ) := 2*charge (2*Real.pi*x)

/-- The omitted fourteen responsibility gaps retain their exact sum. Their
individual values are unrestricted apart from the common physical bound. -/
structure State where
  l : ℝ
  m : ℝ
  h : ℝ
  t : ℝ
  objective : ℝ
  total : l+m+h=t
  sorted : l≤h
  lRange : 0≤l ∧ l≤69967/10^6
  mRange : 0≤m ∧ m≤69967/10^6
  hRange : 0≤h ∧ h≤69967/10^6
  tRange : t≤143634/10^6
  residual : ∀r : Row,r.check=true →
    14*(r.intercept:ℝ)+(r.slope:ℝ)*(1-t)≤2*objective-tariff l-tariff m-tariff h
  frame : Frame
  radius : frame.r≤upperRadius
  cosine : frame.cosine=Real.cos (Real.pi*t)
  sine : frame.sine=Real.sin (Real.pi*t)
  first : frame.A=boundaryPoint (l-t/2)
  last : frame.B=boundaryPoint (t/2-h)

def flip (p : Point) : Point := (p.1,-p.2)
theorem flip_sq (p q : Point) : sqDist (flip p) (flip q)=sqDist p q := by unfold sqDist flip;ring
theorem flip_norm (p : Point) : sqNorm (flip p)=sqNorm p := by unfold sqNorm flip;ring
theorem flip_inj : Function.Injective flip := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only [flip] at h1 h2
  exact Prod.ext h1 (neg_injective h2)
theorem flip_boundary (a : ℝ) : flip (boundaryPoint a)=boundaryPoint (-a) := by
  simp [boundaryPoint,flip,mul_neg,Real.cos_neg,Real.sin_neg]

def reflect (F : Frame) : Frame where
  cosine:=F.cosine
  sine:=F.sine
  X:=flip F.Y
  O:=flip F.O
  Y:=flip F.X
  W:=flip F.W
  A:=flip F.B
  B:=flip F.A
  r:=F.r
  s:=F.s
  r0:=F.r0
  s0:=F.s0
  small:=F.small
  sine0:=F.sine0
  outer_left:=by change sqDist (flip (F.cosine,F.sine)) (flip F.Y)≤_;rw [flip_sq];exact F.outer_right
  outer_right:=by rw [show (F.cosine,F.sine)=flip (F.cosine,-F.sine) by simp [flip],flip_sq];exact F.outer_left
  a_rod:=by rw [flip_sq];exact F.b_rod
  b_rod:=by rw [flip_sq];exact F.a_rod
  x_face:=by rw [flip_sq];exact F.y_face
  o_face:=by rw [flip_sq];exact F.o_face
  y_face:=by rw [flip_sq];exact F.x_face
  a_bisects:=by rw [flip_sq,flip_sq];exact F.b_bisects
  b_bisects:=by rw [flip_sq,flip_sq];exact F.a_bisects
  distinct_left:=flip_inj.ne F.distinct_right
  distinct_right:=flip_inj.ne F.distinct_left
  wall:=by rw [flip_norm];exact F.wall

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=17)
def objective : ℝ := (∑i : Fin 17,tariff (g D hb i))/2

theorem original_residual (j : Fin 17) (hU : D.rho<upperRadius) (r : Row) (ok : r.check=true) :
    14*(r.intercept:ℝ)+(r.slope:ℝ)*(1-(g D hb j+g D hb (j+1)+g D hb (j+1+1)))≤
      2*objective D hb-tariff (g D hb j)-tariff (g D hb (j+1))-tariff (g D hb (j+1+1)) := by
  obtain ⟨num,d01,d02,d12⟩:=sizes j
  have part (v : Fin 17→ℝ) : (∑i∈others j,v i)+v j+v (j+1)+v (j+1+1)=∑i,v i := by
    have h:=Finset.sum_sdiff (Finset.subset_univ (hit j)) (f:=v)
    rw [hit,Finset.sum_insert (show j∉({j+1,j+1+1}:Finset (Fin 17)) by simp [d01,d02]),
      Finset.sum_insert (show j+1∉({j+1+1}:Finset (Fin 17)) by simp [d12]),Finset.sum_singleton] at h
    simpa only [others,hit,add_assoc] using h
  have q:=Finset.sum_le_sum (s:=others j) (fun i _=>r.sound ok
    (by simpa only [show (10:ℝ)^6=1000000 by norm_num] using g_bounds D hb hU i))
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,num,←Finset.mul_sum] at q
  have gsum:=part (g D hb)
  rw [DiskCovering.N30.Lower.B17.Ears.EarOriginal.sum] at gsum
  have bill:=part (fun i=>tariff (g D hb i))
  have htar : 2 * ∑ i ∈ others j, charge (2 * Real.pi * g D hb i) = ∑ i ∈ others j, tariff (g D hb i) := by
    simp only [tariff, Finset.mul_sum]
  rw [htar] at q
  unfold objective
  linear_combination q - (r.slope:ℝ)*gsum + bill

theorem state {j : Fin 17} (L : Located D hb j) (hU : D.rho<upperRadius) :
    ∃S : State,S.objective=objective D hb := by
  let l:=g D hb j
  let m:=g D hb (j+1)
  let h:=g D hb (j+1+1)
  let t:=l+m+h
  have res:=original_residual D hb j hU
  by_cases order:l≤h
  · exact ⟨⟨l,m,h,t,_,rfl,order,g_bounds D hb hU _,g_bounds D hb hU _,g_bounds D hb hU _,
      L.span,res,L.frame,(by rw [L.radius];exact hU.le),L.cosine,L.sine,L.leftSwitch,L.rightSwitch⟩,rfl⟩
  · refine ⟨⟨h,m,l,t,objective D hb,by dsimp [t];ring,(le_of_not_ge order),g_bounds D hb hU _,
      g_bounds D hb hU _,g_bounds D hb hU _,L.span,?_,reflect L.frame,(by change L.frame.r≤upperRadius;rw [L.radius];exact hU.le),L.cosine,L.sine,?_,?_⟩,rfl⟩
    · intro r ok
      have p:=res r ok
      dsimp [t,h,l,m]
      linarith only [p]
    · change flip L.frame.B=_
      rw [L.rightSwitch,flip_boundary]
      congr 1;dsimp [t,h,l,m];ring
    · change flip L.frame.A=_
      rw [L.leftSwitch,flip_boundary]
      congr 1;dsimp [t,h,l,m];ring

theorem physical {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (one : ears M.diagram=1) : ∃S : State,S.objective=objective M.diagram hb := by
  obtain ⟨j,⟨L⟩⟩:=DiskCovering.N30.Lower.B17.Ears.EarOriginal.physical M hm hb one
  exact state M.diagram hb L (M.diagram.rho_lt.trans radius_lt_upperRadius)

end
end DiskCovering.N30.Lower.B17.Ears.EarGaps
