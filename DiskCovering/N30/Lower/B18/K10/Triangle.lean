module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile B16.StarFaceGeometry K9.Shell.Ears.TwoEars.Fan TwoEars.Fan
open B17.FullStars.Faces.FullFaceGrid
abbrev Index:=Fin 181
structure Weights where
  area : Int
  angle : Fin 3→Int
  edge : Fin 3→Int

def tickAt (j : Index) : Fin 721:=⟨4*j.val,by omega⟩
def axis (r : Weights) (v : Fin 3) := Vector.ofFn (fun i : Index=>tick r.area (r.angle v) (r.edge v) (tickAt i))
def take (i j : Index) : Index:=⟨min j.val (180-i.val),by omega⟩
def last (i j : Index) : Index:=⟨180-i.val-(take i j).val,by omega⟩
def peak (f : Index→Int) := Finset.univ.sup' Finset.univ_nonempty f
def grid (r : Weights) :=
  let x:=axis r 0
  let y:=axis r 1
  let z:=axis r 2
  peak (fun i=>peak fun j=>x.get i+y.get (take i j)+z.get (last i j))
def edgeError (r : Weights) : ℚ:=
  ((3*|r.area|+4*(|r.edge 0|+|r.edge 1|+|r.edge 2|):Int):ℚ)/100000*(Energy.Analytic.GapSimplex.piUpper/180)^2/4
def topAngle (r : Weights) := max (r.angle 0) (max (r.angle 1) (r.angle 2))
def collapsed (r : Weights) : ℚ:=
  (topAngle r:ℚ)/100000*(if 0≤topAngle r then Energy.Analytic.GapSimplex.piUpper else Energy.Analytic.GapSimplex.piLower)
def fare (r : Weights) : ℚ:=max (collapsed r) ((grid r:ℚ)/B17.FullStars.Faces.FullFaceGrid.unit+edgeError r)

theorem at_grid (r : Weights) (i j k : Index) (sum : i.val+j.val+k.val=180) :
    tick r.area (r.angle 0) (r.edge 0) (tickAt i)+tick r.area (r.angle 1) (r.edge 1) (tickAt j)+
      tick r.area (r.angle 2) (r.edge 2) (tickAt k)≤grid r:=by
  let line:=fun (x y : Index)=>(axis r 0).get x+(axis r 1).get (take x y)+(axis r 2).get (last x y)
  have a : line i j≤peak (line i):=Finset.le_sup' (line i) (Finset.mem_univ j)
  have b : peak (line i)≤grid r:=Finset.le_sup' (fun x=>peak (line x)) (Finset.mem_univ i)
  have jEq : take i j=j:=by apply Fin.ext;dsimp [take];omega
  have kEq : last i j=k:=by apply Fin.ext;dsimp [last,take];omega
  simpa only [line,jEq,kEq,axis,Exact.Certificate.FiniteTable.vector_get_ofFn] using a.trans b

noncomputable section
private theorem scaled (i : Index) : B17.FullStars.Faces.FullFace.node 720 (tickAt i).val=B17.FullStars.Faces.FullFace.node 180 i.val:=by
  unfold B17.FullStars.Faces.FullFace.node K9.Shell.Ears.NinePath.Ring.node tickAt
  push_cast
  ring

theorem paid {n : Nat} {b : ℝ} (D : RadialStrictVoronoiCover n b) (hU : D.rho<upperRadius)
    (r : Weights) (f : D.Face) {x y z : Fin D.m} (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (r.area/100000:ℝ)*area f upperRadius+
      (r.angle 0/100000:ℝ)*angleAt x f+(r.angle 1/100000:ℝ)*angleAt y f+(r.angle 2/100000:ℝ)*angleAt z f+
      ((r.edge 0:ℝ)*TwoEars.Fan.Zero.sideSq D z y+(r.edge 1:ℝ)*TwoEars.Fan.Zero.sideSq D x z+(r.edge 2:ℝ)*TwoEars.Fan.Zero.sideSq D y x)/100000≤(fare r:ℝ):=by
  let E:=B17.FullStars.Faces.FullFace.error 180 (r.area/100000:ℝ) (4*r.edge 0/100000:ℝ) (4*r.edge 1/100000:ℝ) (4*r.edge 2/100000:ℝ)
  have error:E≤(edgeError r:ℝ):=by
    have π0:=pow_le_pow_left₀ Real.pi_pos.le Energy.Analytic.GapSimplex.pi_bounds.2.le 2
    have p:=mul_le_mul_of_nonneg_left π0
      (by positivity : 0≤(3*|(r.area:ℝ)|+4*(|(r.edge 0:ℝ)|+|(r.edge 1:ℝ)|+|(r.edge 2:ℝ)|)))
    dsimp [E,B17.FullStars.Faces.FullFace.error,edgeError];push_cast
    simp only [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_of_nonneg (by norm_num : (0:ℝ)≤100000)]
    linarith only [p]
  have boundary:(topAngle r:ℝ)/100000*Real.pi≤(collapsed r:ℝ):=by
    by_cases sign:0≤topAngle r
    · simpa [collapsed,sign] using mul_le_mul_of_nonneg_left Energy.Analytic.GapSimplex.pi_bounds.2.le
        (by positivity : 0≤(topAngle r:ℝ)/100000)
    · have minus:(topAngle r:ℝ)≤0:=by exact_mod_cast (le_of_not_ge sign)
      simpa [collapsed,sign] using mul_le_mul_of_nonpos_left Energy.Analytic.GapSimplex.pi_bounds.1.le
        (div_nonpos_of_nonpos_of_nonneg minus (by norm_num : (0:ℝ)≤100000))
  have endLow : (collapsed r:ℝ)≤(fare r:ℝ):=by exact_mod_cast (le_max_left (collapsed r) _)
  have piece : (grid r:ℝ)/B17.FullStars.Faces.FullFaceGrid.unit+(edgeError r:ℝ)≤(fare r:ℝ):=by
    have h : (grid r:ℚ)/B17.FullStars.Faces.FullFaceGrid.unit+edgeError r≤fare r:=le_max_right _ _
    exact_mod_cast h
  have ends:max (r.angle 0/100000:ℝ) (max (r.angle 1/100000:ℝ) (r.angle 2/100000:ℝ))*Real.pi≤
      (fare r:ℝ)-E+E:=by
    rw [max_div_div_right (by norm_num : (0:ℝ)≤100000),max_div_div_right (by norm_num : (0:ℝ)≤100000),sub_add_cancel]
    simpa [topAngle] using boundary.trans endLow
  have cost' (v : Fin 3) (i : Index) :
      B17.FullStars.Faces.FullFace.part (r.area/100000:ℝ) (r.angle v/100000:ℝ) (4*r.edge v/100000:ℝ) (B17.FullStars.Faces.FullFace.node 180 i.val)≤
      (tick r.area (r.angle v) (r.edge v) (tickAt i):ℝ)/B17.FullStars.Faces.FullFaceGrid.unit:=by
    simpa only [scaled] using B17.FullStars.Faces.FullFaceGrid.cost r.area (r.angle v) (r.edge v) (tickAt i)
  have out:=B17.FullStars.Faces.FullFace.face_price D hU f xf yf zf xy xz yz 180 (by decide) (r.area/100000:ℝ)
    (r.angle 0/100000:ℝ) (r.angle 1/100000:ℝ) (r.angle 2/100000:ℝ)
    (4*r.edge 0/100000:ℝ) (4*r.edge 1/100000:ℝ) (4*r.edge 2/100000:ℝ) ((fare r:ℝ)-E) ends (by
      intro i j k sum
      let I : Index:=⟨i,by omega⟩
      let J : Index:=⟨j,by omega⟩
      let K : Index:=⟨k,by omega⟩
      have h:=at_grid r I J K sum
      have t : ((tick r.area (r.angle 0) (r.edge 0) (tickAt I):ℝ)+
          (tick r.area (r.angle 1) (r.edge 1) (tickAt J):ℝ)+(tick r.area (r.angle 2) (r.edge 2) (tickAt K):ℝ))/
          B17.FullStars.Faces.FullFaceGrid.unit≤(grid r:ℝ)/B17.FullStars.Faces.FullFaceGrid.unit:=div_le_div_of_nonneg_right (by exact_mod_cast h)
            (by norm_num [B17.FullStars.Faces.FullFaceGrid.unit,B17.FullStars.Faces.FullFaceGrid.precision])
      rw [add_div,add_div] at t
      linarith only [cost' 0 I,cost' 1 J,cost' 2 K,t,piece,error])
  change _≤(fare r:ℝ)-E+E at out
  linarith only [out]
end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle
