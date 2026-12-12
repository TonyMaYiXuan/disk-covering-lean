module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Simplex

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Faces.FullFace
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile B16.StarFaceGeometry B18.K9.Shell.Ears.TwoEars.Fan B18.TwoEars.Fan DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

/-- One corner's share of the determinant, its angle price, and its opposite
squared half-edge price, at unit circumradius. The signed determinant coefficient is shared by the three corners. -/
def part (c w k a : ℝ):=c*Real.sin (2*a)/2+k*(1-Real.cos (2*a))/2+w*a

def lifted (c w k a : ℝ):=part c w k a+(|c|+|k|)*a^2
def slope (c w k a : ℝ):=c*Real.cos (2*a)+k*Real.sin (2*a)+w+2*(|c|+|k|)*a

private theorem tangent (c w k x : ℝ) : HasDerivAt (lifted c w k) (slope c w k x) x:=by
  have arg:= (hasDerivAt_id x).const_mul (2:ℝ)
  have s:=(Real.hasDerivAt_sin (2*x)).comp x arg
  have ca:=(Real.hasDerivAt_cos (2*x)).comp x arg
  have p:=((((s.const_mul c).div_const 2).add ((((hasDerivAt_const x (1:ℝ)).sub ca).const_mul k).div_const 2)).add
    ((hasDerivAt_id x).const_mul w)).add (((hasDerivAt_id x).pow 2).const_mul (|c|+|k|))
  convert p using 1 <;> first | rfl | (dsimp only [slope,id_eq];ring)

private theorem convex (c w k : ℝ) : ConvexOn ℝ Set.univ (lifted c w k):=by
  apply MonotoneOn.convexOn_of_deriv convex_univ
  · exact fun x _=>(tangent c w k x).continuousAt.continuousWithinAt
  · exact fun x _=>(tangent c w k x).differentiableAt.differentiableWithinAt
  · intro x _ y _ xy
    rw [(tangent c w k x).deriv,(tangent c w k y).deriv]
    have h : |2*x-2*y|=2*(y-x):=by rw [abs_of_nonpos (by linarith only [xy])];ring
    have a:=Real.abs_cos_sub_cos_le (2*x) (2*y)
    have b:=Real.abs_sin_sub_sin_le (2*x) (2*y)
    rw [h] at a b
    have t:=mul_le_mul_of_nonneg_left a (abs_nonneg c)
    have s:=mul_le_mul_of_nonneg_left b (abs_nonneg k)
    rw [←abs_mul] at s t
    dsimp only [slope]
    linarith only [(abs_le.mp t).2,(abs_le.mp s).2]

theorem interpolate (c w k l d t : ℝ) (t0 : 0≤t) (t1 : t≤1) :
    part c w k (l+t*d)≤(1-t)*part c w k l+t*part c w k (l+d)+(|c|+|k|)*d^2/4:=by
  have p:=(convex c w k).2 (Set.mem_univ l) (Set.mem_univ (l+d)) (sub_nonneg.mpr t1) t0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul,lifted,show (1-t)*l+t*(l+d)=l+t*d by ring] at p
  have sq:=mul_nonneg (mul_nonneg (by positivity : 0≤|c|+|k|) (sq_nonneg d)) (sq_nonneg (t-1/2))
  linarith only [p,sq]

private theorem weighted {p q r x y z cap : ℝ} (px : 0≤p) (qx : 0≤q) (rx : 0≤r) (sum : p+q+r=1)
    (a : x≤cap) (b : y≤cap) (c : z≤cap) : p*x+q*y+r*z≤cap:=by
  have h:=congrArg (fun t : ℝ=>t*cap) sum
  linarith only [mul_le_mul_of_nonneg_left a px,mul_le_mul_of_nonneg_left b qx,mul_le_mul_of_nonneg_left c rx,h]

abbrev node:=B18.K9.Shell.Ears.NinePath.Ring.node
def error (n : ℕ) (c x y z : ℝ):=(3*|c|+|x|+|y|+|z|)*(Real.pi/(n:ℝ))^2/4

/-- The original triangle lies in one of the two elementary triangles in
a lattice parallelogram. Only the three lattice triples of sum n are used. -/
theorem simplex (n : ℕ) (positive : 0<n) (C w u v k l m cap : ℝ)
    (grid : ∀i j h : ℕ,i+j+h=n → part C w k (node n i)+part C u l (node n j)+part C v m (node n h)≤cap)
    {x y z : ℝ} (x0 : 0≤x) (y0 : 0≤y) (z0 : 0≤z) (sum : x+y+z=Real.pi) :
    part C w k x+part C u l y+part C v m z≤cap+error n C k l m:=by
  let d:=Real.pi/(n:ℝ)
  have npos : (0:ℝ)<n:=by exact_mod_cast positive
  have dp : 0<d:=div_pos Real.pi_pos npos
  have locate (a : ℝ) (lo : 0≤a) : ∃i : ℕ,∃p : ℝ,0≤p ∧ p<1 ∧ a=node n i+p*d:=by
    let i:=⌊a/d⌋₊
    have il : (i:ℝ)≤a/d:=Nat.floor_le (div_nonneg lo dp.le)
    have iu : a/d<(i:ℝ)+1:=Nat.lt_floor_add_one _
    exact ⟨i,a/d-i,by linarith only [il],by linarith only [iu],by
      change a=(i:ℝ)*d+(a/d-i)*d
      field_simp [dp.ne']; ring⟩
  obtain ⟨i,a,a0,a1,hx⟩:=locate x x0
  obtain ⟨j,b,b0,b1,hy⟩:=locate y y0
  obtain ⟨s,c,c0,c1,hz⟩:=locate z z0
  have pi : (n:ℝ)*d=Real.pi:=by dsimp only [d];field_simp [npos.ne']
  have sums : (i:ℝ)+j+s+a+b+c=n:=by
    apply mul_right_cancel₀ dp.ne'
    rw [pi,←sum,hx,hy,hz];dsimp only [node,B18.K9.Shell.Ears.NinePath.Ring.node,d];ring
  have small : i+j+s≤n:=by exact_mod_cast (show (i:ℝ)+j+s≤n by linarith only [sums,a0,b0,c0])
  have high : n < i+j+s+3:=by exact_mod_cast (show (n:ℝ) < i+j+s+3 by linarith only [sums,a1,b1,c1])
  have step (i : ℕ) : node n i+d=node n (i+1):=by dsimp only [node,B18.K9.Shell.Ears.NinePath.Ring.node,d];push_cast;ring
  have p:=interpolate C w k (node n i) d a a0 a1.le
  have q:=interpolate C u l (node n j) d b b0 b1.le
  have r:=interpolate C v m (node n s) d c c0 c1.le
  rw [←hx,step] at p;rw [←hy,step] at q;rw [←hz,step] at r
  let f:=fun h=>part C w k (node n h);let g:=fun h=>part C u l (node n h);let L:=fun h=>part C v m (node n h)
  have lattice : (1-a)*f i+a*f (i+1)+((1-b)*g j+b*g (j+1))+((1-c)*L s+c*L (s+1))≤cap:=by
    have which : i+j+s=n ∨ i+j+s+1=n ∨ i+j+s+2=n:=by omega
    rcases which with normal|low|up
    · have eq : (i:ℝ)+j+s=n:=by exact_mod_cast normal
      have az : a=0:=by linarith only [a0,b0,c0,sums,eq]
      have bz : b=0:=by linarith only [a0,b0,c0,sums,eq]
      have cz : c=0:=by linarith only [a0,b0,c0,sums,eq]
      simpa only [az,bz,cz,sub_zero,one_mul,zero_mul,add_zero] using (grid i j s normal)
    · have eq : (i:ℝ)+j+s+1=n:=by exact_mod_cast low
      have abc : a+b+c=1:=by linarith only [sums,eq]
      have pays:=weighted a0 b0 c0 abc (grid (i+1) j s (by omega)) (grid i (j+1) s (by omega)) (grid i j (s+1) (by omega))
      change a*(f (i+1)+g j+L s)+b*(f i+g (j+1)+L s)+c*(f i+g j+L (s+1))≤cap at pays
      rw [show c=1-a-b by linarith only [abc]] at pays ⊢
      linarith only [pays]
    · have eq : (i:ℝ)+j+s+2=n:=by exact_mod_cast up
      have abc : a+b+c=2:=by linarith only [sums,eq]
      have pays:=weighted (sub_nonneg.mpr a1.le) (sub_nonneg.mpr b1.le) (sub_nonneg.mpr c1.le)
        (show 1-a+(1-b)+(1-c)=1 by linarith only [abc]) (grid i (j+1) (s+1) (by omega))
        (grid (i+1) j (s+1) (by omega)) (grid (i+1) (j+1) s (by omega))
      change (1-a)*(f i+g (j+1)+L (s+1))+(1-b)*(f (i+1)+g j+L (s+1))+(1-c)*(f (i+1)+g (j+1)+L s)≤cap at pays
      rw [show c=2-a-b by linarith only [abc]] at pays ⊢
      linarith only [pays]
  dsimp only [f,g,L] at lattice
  change part C w k x+part C u l y+part C v m z≤cap+(3*|C|+|k|+|l|+|m|)*d^2/4
  linarith only [p,q,r,lattice]

variable {n : ℕ} {b : ℝ} (D : RadialStrictVoronoiCover n b)

/-- All three transfers refer to the three original half-edge squares of
the same face, using its actual circumradius, including the R=0 endpoint. -/
theorem face_price (hU : D.rho<upperRadius) (f : D.Face) {x y z : Fin D.m}
    (xf : x∈f.val) (yf : y∈f.val) (zf : z∈f.val) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (N : ℕ) (np : 0<N) (C w u v k l m cap : ℝ)
    (base : max w (max u v)*Real.pi≤cap+error N C k l m)
    (grid : ∀i j h : ℕ,i+j+h=N → part C w k (node N i)+part C u l (node N j)+part C v m (node N h)≤cap) :
    C*area f upperRadius+w*angleAt x f+u*angleAt y f+v*angleAt z f+
      (k*B18.TwoEars.Fan.Zero.sideSq D z y+l*B18.TwoEars.Fan.Zero.sideSq D x z+m*B18.TwoEars.Fan.Zero.sideSq D y x)/4≤cap+error N C k l m:=by
  obtain ⟨R,R0,R1,total,ar,rx,ry,rz⟩:=B18.TwoEars.Fan.Zero.circle_data D hU f xf yf zf xy xz yz
  have X:=angle_domain xf;have Y:=angle_domain yf;have Z:=angle_domain zf
  have cap1:=simplex N np C w u v k l m cap grid X.1 Y.1 Z.1 total
  dsimp only [part] at cap1
  simp only [Real.cos_two_mul_eq_one_sub] at cap1
  have det:=B18.K9.Shell.Ears.NinePath.Ring.determinant total
  let K:=max w (max u v)
  have cap0 : w*angleAt x f+u*angleAt y f+v*angleAt z f≤cap+error N C k l m:=by
    have pa:=mul_le_mul_of_nonneg_right (le_max_left w (max u v)) X.1
    have pb:=mul_le_mul_of_nonneg_right ((le_max_left u v).trans (le_max_right w (max u v))) Y.1
    have pc:=mul_le_mul_of_nonneg_right ((le_max_right u v).trans (le_max_right w (max u v))) Z.1
    have eq:=congrArg (fun h : ℝ=>K*h) total
    dsimp only [K] at eq;linarith only [pa,pb,pc,base,eq]
  have s : R^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ R0 R1 2
  have one:=mul_le_mul_of_nonneg_left cap1 (sq_nonneg R)
  have zero:=mul_le_mul_of_nonneg_left cap0 (sub_nonneg.mpr s)
  have mass:=congrArg (fun a : ℝ=>C*R^2*a) det
  rw [ar,rx,ry,rz]
  linarith only [one,zero,mass]

end
end DiskCovering.N30.Lower.B17.FullStars.Faces.FullFace
