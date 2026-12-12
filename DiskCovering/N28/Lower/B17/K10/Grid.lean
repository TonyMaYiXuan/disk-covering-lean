module

public import DiskCovering.N28.Lower.B17.K10.Carrier

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K10.TenGrid
open Root (upperRadius)
open Geometry.Basic (InTriangle disk_contains_barycentric length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Classification.ActualCentral DiskCovering.N28.Lower.B17.K10.TenCarrier
open scoped BigOperators

abbrev Parameter:=ℚ × ℚ
structure Triangle where
  a : Parameter
  b : Parameter
  c : Parameter
deriving DecidableEq, Repr

def root : Triangle:=⟨(0,0),(1/2,0),(0,1/2)⟩
def mid (a b : Parameter) : Parameter:=((a.1+b.1)/2,(a.2+b.2)/2)
def child (T : Triangle) (i : Fin 4) : Triangle:=
  let x:=mid T.a T.b
  let y:=mid T.b T.c
  let z:=mid T.c T.a
  ![⟨T.a,x,z⟩,⟨x,T.b,y⟩,⟨z,y,T.c⟩,⟨x,y,z⟩] i
def center (T : Triangle):Parameter:=((T.a.1+T.b.1+T.c.1)/3,(T.a.2+T.b.2+T.c.2)/3)
def radiusAt (a b : Parameter) : ℚ:=
  |(a.1+a.2)-(b.1+b.2)|+|a.1-b.1|+|a.2-b.2|

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
abbrev P (v : Parameter) : Point:=((v.1:ℝ),(v.2:ℝ))
def Contains (T : Triangle) (u v : ℝ):=InTriangle (P T.a) (P T.b) (P T.c) (u,v)

theorem start (F : Cell A) : Contains root F.u F.v :=by
  refine ⟨![1-2*F.u-2*F.v,2*F.u,2*F.v],?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> dsimp <;> linarith [F.mass,F.u_nonneg,F.v_nonneg]
  all_goals norm_num [Fin.sum_univ_succ,P,root]
  all_goals ring

theorem descent {T : Triangle} {u v : ℝ} (h : Contains T u v) : ∃ i, Contains (child T i) u v :=by
  obtain ⟨w,nonneg,sum,x,y⟩:=h
  have p:=nonneg 0
  have q:=nonneg 1
  have r:=nonneg 2
  simp [Fin.sum_univ_succ,P] at sum x y
  have w0 : w 0=1-w 1-w 2:=by linarith
  by_cases a : 1/2≤w 0
  · refine ⟨0,![2*w 0-1,2*w 1,2*w 2],?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> dsimp <;> linarith
    all_goals simp [Fin.sum_univ_succ,child,P,mid]; first | linarith only [sum] | rw [←x,w0]; ring | rw [←y,w0]; ring
  by_cases b : 1/2≤w 1
  · refine ⟨1,![2*w 0,2*w 1-1,2*w 2],?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> dsimp <;> linarith
    all_goals simp [Fin.sum_univ_succ,child,P,mid]; first | linarith only [sum] | rw [←x,w0]; ring | rw [←y,w0]; ring
  by_cases c : 1/2≤w 2
  · refine ⟨2,![2*w 0,2*w 1,2*w 2-1],?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> dsimp <;> linarith
    all_goals simp [Fin.sum_univ_succ,child,P,mid]; first | linarith only [sum] | rw [←x,w0]; ring | rw [←y,w0]; ring
  · refine ⟨3,![1-2*w 2,1-2*w 0,1-2*w 1],?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> dsimp <;> linarith
    all_goals simp [Fin.sum_univ_succ,child,P,mid]; first | linarith only [sum] | rw [←x,w0]; ring | rw [←y,w0]; ring

def affine (F : Cell A) (t : Point):Point:=
  ((1-t.1-t.2)*(d A.root.val).1+t.1*(d F.x).1+t.2*(d F.y).1,
   (1-t.1-t.2)*(d A.root.val).2+t.1*(d F.x).2+t.2*(d F.y).2)

private theorem add_len (a b : Point):length (vadd a b)≤length a+length b:=by
  have sum:=length_vsub_triangle (vadd a b) b (0,0)
  rw [length_vsub_zero,length_vsub_zero,show vsub (vadd a b) b=a by ext <;> simp [vsub,vadd]] at sum
  exact sum

private theorem scale_len (t : ℝ) (a : Point):length (vsmul t a)= |t| * length a:=by
  have e : length (vsmul t a)^2 = (|t| * length a)^2 := by
    rw [length_sq,mul_pow,sq_abs,length_sq]
    unfold vsmul sqNorm
    ring
  nlinarith only [e,length_nonneg (vsmul t a),mul_nonneg (abs_nonneg t) (length_nonneg a)]

/-- Moving between parameter points uses the three rods to the *same* actual
witness, with the origin fixed. The L1 distance in barycentric parameters
therefore costs at most one original disk radius per unit. -/
theorem move (F : Cell A) (hn : NormalizedCover d upperRadius) (m p : Parameter) :
    length (vsub (affine F (P m)) (affine F (P p)))≤(radiusAt m p:ℝ)*upperRadius:=by
  let W:=F.face.witness
  let D:=vsub (d A.root.val) W
  let X:=vsub (d F.x) W
  let Y:=vsub (d F.y) W
  let t:ℝ:=(P p).1+(P p).2-((P m).1+(P m).2)
  let u:ℝ:=(P m).1-(P p).1
  let v:ℝ:=(P m).2-(P p).2
  have near (i : Fin 28) (hi : i∈F.face.val) : length (vsub (d i) W)≤upperRadius:=by
    rw [length_vsub_swap]
    exact length_le_radius_of_sqDist_le hn.covering.1
      (cell_distance_le hn.covering (F.face.witness_mem hn.no_three_collinear i hi))
  have ds : length D ≤ upperRadius := near A.root.val (by rw [F.vertices]; simp)
  have xs : length X ≤ upperRadius := near F.x (by rw [F.vertices]; simp)
  have ys : length Y ≤ upperRadius := near F.y (by rw [F.vertices]; simp)
  have id : vsub (affine F (P m)) (affine F (P p))=
      vadd (vsmul t D) (vadd (vsmul u X) (vsmul v Y)):=by
    ext <;> dsimp [affine,vsub,vadd,vsmul,t,u,v,D,X,Y] <;> ring
  rw [id]
  have a:=add_len (vsmul t D) (vadd (vsmul u X) (vsmul v Y))
  have b:=add_len (vsmul u X) (vsmul v Y)
  rw [scale_len] at a
  rw [scale_len,scale_len] at b
  have idr : (radiusAt m p:ℝ)=|t|+|u|+|v|:=by
    simp only [radiusAt,t,u,v,Rat.cast_add,Rat.cast_sub,Rat.cast_abs]; rw [abs_sub_comm ((m.1:ℝ)+m.2)]
  rw [idr]
  linarith only [a,b,mul_le_mul_of_nonneg_left ds (abs_nonneg t),
    mul_le_mul_of_nonneg_left xs (abs_nonneg u),mul_le_mul_of_nonneg_left ys (abs_nonneg v)]

/-- Checked small cells give the precise physical centroid rod used in a
price. Uniform convexity of the disk transports the bound from its three
parameter vertices to every closed point of the cell. -/
theorem centroid (F : Cell A) (hn : NormalizedCover d upperRadius) {T : Triangle} {R : ℚ}
    (contains : Contains T F.u F.v)
    (rad : ∀ p∈[T.a,T.b,T.c],radiusAt (center T) p≤R) :
    sqNorm (affine F (P (center T)))≤((R:ℝ)*upperRadius)^2:=by
  obtain ⟨w,nonneg,sum,x,y⟩:=contains
  let ps:Fin 3→Parameter:=![T.a,T.b,T.c]
  let z (i : Fin 3):=affine F (P (ps i))
  have rep : (∑ i,w i*(z i).1)=0 ∧ (∑ i,w i*(z i).2)=0 :=by
    simp [Fin.sum_univ_succ,P] at x y sum
    have h0 : w 0=1-w 1-w 2:=by linarith
    have uu:=F.fst
    have vv:=F.snd
    rw [←x,←y,h0] at uu vv
    constructor <;> simp [Fin.sum_univ_succ,z,ps,affine,h0] <;> first | linear_combination uu | linear_combination vv
  have u0:=hn.covering.1
  have bound (i : Fin 3) : sqDist (z i) (affine F (P (center T)))≤((R:ℝ)*upperRadius)^2:=by
    have h:=move F hn (center T) (ps i)
    have m : ps i∈[T.a,T.b,T.c]:=by fin_cases i <;> simp [ps]
    have g : (radiusAt (center T) (ps i):ℝ)≤R:=by exact_mod_cast rad (ps i) m
    have le := h.trans (mul_le_mul_of_nonneg_right g u0)
    rw [length_vsub_swap] at le
    have hsq := pow_le_pow_left₀ (length_nonneg _) le 2
    rw [length_sq] at hsq
    exact hsq
  have h:=disk_contains_barycentric w z (0,0) (affine F (P (center T))) ((R:ℝ)*upperRadius)
    nonneg sum rep.1 rep.2 bound
  simpa [sqDist,sqNorm] using h

end
end DiskCovering.N28.Lower.B17.K10.TenGrid
