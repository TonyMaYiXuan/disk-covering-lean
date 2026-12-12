module

public import DiskCovering.N29.Lower.B17.K10.Single.PairSurface
public import DiskCovering.Geometry.Circle.EqualRadiusBisector
meta import DiskCovering.N29.Lower.B17.K10.Single.PairSurface

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Seam
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (outside)
open Geometry.Basic (blend cross dot length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource
open Geometry.Basic.OrthogonalPhase B17Unit22.SecondFrontier DiskCovering.N29.Lower.Classification.OriginalArea Geometry.Circle.EqualRadiusBisector
open scoped BigOperators Classical
noncomputable section

theorem turn_dot (e u v:Point) : cross e u*cross e v+dot e u*dot e v=sqNorm e*dot u v:=by
  dsimp [cross,dot,sqNorm];ring

theorem between {a b owner inside outside z:Point} (ownerRight:orient b a owner>0)
    (ia:sqDist inside a=sqDist inside b) (oa:sqDist outside a=sqDist outside b)
    (same:sqDist outside a=sqDist outside owner) (cheap:sqDist inside a≤sqDist inside owner)
    (place:∃ t∈Set.Ioc (0:ℝ) 1,z=blend t outside inside) :
    0≤cross (vsub b a) (vsub inside z) ∧ 0≤cross (vsub b a) (vsub z outside):=by
  let e:=vsub b a;let u:=vsub inside outside;let v:=vsub owner a
  have orth:dot e u=0:=by dsimp [e,u,vsub,dot];dsimp [sqDist] at ia oa;nlinarith only [ia,oa]
  have side:cross e v<0:=by dsimp [e,v,vsub,cross];dsimp [orient,vsub,cross] at ownerRight;nlinarith only [ownerRight]
  have cheap':dot u v≤0:=by dsimp [u,v,vsub,dot];dsimp [sqDist] at cheap same;nlinarith only [cheap,same]
  have identity:=turn_dot e u v;rw [orth,zero_mul,add_zero] at identity
  have sigma:0≤cross e u:=by
    by_contra! neg
    have bad:=mul_pos_of_neg_of_neg neg side
    have pos:sqNorm e≥0:=by dsimp [sqNorm];positivity
    linarith only [identity,bad,mul_nonpos_of_nonneg_of_nonpos pos cheap']
  obtain ⟨t,hr,rfl⟩:=place
  have ln:cross (vsub b a) (vsub inside (blend t outside inside))=t*cross e u:=by dsimp [blend,cross,vsub,e,u];ring
  have rn:cross (vsub b a) (vsub (blend t outside inside) outside)=(1-t)*cross e u:=by dsimp [blend,cross,vsub,e,u];ring
  rw [ln,rn];exact ⟨mul_nonneg hr.1.le sigma,mul_nonneg (sub_nonneg.mpr hr.2) sigma⟩

theorem oriented_disk {x y z w:Point} {sg c:ℝ} (unit:sg^2=1) (sign:0≤sg*orient x y z)
    (lo:0<sqDist x y) (cover:(1/4+c^2)*sqDist x y≥1) (c0:0≤c)
    (ex:sqDist w x=sqDist w y) (ez:sqDist w x=sqDist w z) (budget:sqDist w x≤1) :
    let e:=vsub y x;let a:=vsub z (middle x y)
    sqNorm a-sqDist x y/4-2*c*sg*cross e a≤0:=by
  let e:=vsub y x;let a:=vsub z (middle x y);let b:=normal x y w;let D:=sqDist x y
  have dd:sqNorm e=D:=by dsimp [e,D,sqNorm,sqDist,vsub];ring
  have orth:dot e b=0:=by dsimp [e,b,normal,middle,dot,vsub];dsimp [sqDist] at ex;nlinarith only [ex]
  have side:0≤sg*cross e a:=by
    have eq:cross e a=orient x y z:=by dsimp [e,a,middle,cross,orient,vsub];ring
    rwa [eq]
  have p:sqNorm b+D/4=sqDist w x:=by dsimp [b,D,normal,middle,sqNorm,vsub,sqDist];dsimp [sqDist] at ex;nlinarith only [ex]
  have q:sqNorm a-D/4=2*dot b a:=by dsimp [a,b,D,normal,middle,sqNorm,vsub,sqDist,dot];dsimp [sqDist] at ex ez;nlinarith only [ex,ez]
  have xy:=turn_dot e b a;rw [dd,orth,zero_mul,add_zero] at xy
  have bb:=turn_dot e b b;rw [dd,orth,zero_mul,add_zero] at bb
  have self:dot b b=sqNorm b:=by dsimp [dot,sqNorm];ring
  rw [self] at bb
  have capped:sqNorm b≤c^2*D:=by dsimp only [D] at *;nlinarith only [p,budget,cover]
  have zz:(sg*cross e b)^2≤(c*D)^2:=by
    rw [mul_pow,unit,one_mul];nlinarith only [bb,mul_le_mul_of_nonneg_left capped lo.le]
  have sb:sg*cross e b≤c*D:= (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg c0 lo.le)).mp (by simpa only [sq_abs] using zz))
  have fee:=mul_le_mul_of_nonneg_right sb side
  have one:sg*cross e b*(sg*cross e a)=cross e b*cross e a:=by calc
    _=sg^2*(cross e b*cross e a):=by ring
    _=_:=by rw [unit,one_mul]
  rw [one,xy] at fee
  have low:dot b a≤c*sg*cross e a:=by
    apply le_of_mul_le_mul_left (a:=D) _ lo
    nlinarith only [fee]
  change sqNorm a-D/4-2*c*sg*cross e a≤0;linarith only [q,low]

/-- Both triangles have the same deep chord. Each opposed vertex is in the
extreme unit circle on its own side of that chord. -/
theorem opposed {x y j k w v:Point} (d0:0<sqDist x y) (dotCap:dot x y≤1/2)
    (plus:0≤orient x y j) (minus:orient x y k≤0)
    (wx:sqDist w x=sqDist w y) (wj:sqDist w x=sqDist w j) (wc:sqDist w x≤1)
    (vx:sqDist v x=sqDist v y) (vk:sqDist v x=sqDist v k) (vc:sqDist v x≤1) :
    sqNorm j+sqNorm k≤10:=by
  let D:=sqDist x y;let e:=vsub y x;let m:=middle x y
  have h:sqNorm (normal x y w)+D/4=sqDist w x:=by
    dsimp [normal,middle,sqNorm,sqDist,vsub,D];dsimp [sqDist] at wx;nlinarith only [wx]
  have nw:0≤sqNorm (normal x y w):=by dsimp [sqNorm];positivity
  have d4:D≤4:=by linarith only [wc,h,nw]
  let c:=Real.sqrt ((1-D/4)/D)
  have cs:c^2=(1-D/4)/D:=Real.sq_sqrt (div_nonneg (by linarith only [d4]) d0.le)
  have cost:(1/4+c^2)*D=1:=by
    have nz : D≠0 := d0.ne'
    rw [cs]
    field_simp [nz]
    ring
  have c0:0≤c:=Real.sqrt_nonneg _
  have observe {z w:Point} {s:ℝ} (unit:s^2=1) (left:0≤s*orient x y z)
      (eq:sqDist w x=sqDist w y) (same:sqDist w x=sqDist w z) (cap:sqDist w x≤1):
      let center:Point:=(m.1-s*c*e.2,m.2+s*c*e.1);length z≤1+length center:=by
    let p:Point:=(m.1-s*c*e.2,m.2+s*c*e.1)
    have sep:=oriented_disk unit left d0 cost.ge c0 eq same cap
    have dd:sqDist z p=sqNorm (vsub z m)-2*c*s*cross e (vsub z m)+c^2*D:=by
      calc
        _=sqNorm (vsub z m)-2*c*s*cross e (vsub z m)+s^2*c^2*D:=by dsimp [p,m,e,vsub,cross,sqDist,sqNorm,middle,D];ring
        _=_:=by rw [unit,one_mul]
    have fit:sqDist z p≤1:=by
      change sqNorm (vsub z m)-D/4-2*c*s*cross e (vsub z m)≤0 at sep
      nlinarith only [sep,dd,cost]
    have tri:=length_vsub_triangle z p (0,0)
    have zero (x : Point) : vsub x (0,0)=x := by simp [vsub]
    rw [zero,zero] at tri
    have t:length (vsub z p)≤1:=Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le zero_le_one (by simpa only [one_pow] using fit)
    exact tri.trans (add_le_add t (le_refl (length p)))
  let a:Point:=(m.1-c*e.2,m.2+c*e.1)
  let b:Point:=(m.1+c*e.2,m.2-c*e.1)
  have jle:length j≤1+length a:=by simpa only [one_mul] using observe (s:=1) (by norm_num) (by simpa using plus) wx wj wc
  have kle:length k≤1+length b:=by
    have same : (m.1-(-1:ℝ)*c*e.2,m.2+(-1:ℝ)*c*e.1)=b := by
      dsimp only [b]
      apply Prod.ext <;> dsimp <;> ring
    simpa only [same] using observe (s:=-1) (by norm_num) (by simpa using minus) vx vk vc
  have sum: sqNorm a+sqNorm b=2+2*dot x y:=by
    have id:sqNorm a+sqNorm b=2*dot x y+D/2+2*c^2*D:=by dsimp [a,b,e,m,middle,sqNorm,dot,D,sqDist,vsub];ring
    nlinarith only [id,cost]
  have sq: (length a)^2+(length b)^2≤3:=by rw [length_sq,length_sq,sum];linarith only [dotCap]
  have best:length a+length b≤5/2:=by
    have h2:(length a+length b)^2≤(5/2:ℝ)^2:=by nlinarith only [sq,sq_nonneg (length a-length b)]
    exact (sq_le_sq₀ (add_nonneg (length_nonneg _) (length_nonneg _)) (by norm_num)).mp h2
  have lo:=pow_le_pow_left₀ (length_nonneg _) jle 2
  have hi:=pow_le_pow_left₀ (length_nonneg _) kle 2
  rw [←length_sq,←length_sq];nlinarith only [lo,hi,best,sq]

variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem positive (W:Drawn C) (f:Face):0<value W.V (named C.key f):=by
  rw [W.area,area,dite_eq_left (originalFace C f).property]
  have pos:=W.positive (originalFace C f)
  change 0<orient (p d _) (p d _) (p d _)/2
  unfold p;rw [scaled_orient]
  exact div_pos (mul_pos (sq_pos_of_pos (by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q] : (0:ℝ)<DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q)) pos) (by norm_num)

theorem in_pair (W:Drawn C) (f:Face) (a b:Node) (ha:a∈verts (named C.key f)) (hb:b∈verts (named C.key f)):
    sqDist (W.V (faceNode f)) (W.V a)=sqDist (W.V (faceNode f)) (W.V b):=by
  exact le_antisymm ((W.legs f a ha).2 _ (node_index.2.2.2.2.2.2 C.key f b hb))
    ((W.legs f b hb).2 _ (node_index.2.2.2.2.2.2 C.key f a ha))

theorem anchorSides (W:Drawn C) (j:Slot10) (f:Core) (hit:deepSide C j f) :
    let e:=vsub (W.V (shellNode (j+1))) (W.V (shellNode j));let z:=W.V (crossNode j)
    0≤cross e (vsub (W.V (faceNode (faceCore f))) z) ∧ 0≤cross e (vsub z (W.V (faceNode (faceSide j)))):=by
  have membership:∀ k:Cell,∀ i:Slot10,∀ g:Core,directFace k i g→
    shellNode i∈verts (named k (faceCore g)) ∧ shellNode (i+1)∈verts (named k (faceCore g)):=by native_decide
  have out:∀ k:Cell,∀ i:Slot10,named k (faceSide i)=(shellNode (i+1),shellNode i,ownerNode i):=by native_decide
  have ⟨a,b⟩:=membership C.key j f hit
  have ho:=out C.key j
  have o0:ownerNode j∈verts (named C.key (faceSide j)):=by rw [ho];simp [verts]
  have a0:shellNode j∈verts (named C.key (faceSide j)):=by rw [ho];simp [verts]
  have b0:shellNode (j+1)∈verts (named C.key (faceSide j)):=by rw [ho];simp [verts]
  have orient:=positive W (faceSide j);rw [ho] at orient
  have cap:(ownerNode j).val<22:=lt_trans (node_index.1 j).1 (by decide)
  apply between (owner:=W.V (ownerNode j)) (by dsimp only [value] at orient;linarith)
    (in_pair W _ _ _ a b) (in_pair W _ _ _ a0 b0) (in_pair W _ _ _ a0 o0)
    ((W.legs _ _ a).2 _ cap) (W.crosses j f hit).2.2.2.2.2
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Seam
