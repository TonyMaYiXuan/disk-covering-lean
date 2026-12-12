module

public import DiskCovering.N29.Lower.Classification.FullAnnulusPhysical
public import DiskCovering.N29.Lower.Classification.OriginalOwnerAdvance
public import DiskCovering.Geometry.Circle.EqualRadiusBisector

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm sqNorm_nonneg vadd vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.OriginalArea Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

/-- The five scalar coordinates are the true half chord squared, the outward
handover and circumcenter ordinates, and the two coordinates of the third site.
Lengths remain in the original unit-disk scale. -/
theorem scalar {a t u x y r k : ℝ} (rp : 0<r) (k3 : 3≤k) (cap : 1≤k*r)
    (a0 : 0≤a) (t0 : 0≤t) (y0 : y≤0)
    (seam : a+t^2≤r^2) (circ : a+u^2≤r^2)
    (third : x^2+(y-u)^2=a+u^2) (wall : r^2+(a+t^2)≤2*t) :
    x^2+(y+t)^2+k*(a+t^2)≤(1+k)*r^2 := by
  let h:=Real.sqrt (r^2-a)
  have hs : h^2=r^2-a := Real.sq_sqrt (by nlinarith only [seam,sq_nonneg t])
  have hp : 0≤h := Real.sqrt_nonneg _
  have hr : h≤r := (sq_le_sq₀ hp rp.le).mp (by linarith only [a0,hs])
  have th : t≤h := (sq_le_sq₀ t0 hp).mp (by linarith only [seam,hs])
  have uh : -h≤u := by
    by_contra! z
    have m:=mul_pos (show 0< -u-h by linarith only [z]) (show 0< -u+h by linarith only [z,hp])
    nlinarith only [circ,hs,m]
  have inn : x^2+(y+h)^2≤r^2 := by
    nlinarith only [third,hs,mul_nonpos_of_nonneg_of_nonpos (show 0≤u+h by linarith only [uh]) y0]
  have yl : -r≤y+h := by
    by_contra! no
    nlinarith only [inn,sq_nonneg x,mul_pos (show 0< -r-(y+h) by linarith only [no]) (show 0<r-(y+h) by linarith only [rp,no])]
  have tside := mul_nonneg (sub_nonneg.mpr th) (show 0≤r+(y+h) by linarith only [yl])
  have bound : x^2+(y+t)^2≤(r+h-t)^2 := by nlinarith only [inn,tside]
  have mid := mul_nonneg (sub_nonneg.mpr th) (show 0≤2*r-h-t by linarith only [th,hr])
  have radial : r^2≤(1-r)*t+r*h := by nlinarith only [wall,hs,mid]
  have mul:=mul_nonneg (sub_nonneg.mpr cap) t0
  have paid : r≤(k-1)*t+h := (mul_le_mul_iff_left₀ rp).mp (by nlinarith only [radial,mul])
  have diff:=mul_nonneg (show 0≤k-3 by linarith only [k3]) (sub_nonneg.mpr th)
  have sign : 0≤(k+1)*t+(k-1)*h-2*r := by linarith only [paid,diff]
  have exp : (r+h-t)^2+k*(a+t^2)-(1+k)*r^2=(t-h)*((k+1)*t+(k-1)*h-2*r) := by
    linear_combination k*hs
  nlinarith only [exp,bound,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr th) sign]

def affine (H S A B : Point) := sqNorm (vsub (vadd H S) (vadd A B))

/-- Standard coordinates parallel to the edge and along its outward unit
normal. Both bisectors are obtained from the actual equality of distances. -/
theorem face {A B H W S : Point} {r k : ℝ} (rp : 0<r) (k3 : 3≤k) (cap : 1≤k*r)
    (hand : sqNorm H=1) (tie : sqDist H A=sqDist H B) (hit : sqDist H A≤r^2)
    (eqAB : sqDist W A=sqDist W B) (eqAS : sqDist W A=sqDist W S) (reach : sqDist W A≤r^2)
    (wa : sqNorm A≤1-r^2) (wb : sqNorm B≤1-r^2)
    (out : cross (vsub B A) H<0) (inside : 0≤orient A B S) :
    affine H S A B+k*sqDist H A≤(1+k)*r^2 := by
  let D:=vsub B A;let M:=Geometry.Circle.EqualRadiusBisector.middle A B;let L:=length D
  let X:=fun z=>dot D z/L
  let Y:=fun z=> -cross D z/L
  let V:=fun p=>vsub p M
  let a:=sqDist A B/4
  let t:=Y (V H);let u:=Y (V W);let x:=X (V S);let y:=Y (V S)
  have lp : 0<L := by
    by_contra! z
    have l0 : L=0:=le_antisymm z (length_nonneg _)
    have null:=length_sq D
    change L^2=sqNorm D at null
    rw [l0] at null
    have h:=Geometry.Circle.EqualRadiusBisector.gram D H
    change cross D H<0 at out
    rw [show sqNorm D=0 by nlinarith only [null],zero_mul] at h
    nlinarith only [h,sq_nonneg (dot D H),sq_pos_of_pos (neg_pos.mpr out)]
  have l2 : L^2=sqNorm D:=length_sq _
  have basis (z : Point) : (X z)^2+(Y z)^2=sqNorm z := by
    dsimp only [X,Y];field_simp [lp.ne'];nlinarith only [Geometry.Circle.EqualRadiusBisector.gram D z,l2,
      congrArg (fun b : ℝ=>b*sqNorm z) l2]
  have perp (P : Point) (e : sqDist P A=sqDist P B) : X (V P)=0 := by
    have num : dot D (V P)=0 := by dsimp [D,V,M,Geometry.Circle.EqualRadiusBisector.middle,dot,vsub,sqDist] at e ⊢;linarith only [e]
    simp [X,num]
  have ph:=perp H tie;have pw:=perp W eqAB
  have hr : sqDist H A=a+t^2 := by
    have a':=Geometry.Circle.EqualRadiusBisector.conservation tie
    have de:=a'.1
    have h:=basis (V H);rw [ph,zero_pow (by decide : 2≠0),zero_add] at h
    change 4*sqDist H A-sqDist A B=4*sqNorm (V H) at de
    dsimp only [a,t];linarith only [de,h]
  have wr : sqDist W A=a+u^2 := by
    have de:=(Geometry.Circle.EqualRadiusBisector.conservation eqAB).1
    have h:=basis (V W);rw [pw,zero_pow (by decide : 2≠0),zero_add] at h
    change 4*sqDist W A-sqDist A B=4*sqNorm (V W) at de
    dsimp only [a,u];linarith only [de,h]
  have diff (f : Point→ℝ) (linear : ∀ p q,f (vsub p q)=f p-f q) (p q : Point) :
      f (vsub p q)=f (V p)-f (V q) := by rw [linear,show V p=vsub p M by rfl,show V q=vsub q M by rfl,linear,linear];ring
  have xsub (p q : Point) : X (vsub p q)=X p-X q := by dsimp [X,dot,vsub];ring
  have ysub (p q : Point) : Y (vsub p q)=Y p-Y q := by dsimp [Y,cross,vsub];ring
  have third : x^2+(y-u)^2=a+u^2 := by
    have b:=basis (vsub S W)
    rw [diff X xsub S W,diff Y ysub S W,pw,sub_zero] at b
    change _=sqDist S W at b
    rw [sqDist_swap S W,←eqAS,wr] at b;exact b
  have actual (f : Point→ℝ) (add : ∀ p q,f (vadd p q)=f p+f q)
      (sub : ∀ p q,f (vsub p q)=f p-f q) : f (vsub (vadd H S) (vadd A B))=f (V S)+f (V H) := by
    have pts : vsub (vadd H S) (vadd A B)=vadd (V S) (V H) := by ext <;> dsimp [V,M,Geometry.Circle.EqualRadiusBisector.middle,vsub,vadd] <;> ring
    rw [pts,add]
  have row : affine H S A B=x^2+(y+t)^2 := by
    have b:=basis (vsub (vadd H S) (vadd A B))
    rw [actual X (fun p q=>by dsimp [X,dot,vadd];ring) xsub,actual Y (fun p q=>by dsimp [Y,cross,vadd];ring) ysub,ph,add_zero] at b
    exact b.symm
  have ys : y≤0 := by
    have c : cross D (V S)=orient A B S := by dsimp [D,V,M,Geometry.Circle.EqualRadiusBisector.middle,orient,cross,vsub];ring
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (c.symm ▸ inside)) lp.le
  have dp : r^2+sqDist H A≤2*dot H (V H) := by
    dsimp [V,M,Geometry.Circle.EqualRadiusBisector.middle,dot,vsub,sqDist,sqNorm] at hand wa wb tie ⊢;linarith only [hand,wa,wb,tie]
  have yh : 0<Y H := div_pos (neg_pos.mpr out) lp
  have proj : dot H (V H)=X H*X (V H)+Y H*Y (V H) := by
    dsimp only [X,Y];field_simp [lp.ne']
    have xy : dot D H*dot D (V H)+cross D H*cross D (V H)=sqNorm D*dot H (V H) := by dsimp [dot,cross,sqNorm];ring
    nlinarith only [xy,congrArg (fun b : ℝ=>b*dot H (V H)) l2]
  rw [ph,mul_zero,zero_add] at proj
  have distNonneg : 0 ≤ sqDist H A := sqNorm_nonneg (vsub H A)
  have pos : 0<t := (mul_pos_iff_of_pos_left yh).mp (by
    change 0 < Y H * Y (V H)
    rw [← proj]
    linarith only [dp, sq_pos_of_pos rp, distNonneg])
  have yu : Y H≤1 := by have b:=basis H;rw [hand] at b;nlinarith only [b,sq_nonneg (X H),sq_nonneg (Y H-1)]
  have wall : r^2+(a+t^2)≤2*t := by
    have h:=mul_le_mul_of_nonneg_right yu pos.le
    rw [hr,proj] at dp;change r^2+(a+t^2)≤2*(Y H*t) at dp;linarith only [dp,h]
  rw [row,hr]
  exact scalar rp k3 cap (div_nonneg (sqNorm_nonneg (vsub A B)) (by norm_num)) pos.le ys
    (hr ▸ hit) (wr ▸ reach) third wall

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n}

/-- One original SOO, read before any outside/shell relabelling. The signed
side and the handover direction both come from the very same ordered edge. -/
theorem original (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (hb : 3≤(positiveOwners d).card)
    (A : Full D Q v o) (P : Measured A) (i : Index d) :
    affine (switchPoint D.turns i) (d (A.third i)) (d (D.owner i)) (d (D.owner (cycleNext i)))+
      (49/10)*sqDist (switchPoint D.turns i) (d (D.owner i))≤(59/10)*r^2 := by
  let x:=D.owner i;let y:=D.owner (cycleNext i);let z:=A.third i
  have xy : x≠y:=D.listed.1.ne (DiskCovering.N29.Lower.Classification.AnnularPrice.next_ne (by omega) i)
  let F : Finset (Fin n):={x,y,z}
  have eqF : side D A.third i=F := by ext k;simp [F,side,x,y,z,or_comm,or_left_comm]
  have mem : F∈D.labels.1:=eqF ▸ A.rimFaces i
  have card : F.card=3:=(D.incidences.faces _ mem).1
  have xz : x≠z := by
    intro same
    have eq : F={x,y} := by ext k;simp [F,←same,or_comm]
    rw [eq,Finset.card_pair xy] at card
    omega
  have yz : y≠z := by
    intro same
    have eq : F={x,y} := by ext k;simp [F,←same]
    rw [eq,Finset.card_pair xy] at card
    omega
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have signed:=rim_raw T xy xz yz (D.listed.2.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) mem
  change raw T d F=orient (d x) (d y) (d z)/2 at signed
  rw [raw,dite_eq_left mem] at signed
  have inward : 0≤orient (d x) (d y) (d z) := by linarith only [pos ⟨F,mem⟩,signed]
  have o:=B17Unit22.FanAdvance.switch_sign M D.arcs xy
  obtain ⟨unit,ab,hit⟩:=P.anchor i
  obtain ⟨_,rods,tie⟩:=P.rimRods i
  have a : x∈side D A.third i := by simp [side,x]
  have b : y∈side D A.third i := by simp [side,y]
  have c : z∈side D A.third i := by simp [side,z]
  convert face (cover_radius_pos M.covering) (by norm_num : (3:ℝ)≤49/10) (by linarith only [coarse])
    unit ab hit (tie _ a _ b) (tie _ a _ c) (rods _ a) (M.radial_wall x) (M.radial_wall y) o inward using 1; ring

end
end DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine
