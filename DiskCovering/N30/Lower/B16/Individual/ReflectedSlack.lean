module

public import DiskCovering.N30.Lower.B15.PhysicalFaceCap
public import DiskCovering.Energy.SupportCapacity.PolarFrame
public import DiskCovering.N30.Lower.Classification.StrictCases

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual.ReflectedSlack
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (Rotation cross sqDist_pos sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.BoundaryFaceOrientation

def other (a b q : Point) : Point := (a.1+b.1-q.1,a.2+b.2-q.2)

private theorem scalar {r d t s y : ℝ} (rp : 0<r) (r3 : 3*r≤1) (t0 : 0≤t)
    (hrod : d^2+t^2≤r^2) (hw : d^2+s^2≤r^2) (hwall : r^2+d^2+t^2≤2*t)
    (hy : 0≤y) (hyw : y≤s+r) :
    2*r*(s-t)*y ≤ (1+r)*(r^2-(d^2+t^2)) := by
  let H:=Real.sqrt (r^2-d^2)
  have den : 0≤r^2-d^2 := by nlinarith only [hrod,sq_nonneg t]
  have H0 : 0≤H := Real.sqrt_nonneg _
  have Hsq : H^2=r^2-d^2 := Real.sq_sqrt den
  have th : t≤H := (sq_le_sq₀ t0 H0).mp (by linarith only [Hsq,hrod])
  have sh : s≤H := by
    by_cases hn : 0≤s
    · exact (sq_le_sq₀ hn H0).mp (by linarith only [Hsq,hw])
    · linarith
  have hr : H≤r := (sq_le_sq₀ H0 rp.le).mp (by linarith only [Hsq,sq_nonneg d])
  have td : 0≤H-t := sub_nonneg.mpr th
  have cap : 0≤1-H-t-r := by linarith
  have bound : 2*r*(H+r) ≤ (1+r)*(H+t) := by
    nlinarith only [mul_nonneg td cap,hwall,Hsq]
  have first := mul_le_mul_of_nonneg_right (sub_le_sub_right sh t) hy
  have second := mul_le_mul_of_nonneg_left (hyw.trans (add_le_add_left sh r)) td
  have last := mul_le_mul_of_nonneg_left bound td
  have eq : (H-t)*((1+r)*(H+t))=(1+r)*(r^2-(d^2+t^2)) := by
    calc
      _ = (1+r)*(H^2-t^2) := by ring
      _ = _ := by rw [Hsq]; ring
  rw [eq] at last
  nlinarith only [mul_le_mul_of_nonneg_left (first.trans second) (show 0≤2*r by positivity),last]

/-- The signed normal coordinates of the actual SOO face and original
equidistant boundary switch. The quantities on both sides are invariant
under the physical chart rotation. -/
def Shape (r leg reflected : ℝ) : Prop :=
  ∃ d t s y : ℝ,0≤t ∧ d^2+t^2≤r^2 ∧ d^2+s^2≤r^2 ∧ r^2+d^2+t^2≤2*t ∧
    0≤y ∧ y≤s+r ∧ leg=d^2+t^2 ∧ reflected=leg+2*(s-t)*y

private theorem horizontal_shape (a b q w v : Point) {r : ℝ} (rp : 0<r) (_r3 : 3*r≤1)
    (ax : a.1<b.1) (ay : a.2=b.2)
    (ha : sqNorm a≤1-r^2) (hb : sqNorm b≤1-r^2) (qu : sqNorm q=1)
    (qtie : sqDist q a=sqDist q b) (wtie : sqDist w a=sqDist w b)
    (wv : sqDist w a=sqDist w v) (qr : sqDist q a≤r^2) (wr : sqDist w a≤r^2)
    (oq : orient a b q≤0) (ov : 0≤orient a b v) :
    Shape r (sqDist q a) (sqDist v (other a b q)) := by
  let m:ℝ:=(a.1+b.1)/2
  let d:ℝ:=(b.1-a.1)/2
  let t:ℝ:=a.2-q.2
  let s:ℝ:=w.2-a.2
  let y:ℝ:=v.2-a.2
  have mid (u : Point) (he : sqDist u a=sqDist u b) : u.1=m := by
    apply mul_left_cancel₀ (a:=b.1-a.1) (ne_of_gt (sub_pos.mpr ax))
    unfold sqDist at he
    rw [←ay] at he
    dsimp only [m]; linarith only [he]
  have qx:=mid q qtie
  have wx:=mid w wtie
  have off (u : Point) (hx : u.1=m) : sqDist u a=d^2+(u.2-a.2)^2 := by
    dsimp [sqDist,d]; rw [hx]; dsimp [m]; ring
  have qd : sqDist q a=d^2+t^2 := by rw [off q qx]; dsimp [t]; ring
  have wd : sqDist w a=d^2+s^2 := off w wx
  have e : orient a b q=(b.1-a.1)*(q.2-a.2) := by dsimp [orient,cross,vsub]; rw [ay]; ring
  have e' : orient a b v=(b.1-a.1)*y := by dsimp [orient,cross,vsub,y]; rw [ay]; ring
  rw [e] at oq
  rw [e'] at ov
  have t0 : 0≤t := by
    have H := nonpos_of_mul_nonpos_right oq (sub_pos.mpr ax)
    dsimp [t]; linarith
  have y0 : 0≤y := nonneg_of_mul_nonneg_right ov (sub_pos.mpr ax)
  have dd : sqNorm a+sqNorm b=2*(sqNorm q+d^2+t^2+2*q.2*t) := by
    dsimp [sqNorm,d,t]; rw [qx,←ay]; dsimp [m]; ring
  have qlo : -1≤q.2 := by
    have H : q.2^2≤1^2 := by dsimp [sqNorm] at qu; nlinarith only [qu,sq_nonneg q.1]
    exact (abs_le.mp (by simpa using (sq_le_sq.mp H) : |q.2|≤1)).1
  have wall : r^2+d^2+t^2≤2*t := by
    nlinarith only [ha,hb,qu,dd,mul_nonneg (show 0≤q.2+1 by linarith) t0]
  have wy : y≤s+r := by
    by_contra! bad
    have H := sq_lt_sq₀ rp.le (show 0≤v.2-w.2 by dsimp [s,y] at bad; linarith)
    have H' := H.mpr (show r<v.2-w.2 by dsimp only [s,y] at bad; linarith)
    rw [wv] at wr
    dsimp [sqDist] at wr
    nlinarith only [H',wr,sq_nonneg (w.1-v.1)]
  have shape : sqDist v (other a b q)=sqDist q a+2*(s-t)*y := by
    rw [wd] at wv
    rw [qd]
    dsimp [other,sqDist] at wv ⊢
    rw [wx] at wv
    rw [qx,←ay]
    dsimp [m,d,s,t,y] at wv ⊢
    linarith only [wv]
  exact ⟨d,t,s,y,t0,qd ▸ qr,wd ▸ wr,wall,y0,wy,qd,shape⟩

/-- Put an original Voronoi face and its own boundary switch into the shared normal chart. -/
theorem physical_shape {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (rp : 0<D.rho) (r3 : 3*D.rho≤1) (i : Fin D.B) (f : D.Face) {z : Fin D.m}
    (ha : D.boundary.owner i∈f.val) (hb : D.boundary.owner (D.boundary.next i)∈f.val)
    (hz : z∈f.val) (za : z≠D.boundary.owner i) (zb : z≠D.boundary.owner (D.boundary.next i)) :
    let a:=D.center (D.boundary.owner i)
    let b:=D.center (D.boundary.owner (D.boundary.next i))
    let q:=D.boundary.switch i
    Shape D.rho (sqDist q a) (sqDist (D.center z) (other a b q)) := by
  let a:=D.center (D.boundary.owner i)
  let b:=D.center (D.boundary.owner (D.boundary.next i))
  let v:=D.center z
  let q:=D.boundary.switch i
  let w:=D.witness f
  have distinct : a≠b := D.distinct.ne (D.boundary.neighbor_labels_ne (by
    have h:=D.boundary.seven_le_count D.normalizedCover D.rho_half; omega) i)
  have hn : 0<sqNorm (vsub b a) := sqDist_pos distinct.symm
  let rot:=DiskCovering.Geometry.Basic.Rotation.align (vsub b a) hn
  let tr:=rot.apply
  have hh : vsub (tr b) (tr a)=rot.apply (vsub b a) := by dsimp [tr,vsub,DiskCovering.Geometry.Basic.Rotation.apply]; exact Prod.ext (by ring) (by ring)
  rw [DiskCovering.Geometry.Basic.Rotation.align_axis] at hh
  have hp:=Real.sqrt_pos.mpr hn
  have hx : (tr a).1<(tr b).1 := by
    have h:=congrArg Prod.fst hh; change (tr b).1-(tr a).1=_ at h; linarith
  have hy : (tr a).2=(tr b).2 := by
    have h:=congrArg Prod.snd hh; change (tr b).2-(tr a).2=0 at h; linarith
  have tie (j k : Fin D.m) (hj : j∈f.val) (hk : k∈f.val) :
      sqDist w (D.center j)=sqDist w (D.center k) :=
    le_antisymm ((D.witness_nearest f hj).2 k) ((D.witness_nearest f hk).2 j)
  have flip : tr (other a b q)=other (tr a) (tr b) (tr q) := by dsimp [other,tr,DiskCovering.Geometry.Basic.Rotation.apply]; exact Prod.ext (by ring) (by ring)
  have H:=horizontal_shape (tr a) (tr b) (tr q) (tr w) (tr v) rp r3 hx hy
    (by rw [rot.sqNorm_apply]; exact (D.radial_wall _).le)
    (by rw [rot.sqNorm_apply]; exact (D.radial_wall _).le)
    (by rw [rot.sqNorm_apply]; exact D.boundary.switch_unit i)
    (by simp only [tr,rot.sqDist_apply]; exact D.boundary.switch_equidistant i)
    (by simp only [tr,rot.sqDist_apply]; exact tie _ _ ha hb)
    (by simp only [tr,rot.sqDist_apply]; exact tie _ _ ha hz)
    (by rw [rot.sqDist_apply]; exact (D.anchor_rods i).2)
    (by rw [rot.sqDist_apply]; exact D.witness_rods f ha)
    (by rw [Energy.SupportCapacity.PolarFrame.rotation_orient]; exact (B15.PhysicalFaceCap.switch_outside D i).le)
    (by rw [Energy.SupportCapacity.PolarFrame.rotation_orient]; exact (boundary_face_third_left D.boundary D.normalizedCover D.rho_half i f ha hb hz za zb).le)
  rw [←flip,rot.sqDist_apply,rot.sqDist_apply] at H
  exact H

/-- An inactive switch has a reflected rod with an explicitly charged excess.
The bound holds for the actual adjacent face before taking a limit. -/
theorem physical {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (rp : 0<D.rho) (r3 : 3*D.rho≤1) (i : Fin D.B) (f : D.Face) {z : Fin D.m}
    (ha : D.boundary.owner i∈f.val) (hb : D.boundary.owner (D.boundary.next i)∈f.val)
    (hz : z∈f.val) (za : z≠D.boundary.owner i) (zb : z≠D.boundary.owner (D.boundary.next i)) :
    let a:=D.center (D.boundary.owner i)
    let b:=D.center (D.boundary.owner (D.boundary.next i))
    let q:=D.boundary.switch i
    D.rho*(sqDist (D.center z) (other a b q)-D.rho^2)≤D.rho^2-sqDist q a:=by
  obtain ⟨d,t,s,y,t0,l,w,wall,y0,top,leg,reflected⟩:=physical_shape D rp r3 i f ha hb hz za zb
  dsimp only
  rw [reflected,leg]
  linarith only [scalar rp r3 t0 l w wall y0 top]

end DiskCovering.N30.Lower.B16.Individual.ReflectedSlack
