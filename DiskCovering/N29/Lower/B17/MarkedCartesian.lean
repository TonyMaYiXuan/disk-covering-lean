module

public import DiskCovering.N29.Lower.B17.MarkedTriangle

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
open Geometry.Basic (Rotation cross dot length length_sq sqNorm vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle Exact.Interval

noncomputable section
structure Coordinates where
  h : ℝ
  v : ℝ
  y : ℝ
  α : ℝ
  β : ℝ
def coordinates (w : List Int) (z : Fin 29→Point) (j : Slot) : Coordinates :=
  let u := sourceState w j
  let v := targetState w j
  if j.val<16 then ⟨length (z u.1),length (z u.2),length (z v.2),δ z u,δ z v⟩
  else ⟨length (z u.2),length (z u.1),length (z v.1),δ z u,δ z v⟩
def polar (r a : ℝ) : Point := (r*Real.cos a,r*Real.sin a)
def cartesian (v : Coordinates) : Prop :=
  let h : Point := (v.h,0)
  let u := polar v.v v.α
  let t := polar v.y v.β
  sqDist h u≤4 ∧ sqDist h t≤4 ∧ sqDist u t≤4 ∧ 0<orient h u t ∧
    sqDist h u*sqDist h t*sqDist u t≤4*(orient h u t)^2

def mirror (f : Bool) (p : Point) : Point := if f then (p.1,-p.2) else p
theorem mirror_dist (f : Bool) (u v : Point) : sqDist (mirror f u) (mirror f v)=sqDist u v := by
  cases f <;> dsimp [mirror,sqDist]; ring
private theorem mirror_area (f : Bool) (h u v : Point) :
    orient (mirror f h) (mirror f u) (mirror f v)=(if f then -orient h u v else orient h u v) := by
  cases f <;> dsimp [mirror,orient,vsub,cross]; ring
private theorem rot_area (q : Rotation) (u v w : Point) :
    orient (q.apply u) (q.apply v) (q.apply w)=orient u v w := by
  have sub (a b : Point) : vsub (q.apply a) (q.apply b)=q.apply (vsub a b) := by
    ext <;> dsimp [vsub,Geometry.Basic.Rotation.apply] <;> ring
  simp only [orient,sub,Geometry.Basic.SignedAngle.rotation_cross]

theorem axis_point {q : Rotation} {h : Point} (nz : 0<length h) (align : q.apply h=(length h,0))
    (p : Point) (f : Bool) : mirror f (q.apply p)=polar (length p)
      (if f then Geometry.Basic.SignedAngle.value p h else Geometry.Basic.SignedAngle.value h p) := by
  have hdot := Geometry.Basic.SignedAngle.rotation_dot q h p
  have hdet := Geometry.Basic.SignedAngle.rotation_cross q h p
  rw [align] at hdot hdet
  change length h*(q.apply p).1+0*(q.apply p).2=_ at hdot
  change length h*(q.apply p).2-0*(q.apply p).1=_ at hdet
  simp only [zero_mul,add_zero,sub_zero] at hdot hdet
  cases f with
  | false =>
      simp only [Bool.false_eq_true,ite_false]
      have x := hdot.trans (Geometry.Basic.SignedAngle.gram_value h p)
      have y := hdet.trans (Geometry.Basic.SignedAngle.cross_value h p)
      apply Prod.ext
      · change (q.apply p).1=length p*_;apply mul_left_cancel₀ nz.ne';linarith only [x]
      · change (q.apply p).2=length p*_;apply mul_left_cancel₀ nz.ne';linarith only [y]
  | true =>
      simp only [ite_true]
      have sym : dot h p=dot p h := by dsimp [dot];ring
      have flip : cross h p= -cross p h := by dsimp [cross];ring
      rw [sym,Geometry.Basic.SignedAngle.gram_value p h] at hdot
      rw [flip,Geometry.Basic.SignedAngle.cross_value p h] at hdet
      apply Prod.ext
      · change (q.apply p).1=length p*_;apply mul_left_cancel₀ nz.ne';nlinarith only [hdot]
      · change -(q.apply p).2=length p*_;apply mul_left_cancel₀ nz.ne';nlinarith only [hdet]

private theorem across {x y h : Point} (p : sqDist x h≤1) (q : sqDist y h≤1) : sqDist x y≤4 := by
  have k := same_ball (r:=1) (by simpa using p) (by simpa using q)
  norm_num at k;exact k

private theorem radial_form {h u v : Point} (f : Bool) (positive : 0<length h)
    (hd : sqDist h u≤4) (vd : sqDist h v≤4) (both : sqDist u v≤4)
    (area : 0<(if f then -orient h u v else orient h u v))
    (circle : sqDist h u*sqDist h v*sqDist u v≤4*(orient h u v)^2) :
    cartesian ⟨length h,length u,length v,if f then Geometry.Basic.SignedAngle.value u h else Geometry.Basic.SignedAngle.value h u,
      if f then Geometry.Basic.SignedAngle.value v h else Geometry.Basic.SignedAngle.value h v⟩ := by
  have sq : 0<sqNorm h := by rw [←length_sq];exact sq_pos_of_pos positive
  let q := Geometry.Basic.Rotation.align h sq
  have eq := Geometry.Basic.Rotation.align_axis h sq
  change q.apply h=(length h,0) at eq
  have origin : mirror f (q.apply h)=(length h,0) := by rw [eq];cases f <;> simp [mirror]
  have old := axis_point positive eq u f
  have new_ := axis_point positive eq v f
  dsimp only [cartesian]
  rw [←origin,←old,←new_]
  simp only [mirror_dist,Geometry.Basic.Rotation.sqDist_apply,mirror_area,rot_area]
  refine ⟨hd,vd,both,area,?_⟩
  cases f <;> simpa using circle

theorem actual_cartesian {w : List Int} {z : Fin 29→Point} {a b : Fin 2} {j : Slot}
    (H : ChartDomain w z a b j) (T : feasible w z j) : cartesian (coordinates w z j) := by
  let u := sourceState w j
  let v := targetState w j
  obtain ⟨O,center⟩ := H.common
  obtain ⟨us,uo⟩ := center u (by simp [u])
  obtain ⟨vs,vo⟩ := center v (by simp [v])
  obtain ⟨pos,rad⟩ := T
  by_cases outer : j.val<16
  · have same : u.1=v.1 := (H.ownerStep outer).1
    simp only [coordinates,positiveOrder,outer,ite_true,volume] at pos rad ⊢
    change cartesian ⟨length (z u.1),length (z u.2),length (z v.2),δ z u,δ z v⟩
    unfold δ;rw [←same]
    exact radial_form false (by have h := H.start.shell.1; norm_num [A] at h; linarith only [h]) (across us uo) (across us vo) (across uo vo) pos rad
  · have same : u.2=v.2 := H.shellStep (by omega)
    simp only [coordinates,positiveOrder,outer,ite_false,volume] at pos rad ⊢
    change 0<orient (z u.2) (z v.1) (z u.1) at pos
    change sqDist (z u.2) (z v.1)*sqDist (z u.2) (z u.1)*sqDist (z v.1) (z u.1)≤4*_ at rad
    have swap (x y : Point) : sqDist x y=sqDist y x := by dsimp [sqDist];ring
    have ori : orient (z u.2) (z v.1) (z u.1)= -orient (z u.2) (z u.1) (z v.1) := Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_swap _ _ _
    rw [ori] at pos rad
    rw [swap (z v.1) (z u.1)] at rad
    change cartesian ⟨length (z u.2),length (z u.1),length (z v.1),δ z u,δ z v⟩
    unfold δ;rw [←same]
    apply radial_form true (by have h := H.start.owner.1; norm_num [Q] at h; linarith only [h]) (across uo us) (across uo vs) (across us vs) pos
    nlinarith only [rad]

end
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
