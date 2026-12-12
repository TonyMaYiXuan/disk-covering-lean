module

public import DiskCovering.N29.Lower.B17.K11.Shell
public import DiskCovering.N29.Lower.B17.OwnerAngle
public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.Energy.Analytic.RadialEndpointCapacity
meta import DiskCovering.N29.Lower.B17.K11.Shell
meta import DiskCovering.N29.Lower.B17.OwnerAngle
meta import DiskCovering.Energy.Analytic.RadialEndpointCapacity

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
open DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain (far ownerRange)
open Geometry.Basic (Rotation cross dot dot_comm length length_nonneg length_sq sqNorm vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval
open scoped Classical

structure Vars where
  h : ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
def Inside (B : FaceBox) (t : Vars) : Prop :=
  Contains B.hold t.h ∧ Contains B.old t.a ∧ Contains B.new t.b ∧ Contains B.angleOld t.u ∧ Contains B.angleNew t.v
def axial (t : Vars) : Point := (t.h,0)
noncomputable def oldPoint (t : Vars) : Point := (t.a*Real.cos t.u,t.a*Real.sin t.u)
noncomputable def newPoint (t : Vars) : Point := (t.b*Real.cos t.v,t.b*Real.sin t.v)

inductive Kind | ordinary | shell | jump deriving DecidableEq,Repr
def tag : Kind → Fin 3 | .ordinary => 0 | .shell => 1 | .jump => 2
def shellRange (m : Bool) : Bounds := ⟨B18.Classification.Eighteen.Chord.q-3,if m then 2+eccentricity else far⟩
def deltaRange : Bounds := ⟨-607/1000,607/1000⟩
def root (k : Kind) (p q : Bool) : FaceBox :=
  if k=.shell then ⟨ownerRange,shellRange p,shellRange q,deltaRange,deltaRange⟩
  else ⟨shellRange p,ownerRange,ownerRange,deltaRange,deltaRange⟩

noncomputable section
/-- The observed common face center, plus the additional equidistant
boundary handover or DSS circumcenter for the two applicable charts. -/
def Edges (t : Vars) : Prop :=
  0≤orient (axial t) (oldPoint t) (newPoint t) ∧
  ∃ o : Point,sqDist o (axial t)=sqDist o (oldPoint t) ∧ sqDist o (axial t)=sqDist o (newPoint t) ∧
    sqDist o (axial t)≤1
def ChordWitness (t : Vars) (B : Bounds) : Prop :=
  ∃ w : Point,Contains B (sqNorm w) ∧ sqDist w (oldPoint t)=sqDist w (newPoint t) ∧ sqDist w (oldPoint t)≤1
def seamRange := pointBounds (B18.Classification.Eighteen.Chord.q^2)
def innerRange : Bounds := ⟨0,(1+eccentricity)^2⟩
def Extra (k : Kind) (p q : Bool) (t : Vars) : Prop :=
  (k=.ordinary → ChordWitness t seamRange) ∧
  (k=.shell → p=true → q=true → ChordWitness t innerRange) ∧
  (k≠.shell → 0≤t.v-t.u ∧ t.v-t.u≤DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q t.a+DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q t.b+
    (if k=.jump then (58/100:ℝ) else 0))
def fee (k : Kind) (p q : Bool) (t : Vars) (l y : ℝ) : ℝ :=
  if k=.shell then shellLocal p q t.h t.a t.b t.u t.v l y else
    ordinaryNet p t.h t.a t.b t.u t.v+((cost (tag k):ℝ)-cost 0)
def MarkDebit (k : Kind) (p : Bool) (t : Vars) (l y : ℝ) : Prop :=
  k=.shell → p=true → t.a-(eccentricity:ℝ)≤l ∧ l≤2 ∧ (t.a-l)^2≤y ∧ y≤(eccentricity:ℝ)^2

theorem spoke_bound {s o : Point} (far : (B18.Classification.Eighteen.Chord.q:ℝ)-1≤length o) (edge : length (vsub s o)≤2) :
    Contains deltaRange (Geometry.Basic.SignedAngle.value s o) := by
  have q : 2<length o := by norm_num [B18.Classification.Eighteen.Chord.q] at far; linarith only [far]
  have rod : sqDist s o≤(2:ℝ)^2 := by simpa only [sqDist,sqNorm,vsub,length_sq] using pow_le_pow_left₀ (length_nonneg _) edge 2
  have bound := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : (0:ℝ)≤2) q rod
  have ratio : 2/length o≤(1600/2809:ℚ) := by
    norm_num [B18.Classification.Eighteen.Chord.q] at far; push_cast; apply (div_le_iff₀ (by linarith : 0<length o)).mpr;linarith only [far]
  have angle := Exact.Interval.InverseTrigUpper.asin_sound (upper:=1600/2809) (angle:=607/1000) (by native_decide) ratio
  rw [Geometry.Basic.VectorAngle.angle_symm o s,←Geometry.Basic.SignedAngle.abs_value] at bound
  have ab := _root_.abs_le.mp (bound.trans angle)
  norm_num [Contains,deltaRange] at ab ⊢
  exact ab

def frame (flip : Bool) (h p : Point) : Point :=
  (dot h p/length h, (if flip then -cross h p else cross h p)/length h)

def reflect (flip : Bool) (p : Point) : Point := (p.1,if flip then -p.2 else p.2)

theorem normpos {h : Point} (hp : 0<length h) : 0<sqNorm h := by
  rw [←length_sq];exact sq_pos_of_pos hp

theorem frame_eq (flip : Bool) {h : Point} (hp : 0<length h) (x : Point) :
    frame flip h x=reflect flip ((Geometry.Basic.Rotation.align h (normpos hp)).apply x) := by
  cases flip <;> apply Prod.ext <;> dsimp [frame,reflect,Geometry.Basic.Rotation.apply,Geometry.Basic.Rotation.align,length,dot,cross] <;> ring

theorem frame_dist (flip : Bool) {h : Point} (hp : 0<length h) (x y : Point) :
    sqDist (frame flip h x) (frame flip h y)=sqDist x y := by
  rw [frame_eq flip hp,frame_eq flip hp,←(Geometry.Basic.Rotation.align h (normpos hp)).sqDist_apply x y]
  cases flip <;> dsimp [reflect,sqDist]; ring

theorem frame_norm (flip : Bool) {h : Point} (hp : 0<length h) (x : Point) :
    sqNorm (frame flip h x)=sqNorm x := by
  rw [frame_eq flip hp,←(Geometry.Basic.Rotation.align h (normpos hp)).sqNorm_apply x]
  cases flip <;> dsimp [reflect,sqNorm]; ring

theorem frame_orientation (flip : Bool) {h : Point} (hp : 0<length h) (x y : Point) :
    orient (frame flip h h) (frame flip h x) (frame flip h y)=
      (if flip then -orient h x y else orient h x y) := by
  let R := Geometry.Basic.Rotation.align h (normpos hp)
  have diff (x y : Point) : vsub (R.apply x) (R.apply y)=R.apply (vsub x y) := by
    ext <;> dsimp [Geometry.Basic.Rotation.apply,vsub] <;> ring
  have turn : orient (R.apply h) (R.apply x) (R.apply y)=orient h x y := by
    unfold orient; rw [diff,diff,Geometry.Basic.SignedAngle.rotation_cross]
  rw [frame_eq flip hp,frame_eq flip hp,frame_eq flip hp,←turn]
  cases flip <;> dsimp [reflect,orient,vsub,cross]; ring

theorem frame_axis (flip : Bool) {h : Point} (hp : 0<length h) : frame flip h h=(length h,0) := by
  have eq : dot h h=(length h)^2 := by rw [length_sq];dsimp [dot,sqNorm];ring
  have cr : cross h h=0 := by dsimp [cross];ring
  cases flip <;> simp [frame,eq,cr,pow_two,hp.ne']

def signed (flip : Bool) (h x : Point) := if flip then Geometry.Basic.SignedAngle.value x h else Geometry.Basic.SignedAngle.value h x
theorem frame_side (flip : Bool) {h : Point} (hp : 0<length h) (p : Point) :
    frame flip h p=(length p*Real.cos (signed flip h p),length p*Real.sin (signed flip h p)) := by
  cases flip with
  | false =>
    ext <;> dsimp [frame,signed]
    · rw [Geometry.Basic.SignedAngle.gram_value]; field_simp [hp.ne']
    · rw [Geometry.Basic.SignedAngle.cross_value];field_simp [hp.ne']
  | true =>
    ext <;> dsimp [frame,signed]
    · rw [dot_comm h p,Geometry.Basic.SignedAngle.gram_value];field_simp [hp.ne']
    · rw [show -(cross h p)=cross p h by dsimp [cross];ring,Geometry.Basic.SignedAngle.cross_value];field_simp [hp.ne']

def physical (flip : Bool) (h x y : Point) : Vars :=
  ⟨length h,length x,length y,signed flip h x,signed flip h y⟩

theorem edges_of_circle (flip : Bool) {h x y o : Point} (hp : 0<length h)
    (sign : 0≤(if flip then -orient h x y else orient h x y))
    (e1 : sqDist o h=sqDist o x) (e2 : sqDist o h=sqDist o y) (rd : sqDist o h≤1) :
    Edges (physical flip h x y) := by
  change 0≤orient (length h,0) _ _ ∧ _
  have p1 : oldPoint (physical flip h x y)=frame flip h x := (frame_side flip hp x).symm
  have p2 : newPoint (physical flip h x y)=frame flip h y := (frame_side flip hp y).symm
  refine ⟨?_,frame flip h o,?_,?_,?_⟩
  · rw [←frame_axis flip hp,p1,p2,frame_orientation flip hp];exact sign
  · change sqDist (frame flip h o) (length h,0)=sqDist (frame flip h o) (oldPoint _)
    rw [←frame_axis flip hp,p1,frame_dist flip hp,frame_dist flip hp];exact e1
  · change sqDist (frame flip h o) (length h,0)=sqDist (frame flip h o) (newPoint _)
    rw [←frame_axis flip hp,p2,frame_dist flip hp,frame_dist flip hp];exact e2
  · change sqDist (frame flip h o) (length h,0)≤1
    rw [←frame_axis flip hp,frame_dist flip hp];exact rd

theorem witness_of_pair (flip : Bool) {h x y o : Point} (hp : 0<length h) {W : Bounds}
    (wn : Contains W (sqNorm o)) (eq : sqDist o x=sqDist o y) (rd : sqDist o x≤1) :
    ChordWitness (physical flip h x y) W := by
  refine ⟨frame flip h o,?_,?_,?_⟩
  · rwa [frame_norm flip hp]
  · change sqDist (frame flip h o)
        (length x * Real.cos (signed flip h x),length x * Real.sin (signed flip h x)) =
      sqDist (frame flip h o) (length y * Real.cos (signed flip h y),length y * Real.sin (signed flip h y))
    rw [←frame_side flip hp x,←frame_side flip hp y,frame_dist flip hp,frame_dist flip hp];exact eq
  · change sqDist (frame flip h o)
        (length x * Real.cos (signed flip h x),length x * Real.sin (signed flip h x))≤1
    rw [←frame_side flip hp x,frame_dist flip hp];exact rd
end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
