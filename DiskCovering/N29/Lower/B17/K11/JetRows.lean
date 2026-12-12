module

public import DiskCovering.N29.Lower.B17.K11.Windows
public import DiskCovering.Energy.Analytic.TrigonometricQuadratic

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open Exact.Interval
open scoped BigOperators

structure Form where
  center : ℚ
  grad : Vector ℚ 5
  error : ℚ
  deriving Inhabited

def span (a : Form) : ℚ := ∑ i,|a.grad.get i|
def rad (a : Form) := span a+a.error
def lpart (a : Form) (x : Fin 5→ℝ) : ℝ := ∑ i,(a.grad.get i:ℝ)*x i
def Holds (a : Form) (x : Fin 5→ℝ) (s : ℝ) := |s-((a.center:ℝ)+lpart a x)|≤(a.error:ℝ)
def Unit (x : Fin 5→ℝ) := ∀ i,|x i|≤1

def axis (i : Fin 5) (c w : ℚ) : Form := ⟨c,Vector.ofFn (fun j=>if j=i then w else 0),0⟩
def val (c : ℚ) : Form := ⟨c,Vector.replicate 5 0,0⟩
def plus (a b : Form) : Form := ⟨a.center+b.center,Vector.ofFn (fun i=>a.grad.get i+b.grad.get i),a.error+b.error⟩
def times (c : ℚ) (a : Form) : Form := ⟨c*a.center,Vector.ofFn (fun i=>c*a.grad.get i),|c| *a.error⟩
def sub (a b : Form) := plus a (times (-1) b)
def prod (a b : Form) : Form :=
  ⟨a.center*b.center,Vector.ofFn (fun i=>a.center*b.grad.get i+b.center*a.grad.get i),
    |a.center| *b.error+|b.center| *a.error+rad a*rad b⟩

theorem get_ofFn {α : Type*} {n : ℕ} (f : Fin n→α) (i : Fin n) :
    (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=f i
  exact Vector.getElem_ofFn i.isLt

theorem lpart_le (a : Form) {x : Fin 5→ℝ} (hx : Unit x) : |lpart a x|≤(span a:ℝ) := by
  unfold lpart span
  push_cast
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum (fun i _=>by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (hx i))

theorem reach {a : Form} {x : Fin 5→ℝ} {s : ℝ} (hx : Unit x) (h : Holds a x s) :
    |s-(a.center:ℝ)|≤(rad a:ℝ) := by
  have id : s-(a.center:ℝ)=(s-((a.center:ℝ)+lpart a x))+lpart a x := by ring
  rw [id]
  apply (abs_add_le _ _).trans
  rw [rad,Rat.cast_add,add_comm (span a:ℝ) (a.error:ℝ)]
  exact add_le_add h (lpart_le a hx)

theorem axis_sound (i : Fin 5) (c w : ℚ) (x : Fin 5→ℝ) : Holds (axis i c w) x ((c:ℝ)+w*x i) := by
  simp [Holds,axis,lpart,get_ofFn,apply_ite,ite_mul]
theorem val_sound (c : ℚ) (x : Fin 5→ℝ) : Holds (val c) x (c:ℝ) := by simp [val,Holds,lpart,Vector.get]

theorem plus_sound {a b : Form} {x : Fin 5→ℝ} {s t : ℝ} (ha : Holds a x s) (hb : Holds b x t) :
    Holds (plus a b) x (s+t) := by
  have id : lpart (plus a b) x=lpart a x+lpart b x := by simp [lpart,plus,get_ofFn,add_mul,Finset.sum_add_distrib]
  unfold Holds; rw [id]
  have alg : s+t-(((plus a b).center:ℝ)+(lpart a x+lpart b x))=
      (s-((a.center:ℝ)+lpart a x))+(t-((b.center:ℝ)+lpart b x)) := by simp [plus];ring
  rw [alg]
  exact (abs_add_le _ _).trans (by simpa [plus] using add_le_add ha hb)

theorem times_sound (c : ℚ) {a : Form} {x : Fin 5→ℝ} {s : ℝ} (h : Holds a x s) :
    Holds (times c a) x ((c:ℝ)*s) := by
  have id : lpart (times c a) x=(c:ℝ)*lpart a x := by simp [lpart,times,get_ofFn,Finset.mul_sum,mul_assoc]
  unfold Holds;rw [id]
  have eq : (c:ℝ)*s-(((times c a).center:ℝ)+(c:ℝ)*lpart a x)=(c:ℝ)*(s-(a.center+lpart a x)) := by simp [times];ring
  rw [eq,abs_mul];simpa [times] using mul_le_mul_of_nonneg_left h (abs_nonneg (c:ℝ))

theorem sub_sound {a b : Form} {x : Fin 5→ℝ} {s t : ℝ} (ha : Holds a x s) (hb : Holds b x t) :
    Holds (sub a b) x (s-t) := by simpa [sub,sub_eq_add_neg] using plus_sound ha (times_sound (-1) hb)

theorem prod_sound {a b : Form} {x : Fin 5→ℝ} {s t : ℝ} (hx : Unit x) (ha : Holds a x s) (hb : Holds b x t) :
    Holds (prod a b) x (s*t) := by
  have id : lpart (prod a b) x=(a.center:ℝ)*lpart b x+b.center*lpart a x := by
    simp [lpart,prod,get_ofFn,add_mul,mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]
  have rem : s*t-(((prod a b).center:ℝ)+lpart (prod a b) x)=
      (a.center:ℝ)*(t-(b.center+lpart b x))+(b.center:ℝ)*(s-(a.center+lpart a x))+
        (s-(a.center:ℝ))*(t-(b.center:ℝ)) := by rw [id];simp [prod];ring
  unfold Holds;rw [rem]
  apply (abs_add_le _ _).trans
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  have A:=reach hx ha
  have B:=reach hx hb
  have R:=mul_le_mul A B (abs_nonneg _) ((abs_nonneg _).trans A)
  simpa [prod] using add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ha (abs_nonneg _))) R

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open Exact.Interval
open scoped BigOperators

def chord (k : Bool) (q : ℚ) := trig k (pointBounds q)
def centerAt (k : Bool) (q : ℚ) := line (chord k q)
def errAt (k : Bool) (q : ℚ) := width (chord k q)
def angle (k : Bool) (a : Form) : Form :=
  let g:=if k then -(centerAt false a.center) else centerAt true a.center
  ⟨centerAt k a.center,Vector.ofFn (fun i=>g*a.grad.get i),
    errAt k a.center+errAt (!k) a.center*rad a+|g| *a.error+(rad a)^2/2⟩
noncomputable def wave (k : Bool) (y : ℝ) := if k then Real.cos y else Real.sin y
noncomputable def slope (k : Bool) (y : ℝ) := if k then -Real.sin y else Real.cos y

theorem at_center (k : Bool) (a : ℚ) : |wave k a-(centerAt k a:ℝ)|≤(errAt k a:ℝ) := by
  have b:=trig_sound k (pointBounds_contains a)
  change Contains (chord k a) (wave k a) at b
  dsimp [centerAt,errAt,line,width]
  push_cast
  exact abs_le.mpr ⟨by linarith only [b.1],by linarith only [b.2]⟩

theorem at_slope (k : Bool) (a : ℚ) :
    |slope k a-((if k then -(centerAt false a) else centerAt true a:ℚ):ℝ)|≤(errAt (!k) a:ℝ) := by
  cases k
  · exact at_center true a
  · change |-Real.sin (a:ℝ)-((-(centerAt false a):ℚ):ℝ)|≤(errAt false a:ℝ)
    rw [Rat.cast_neg,show -Real.sin (a:ℝ)-(-(centerAt false a:ℝ))=
      -(Real.sin (a:ℝ)-(centerAt false a:ℝ)) by ring,abs_neg]
    exact at_center false a

theorem first_order (k : Bool) (s z : ℝ) :
    |wave k (s+z)-(wave k s+slope k s*z)|≤|z|^2/2 := by
  cases k
  · have H:=Energy.Analytic.TrigonometricQuadratic.affine_error (s-Real.pi/2) z
    have e : s-Real.pi/2+z=(s+z)-Real.pi/2 := by ring
    rw [e,Real.cos_sub_pi_div_two,Energy.Analytic.TrigonometricQuadratic.affine,Real.cos_sub_pi_div_two,Real.sin_sub] at H
    simpa [wave,slope,Real.sin_pi_div_two,Real.cos_pi_div_two] using H
  · simpa [wave,slope,Energy.Analytic.TrigonometricQuadratic.affine,sub_eq_add_neg] using Energy.Analytic.TrigonometricQuadratic.affine_error s z

theorem angle_sound (k : Bool) {a : Form} {x : Fin 5→ℝ} {s : ℝ} (hx : Unit x) (ha : Holds a x s) :
    Holds (angle k a) x (wave k s) := by
  let g : ℚ:=if k then -(centerAt false a.center) else centerAt true a.center
  let m : ℝ:=a.center
  let z:=s-m
  let y:=lpart a x
  have Z : |z|≤(rad a:ℝ) := reach hx ha
  have E : |z-y|≤(a.error:ℝ) := by dsimp [z,y,m];simpa [Holds,sub_sub] using ha
  have deriv : |slope k m-(g:ℝ)|≤(errAt (!k) a.center:ℝ) := at_slope k a.center
  have mid := at_center k a.center
  have Tay : |wave k s-(wave k m+slope k m*z)|≤|z|^2/2 := by simpa [z] using first_order k m z
  have affine : lpart (angle k a) x=(g:ℝ)*y := by
    change (∑ i : Fin 5,((Vector.ofFn (fun i => g*a.grad.get i)).get i:ℝ)*x i)=
      (g:ℝ)*(∑ i : Fin 5,(a.grad.get i:ℝ)*x i)
    simp only [get_ofFn,Rat.cast_mul,mul_assoc,Finset.mul_sum]
  have split : wave k s-(((angle k a).center:ℝ)+lpart (angle k a) x)=
      (wave k s-(wave k m+slope k m*z))+(wave k m-(centerAt k a.center:ℝ))+
        (slope k m-(g:ℝ))*z+(g:ℝ)*(z-y) := by rw [affine];dsimp only [angle];ring
  unfold Holds;rw [split]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans
  rw [abs_mul,abs_mul]
  have one:=mul_le_mul deriv Z (abs_nonneg _) ((abs_nonneg _).trans deriv)
  have two:=mul_le_mul_of_nonneg_left E (abs_nonneg (g:ℝ))
  have three:=pow_le_pow_left₀ (abs_nonneg z) Z 2
  change _≤((errAt k a.center+errAt (!k) a.center*rad a+|g| *a.error+(rad a)^2/2:ℚ):ℝ)
  push_cast
  linarith only [Tay,mid,one,two,three]

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open DiskCovering.N29.Lower.Classification (empty_circle_identity)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open Exact.Interval
open scoped BigOperators

def boxes (b : FaceBox) : Vector Bounds 5 := #v[b.hold,b.old,b.new,b.angleOld,b.angleNew]
def coordinates (t : Vars) : Vector ℝ 5 := #v[t.h,t.a,t.b,t.u,t.v]
def input (b : FaceBox) (i : Fin 5) := axis i (line ((boxes b).get i)) (width ((boxes b).get i))
noncomputable def normalized (B : FaceBox) (t : Vars) (i : Fin 5) :=
  ((coordinates t).get i-(line ((boxes B).get i):ℝ))/(width ((boxes B).get i):ℝ)

theorem normalizes {B : FaceBox} {t : Vars} (h : Inside B t) :
    Unit (normalized B t) ∧ ∀ i,Holds (input B i) (normalized B t) ((coordinates t).get i) := by
  have values (i : Fin 5) : Contains ((boxes B).get i) ((coordinates t).get i) := by
    rcases h with ⟨a,b,c,d,e⟩
    fin_cases i <;> first | exact a | exact b | exact c | exact d | exact e
  have hfix (i : Fin 5) :
      |normalized B t i|≤1 ∧ (coordinates t).get i=(line ((boxes B).get i):ℝ)+width ((boxes B).get i)*normalized B t i := by
    let A:=(boxes B).get i
    let y:=(coordinates t).get i
    have mem : Contains A y := values i
    have bound : -(width A:ℝ)≤y-(line A:ℝ) ∧ y-(line A:ℝ)≤width A := by
      dsimp [width,line];push_cast;constructor <;> linarith only [mem.1,mem.2]
    change |(y-(line A:ℝ))/(width A:ℝ)|≤1 ∧ y=(line A:ℝ)+(width A:ℝ)*((y-line A)/width A)
    by_cases w : (width A:ℝ)=0
    · rw [w] at bound ⊢;simp;linarith only [bound.1,bound.2]
    · have pos : 0<(width A:ℝ) := lt_of_le_of_ne (by linarith only [bound.1,bound.2]) (Ne.symm w)
      exact ⟨abs_le.mpr ⟨(le_div_iff₀ pos).mpr (by linarith only [bound.1]),
        (div_le_iff₀ pos).mpr (by linarith only [bound.2])⟩,by field_simp;ring⟩
  refine ⟨fun i=>(hfix i).1,fun i=>?_⟩
  exact (hfix i).2.symm ▸ axis_sound i _ _ _

def side (a b c : Form) := plus (prod (sub a b) (sub a b)) (prod (times 2 (prod a b)) (sub (val 1) c))
def forms (B : FaceBox) : Vector Form 5 :=
  let h:=input B 0;let a:=input B 1;let b:=input B 2;let u:=input B 3;let v:=input B 4
  let U:=angle true u;let V:=angle true v;let S:=angle false u;let T:=angle false v
  let X:=side h a U;let Y:=side h b V;let Z:=side a b (angle true (sub v u))
  let cr:=sub (prod (sub (prod a U) h) (prod b T)) (prod (sub (prod b V) h) (prod a S))
  #v[sub (val 4) X,sub (val 4) Y,sub (val 4) Z,cr,sub (times 4 (prod cr cr)) (prod (prod X Y) Z)]

noncomputable def edge (a b c : ℝ) := (a-b)^2+2*a*b*(1-c)
noncomputable def rows (t : Vars) : Vector ℝ 5 :=
  let X:=sqDist (axial t) (oldPoint t);let Y:=sqDist (axial t) (newPoint t);let Z:=sqDist (oldPoint t) (newPoint t)
  let cr:=orient (axial t) (oldPoint t) (newPoint t)
  #v[4-X,4-Y,4-Z,cr,4*cr^2-X*Y*Z]

theorem side_sound {a b c : Form} {x : Fin 5→ℝ} {s t d : ℝ} (unit : Unit x)
    (ha : Holds a x s) (hb : Holds b x t) (hc : Holds c x d) : Holds (side a b c) x (edge s t d) := by
  simpa only [side,edge,pow_two,mul_assoc,Rat.cast_ofNat,Rat.cast_one] using plus_sound (prod_sound unit (sub_sound ha hb) (sub_sound ha hb))
    (prod_sound unit (times_sound 2 (prod_sound unit ha hb)) (sub_sound (val_sound 1 x) hc))

private theorem polar_dist (s t a b : ℝ) :
    sqDist (s*Real.cos a,s*Real.sin a) (t*Real.cos b,t*Real.sin b)=edge s t (Real.cos (b-a)) := by
  simp only [sqDist,edge,Real.cos_sub]
  linear_combination s^2*(Real.sin_sq_add_cos_sq a)+t^2*(Real.sin_sq_add_cos_sq b)

theorem enclose {B : FaceBox} {t : Vars} (h : Inside B t) (i : Fin 5) :
    Holds ((forms B).get i) (normalized B t) ((rows t).get i) := by
  obtain ⟨U,N⟩:=normalizes h
  let h0:=N 0;let a:=N 1;let b:=N 2;let u:=N 3;let v:=N 4
  have su:=angle_sound false U u;have sv:=angle_sound false U v
  have cu:=angle_sound true U u;have cv:=angle_sound true U v
  have cd:=angle_sound true U (sub_sound v u)
  have X:=side_sound U h0 a cu
  have Y:=side_sound U h0 b cv
  have Z:=side_sound U a b cd
  have A : sqDist (axial t) (oldPoint t)=edge t.h t.a (Real.cos t.u) := by
    simpa [axial,oldPoint] using polar_dist t.h t.a 0 t.u
  have B' : sqDist (axial t) (newPoint t)=edge t.h t.b (Real.cos t.v) := by
    simpa [axial,newPoint] using polar_dist t.h t.b 0 t.v
  have C : sqDist (oldPoint t) (newPoint t)=edge t.a t.b (Real.cos (t.v-t.u)) := polar_dist _ _ _ _
  let crossForm:=sub (prod (sub (prod (input B 1) (angle true (input B 3))) (input B 0)) (prod (input B 2) (angle false (input B 4))))
    (prod (sub (prod (input B 2) (angle true (input B 4))) (input B 0)) (prod (input B 1) (angle false (input B 3))))
  have D : Holds crossForm (normalized B t) (orient (axial t) (oldPoint t) (newPoint t)) := by
    have cc:=sub_sound (prod_sound U (sub_sound (prod_sound U a cu) h0) (prod_sound U b sv))
      (prod_sound U (sub_sound (prod_sound U b cv) h0) (prod_sound U a su))
    simpa [crossForm,orient,cross,vsub,axial,oldPoint,newPoint,coordinates,wave,Vector.get,mul_comm] using cc
  fin_cases i <;> simp only [rows, A,B',C,pow_two] <;> first
    | exact sub_sound (val_sound 4 _) X
    | exact sub_sound (val_sound 4 _) Y
    | exact sub_sound (val_sound 4 _) Z
    | exact D
    | exact sub_sound (times_sound 4 (prod_sound U D D)) (prod_sound U (prod_sound U X Y) Z)

theorem feasible {t : Vars} (geom : Edges t) (j : Fin 5) : 0≤(rows t).get j := by
  obtain ⟨sign,o,ab,ac,arm⟩:=geom
  have pair {a b : Point} (ha : sqDist o a≤1) (hb : sqDist o b≤1) : sqDist a b≤4 := by
    have lower (p : Point) : 0≤sqDist o p := by unfold sqDist;positivity
    have variance : sqDist a b≤2*(sqDist o a+sqDist o b) := by
      dsimp [sqDist];nlinarith only [sq_nonneg (2*o.1-a.1-b.1),sq_nonneg (2*o.2-a.2-b.2)]
    linarith only [variance,ha,hb]
  have cir:=empty_circle_identity ab ac
  have le:=mul_le_mul_of_nonneg_left arm (show 0≤4*(orient (axial t) (oldPoint t) (newPoint t))^2 by positivity)
  change 4*(orient (axial t) (oldPoint t) (newPoint t))^2*_= _ at cir
  have X:=pair arm (ab ▸ arm);have Y:=pair arm (ac ▸ arm);have Z:=pair (ab ▸ arm) (ac ▸ arm)
  fin_cases j
  · exact sub_nonneg.mpr X
  · exact sub_nonneg.mpr Y
  · exact sub_nonneg.mpr Z
  · exact sign
  · exact sub_nonneg.mpr (by nlinarith only [cir,le])

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
