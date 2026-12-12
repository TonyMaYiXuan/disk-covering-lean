module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroArcPrices

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow
open DiskCovering.Geometry.Basic (cross dot sqDist_eq sqNorm)
open Energy.Schur.Exact.HermitianSchur Classification.UnifiedKernels.HermitianBudget Leaves.K9.LeafNineTariff DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.OwnerWindows
open scoped Fin.NatCast

/-- Up to four consecutive real shell receivers, in either orientation. All local nodes
are original pins, centers, or witnesses of an actual shell/owner face. -/
def id48 (j : Nat):Fin 48:=(47-j:Nat)

inductive Observation where
  | leg (i j : Nat)
  | equal (joint a b : Nat)
  | pin (j : Nat)
  | arc (i j : Nat) (support : DiskCovering.Geometry.Circle.RationalArcSupport.Certificate)

structure Window where
  widths : List Nat
  low : ℚ
  high : ℚ
  cosine : ℚ
  data : List (Observation×ℚ)

def Window.h (a : Window) := a.widths.sum+1
def cap : ℚ:=69966142/10^9

def Observation.row : Observation→ℚ→Row 48
  | .leg i j,p=>rodRow (id48 i) (id48 j) p 1
  | .equal z i j,p=>⟨[(1,.rod (id48 z) (id48 i)),(-1,.rod (id48 z) (id48 j))],p,0,0,true⟩
  | .pin j,p=>pinRow (id48 j) p
  | .arc i j C,p=>
    let a:=C.normalX
    let b:=C.normalY
    ⟨[(1-a,.norm (id48 i)),(a^2+b^2-a,.norm (id48 j)),(a,.rod (id48 i) (id48 j)),
      (-2*b,.cross (id48 i) (id48 j))],p,1+a^2+b^2-2*C.offset,0,false⟩

def bounds (w : Window) (i j : Nat):ℚ×ℚ:=
  (max 0 (w.low-(w.h-(j-i):Nat)*cap),min w.high ((j-i:Nat)*cap))
def okItem (w : Window) : Observation→Bool
  | .arc i j C => decide (i<j ∧ j≤w.h ∧ C.midpoint-C.halfwidth≤(bounds w i j).1 ∧
      (bounds w i j).2≤C.midpoint+C.halfwidth) && DiskCovering.Geometry.Circle.RationalArcSupport.check C
  | .pin i=>decide (i≤w.h)
  | _=>true
def system (w : Window) := w.data.map (fun o=>o.1.row o.2)
def target (w : Window) : Terms 48 := [(1,.rod (id48 0) (id48 w.h))]
def check (w : Window) :=
  decide (0≤w.low ∧ w.low≤w.high ∧ w.high≤1) &&
  w.data.all (fun p=>okItem w p.1) &&
  Exact.Interval.RationalTrig.checkCosTurn (min w.low (1-w.high)) (-1) w.cosine &&
  Classification.UnifiedKernels.HermitianBudget.check U (2-2*w.cosine) (system w) (target w)

noncomputable section

def RealObs (z : Fin 48→Point) : Observation→Prop
  | .leg i j=>sqDist (z (id48 i)) (z (id48 j))≤(U:ℝ)^2
  | .equal u i j=>sqDist (z (id48 u)) (z (id48 i))=sqDist (z (id48 u)) (z (id48 j))
  | _=>True

theorem span_bound (g : Nat→ℝ) {h : Nat} (step : ∀k<h,0≤g (k+1)-g k ∧ g (k+1)-g k≤(cap:ℝ))
    {i j : Nat} (ij:i≤j) (jh:j≤h) :
    0≤g j-g i ∧ g j-g i≤((j-i:Nat):ℝ)*(cap:ℝ):=by
  induction j,ij using Nat.le_induction with
  | base=>simp
  | succ j ij ih=>
    have a:=step j (by omega)
    have b:=ih (by omega)
    rw [show j+1-i=j-i+1 by omega]
    push_cast
    constructor <;> linarith only [a.1,a.2,b.1,b.2]

private theorem arc_cost (w : Window) (x : Nat→ℝ) (z : Fin 48→Point)
    (pin : ∀j≤w.h,z (id48 j)=boundaryPoint (x j))
    (step : ∀k<w.h,0≤x (k+1)-x k ∧ x (k+1)-x k≤(cap:ℝ))
    (band : (w.low:ℝ)≤x w.h-x 0 ∧ x w.h-x 0≤(w.high:ℝ)) (i j : Nat)
    (C : DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) (p : ℚ) (ok : okItem w (.arc i j C)=true) :
    Realizes U z ((Observation.arc i j C).row p):=by
  obtain ⟨num,cert⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨ij,jh,dl,dh⟩:=of_decide_eq_true num
  have v:=span_bound x step ij.le jh
  have l:=span_bound x step (Nat.zero_le i) (ij.le.trans jh)
  have r:=span_bound x step jh le_rfl
  have it:((w.h-(j-i):Nat):ℝ)=(i:ℝ)+(w.h-j:Nat):=by exact_mod_cast (by omega : w.h-(j-i)=i+(w.h-j))
  have left:((bounds w i j).1:ℝ)≤x j-x i:=by
    simp only [bounds,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast]
    rw [it];apply max_le v.1
    simp only [Nat.sub_zero] at l
    nlinarith only [band.1,l.2,r.2]
  have right:x j-x i≤((bounds w i j).2:ℝ):=by
    simp only [bounds,Rat.cast_min,Rat.cast_mul,Rat.cast_natCast]
    exact le_min (by linarith only [band.2,l.1,r.1]) v.2
  have contained:|x j-x i-(C.midpoint:ℝ)|≤(C.halfwidth:ℝ):=by
    have a: (C.midpoint:ℝ)-C.halfwidth≤((bounds w i j).1:ℝ):=by exact_mod_cast dl
    have b: ((bounds w i j).2:ℝ)≤(C.midpoint:ℝ)+C.halfwidth:=by exact_mod_cast dh
    exact abs_le.mpr ⟨by linarith only [a,left],by linarith only [b,right]⟩
  have support:=DiskCovering.Geometry.Circle.RationalArcSupport.sound C cert _ contained
  change (C.offset:ℝ)≤(C.normalX:ℝ)*Real.cos (2*Real.pi*(x j-x i))+
    (C.normalY:ℝ)*Real.sin (2*Real.pi*(x j-x i)) at support
  have dotEq:dot (z (id48 i)) (z (id48 j))=Real.cos (2*Real.pi*(x j-x i)):=by
    rw [pin i (ij.le.trans jh),pin j jh,boundaryPoint_dot,
      show 2*Real.pi*(x i-x j)= -(2*Real.pi*(x j-x i)) by ring,Real.cos_neg]
  have cr:cross (z (id48 i)) (z (id48 j))=Real.sin (2*Real.pi*(x j-x i)):=by
    rw [pin i (ij.le.trans jh),pin j jh];dsimp [boundaryPoint,cross];rw [mul_sub,Real.sin_sub];ring
  have unit (v : Nat) (vh:v≤w.h):sqNorm (z (id48 v))=1:=by rw [pin v vh,boundaryPoint_sqNorm]
  constructor
  · simp only [Observation.row,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,sqDist_eq,unit i (ij.le.trans jh),unit j jh,dotEq,cr,Classification.UnifiedKernels.HermitianBudget.Row.ceiling]
    push_cast
    nlinarith only [support]
  · intro g;cases g

private theorem chord_floor (w : Window) (a b : ℝ) (base : 0≤w.low ∧ w.high≤1)
    (band : (w.low:ℝ)≤b-a ∧ b-a≤(w.high:ℝ))
    (paid : Exact.Interval.RationalTrig.checkCosTurn (min w.low (1-w.high)) (-1) w.cosine=true) :
    ((2-2*w.cosine:ℚ):ℝ)≤sqDist (boundaryPoint a) (boundaryPoint b):=by
  let t:=b-a
  let d:=min t (1-t)
  have lo:0≤(w.low:ℝ):=by exact_mod_cast base.1
  have hi:(w.high:ℝ)≤1:=by exact_mod_cast base.2
  have nonneg:0≤min (w.low:ℝ) (1-w.high):=le_min lo (by linarith)
  have cmp:min (w.low:ℝ) (1-w.high)≤d:=min_le_min band.1 (by dsimp [t];linarith only [band.2])
  have half:d≤1/2:=by
    dsimp only [d]
    by_cases h:t≤1/2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith only [le_of_not_ge h])
  have ang:=Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg (by positivity : 0≤2*Real.pi) nonneg)
    (by nlinarith only [mul_le_mul_of_nonneg_left half (by positivity:0≤2*Real.pi)] : 2*Real.pi*d≤Real.pi)
    (mul_le_mul_of_nonneg_left cmp (by positivity : 0≤2*Real.pi))
  have cos:Real.cos (2*Real.pi*d)=Real.cos (2*Real.pi*t):=by
    dsimp only [d];rcases le_total t (1-t) with left|right
    · rw [min_eq_left left]
    · rw [min_eq_right right,show 2*Real.pi*(1-t)= -(2*Real.pi*t)+2*Real.pi by ring,
        Real.cos_add_two_pi,Real.cos_neg]
  have rational:=(Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ paid).2
  push_cast at rational
  rw [cos] at ang
  rw [sqDist_eq,boundaryPoint_sqNorm,boundaryPoint_sqNorm,boundaryPoint_dot,
    show 2*Real.pi*(a-b)= -(2*Real.pi*t) by dsimp [t];ring,Real.cos_neg]
  push_cast
  linarith only [ang,rational]

theorem sound (w : Window) (accepted : check w=true) (x : Nat→ℝ) (z : Fin 48→Point)
    (pin : ∀j≤w.h,z (id48 j)=boundaryPoint (x j))
    (step : ∀k<w.h,0≤x (k+1)-x k ∧ x (k+1)-x k≤(cap:ℝ))
    (real : ∀o∈w.data,RealObs z o.1)
    (upper : x w.h-x 0≤(w.high:ℝ)) : x w.h-x 0<(w.low:ℝ):=by
  obtain ⟨hc,schur⟩:=Bool.and_eq_true_iff.mp accepted
  obtain ⟨hc,price⟩:=Bool.and_eq_true_iff.mp hc
  obtain ⟨h,rows⟩:=Bool.and_eq_true_iff.mp hc
  obtain ⟨lp,_,hi⟩:=of_decide_eq_true h
  by_contra! lower
  have band:=And.intro lower upper
  apply Classification.UnifiedKernels.HermitianBudget.sound U _ _ _ schur z
  · intro r rm
    obtain ⟨⟨o,p⟩,mem,rfl⟩:=List.mem_map.mp rm
    have ok:=List.all_eq_true.mp rows _ mem
    have trueRow:=real _ mem
    cases o with
    | leg a b=>simpa [Observation.row,Realizes,rodRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,RealObs] using trueRow
    | equal a b c=>simp [Observation.row,Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,RealObs] at trueRow ⊢;rw [trueRow];simp
    | pin a=>exact pin_at_unit _ _ _ _ (by rw [pin a (of_decide_eq_true ok),boundaryPoint_sqNorm])
    | arc i j c=>exact arc_cost w x z pin step band i j c p ok
  · simpa [target,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,pin 0 (Nat.zero_le _),pin w.h le_rfl] using chord_floor w _ _ ⟨lp,hi⟩ band price

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow
