module

public import DiskCovering.N26.Lower.B16.Ring.Phase
public import DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Spatial.Residual.B16Spatial
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le sqNorm)
open Ring.Residual.B16Ring.Metric Uniform.Residual.B16Uniform DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.N26.Lower.Candidate Candidate.Response
open DiskCovering.Geometry.UnitDiskVoronoi Exact.Certificate.CompactStream DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent
open scoped BigOperators

def scale : Nat := 100000
def phaseScale : Nat := 1000000

structure Axis where
  x : Int
  y : Int
  size : Nat
  deriving DecidableEq

def Axis.ok (d : Axis) : Bool := decide (d.x^2+d.y^2≤(d.size:ℤ)^2)
def Axis.point (d : Axis) : Point := ((d.x:ℝ),(d.y:ℝ))

def xIndex (v : Vertex) : Fin 152 := ⟨2*v.val,by omega⟩
def yIndex (v : Vertex) : Fin 152 := ⟨2*v.val+1,by omega⟩
def terms (d : Axis) (v : Vertex) := [(xIndex v,d.x),(yIndex v,d.y)]
def minus (d : Axis) : Axis := ⟨-d.x,-d.y,d.size⟩

structure PinPlane where
  pin : Anchor
  middle : Int
  halfWidth : Nat
  shift : Int
  normal : Axis
  ceiling : Int
  deriving DecidableEq

def PinPlane.mid (p : PinPlane) : ℚ := (p.middle:ℚ)/phaseScale
def PinPlane.width (p : PinPlane) : ℚ := (p.halfWidth:ℚ)/phaseScale

def PinPlane.ok (p : PinPlane) (M : Array (Array ℤ)) : Bool :=
  let a := p.mid+(p.shift:ℚ)
  let d := p.normal
  decide (p.mid-p.width≤lowerAngle M p.pin ∧ upperAngle M p.pin≤p.mid+p.width ∧ p.width≤1/2) &&
    DiskCovering.Exact.Interval.RationalTrig.checkCosTurn a ((d.x-2:ℚ)/scale) ((d.x+2:ℚ)/scale) &&
    DiskCovering.Exact.Interval.RationalTrig.checkSinTurn a ((d.y-2:ℚ)/scale) ((d.y+2:ℚ)/scale) &&
    DiskCovering.Exact.Interval.RationalTrig.checkCosTurn p.width ((4-p.ceiling:ℚ)/scale) 2

inductive Constraint where
  | rod (paid : Paid) (d : Axis)
  | unit (pin : Anchor) (d : Axis)
  | lower (p : PinPlane)
  deriving DecidableEq

def Constraint.ok (p : Uniform.Residual.B16Uniform.Packet) (M : Array (Array ℤ)) : Constraint → Bool
  | .rod r d => (Uniform.Residual.B16Uniform.endpoints r).isSome && cornerOK p r && d.ok
  | .unit _ d => d.ok
  | .lower c => c.ok M

def Constraint.row : Constraint → Row 152
  | .rod r d =>
      let (a,b) := (Uniform.Residual.B16Uniform.endpoints r).getD (0,0)
      ⟨terms d a ++ terms (minus d) b,⌈(d.size:ℚ)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u⌉⟩
  | .unit i d => ⟨terms d (pinIx i),d.size⟩
  | .lower c => ⟨terms (minus c.normal) (pinIx c.pin),c.ceiling⟩

noncomputable section
open scoped Classical

theorem norm_bound (d : Axis) (ok : d.ok=true) : length d.point≤d.size := by
  apply length_le_of_sq_le (by positivity)
  have h := of_decide_eq_true ok
  change (d.x:ℝ)^2+(d.y:ℝ)^2≤(d.size:ℝ)^2
  exact_mod_cast h

def values (z : Vertex → Point) (j : Fin 152) : ℝ :=
  let v : Vertex := ⟨j.val/2,by omega⟩
  if j.val%2=0 then (z v).1 else (z v).2

private theorem values_at (z : Vertex → Point) (v : Vertex) :
    values z (xIndex v)=(z v).1 ∧ values z (yIndex v)=(z v).2 := by
  have hy : (2*v.val+1)/2=v.val := by omega
  constructor
  · simp [values,xIndex]
  · simp [values,yIndex,hy]

theorem rowValue (r : Row 152) (x : Fin 152 → ℝ) :
    r.value x=(r.terms.map (fun t => (t.2:ℝ)*x t.1)).sum := by
  obtain ⟨l,b⟩ := r
  induction l with
  | nil => simp [DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.value,DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.coeff]
  | cons t l ih =>
    have step (i : Fin 152) : ((⟨t::l,b⟩ : Row 152).coeff i:ℝ)=
        (if t.1=i then (t.2:ℝ) else 0)+((⟨l,b⟩ : Row 152).coeff i:ℝ) := by
      simp only [DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.coeff,List.map_cons,List.sum_cons,Int.cast_add]
      split_ifs <;> simp
    simp only [DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.value,step,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,List.map_cons,List.sum_cons] at ih ⊢
    exact congrArg ((t.2:ℝ)*x t.1+·) ih

theorem plane_terms (z : Vertex → Point) (d : Axis) (v : Vertex) :
    ((terms d v).map (fun t => (t.2:ℝ)*values z t.1)).sum=dot d.point (z v) := by
  simp [terms,(values_at z v).1,(values_at z v).2,Axis.point,dot]

theorem minus_dot (d : Axis) (v : Point) : dot (minus d).point v= -(dot d.point v) := by
  simp [minus,Axis.point,dot]; ring

theorem unit_components (z : Point) (h : sqNorm z≤1) : |z.1|≤1 ∧ |z.2|≤1 := by
  dsimp [sqNorm] at h
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [h,sq_nonneg z.1,sq_nonneg z.2,sq_nonneg (z.1-1),sq_nonneg (z.1+1),
      sq_nonneg (z.2-1),sq_nonneg (z.2+1)]

private theorem approximated_dot (x y a b C S : ℝ) (hx : |x-scale*a|≤2) (hy : |y-scale*b|≤2)
    (hc : |C|≤1) (hs : |S|≤1) :
    scale*(a*C+b*S)-4≤x*C+y*S := by
  have low (u v : ℝ) (hu : |u|≤2) (hv : |v|≤1) : -(2:ℝ)≤u*v := by
    have h := neg_abs_le (u*v)
    rw [abs_mul] at h
    have bound := mul_le_mul hu hv (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
    linarith only [h,bound]
  linarith only [low _ _ hx hc,low _ _ hy hs]

theorem normalized_pin {p : PinPlane} {t : ℝ} (M : Array (Array ℤ))
    (ok : p.ok M=true) (band : (lowerAngle M p.pin:ℝ)≤t ∧ t≤(upperAngle M p.pin:ℝ)) :
    -(dot p.normal.point (boundaryPoint t))≤(p.ceiling:ℝ) := by
  have ok' : ((p.mid-p.width≤lowerAngle M p.pin ∧ upperAngle M p.pin≤p.mid+p.width ∧ p.width≤1/2) ∧
      DiskCovering.Exact.Interval.RationalTrig.checkCosTurn (p.mid+(p.shift:ℚ)) ((p.normal.x-2:ℚ)/scale) ((p.normal.x+2:ℚ)/scale)=true ∧
      DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (p.mid+(p.shift:ℚ)) ((p.normal.y-2:ℚ)/scale) ((p.normal.y+2:ℚ)/scale)=true ∧
      DiskCovering.Exact.Interval.RationalTrig.checkCosTurn p.width ((4-p.ceiling:ℚ)/scale) 2=true) := by
    simpa only [PinPlane.ok,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok
  let m := (p.mid:ℝ)
  let h := (p.width:ℝ)
  have near : |t-m|≤h := by
    obtain ⟨l,u,_⟩ := ok'.1
    have ll : m-h≤(lowerAngle M p.pin:ℝ) := by
      simpa only [m,h,Rat.cast_sub] using (Rat.cast_le (K:=ℝ)).2 l
    have uu : (upperAngle M p.pin:ℝ)≤m+h := by
      simpa only [m,h,Rat.cast_add] using (Rat.cast_le (K:=ℝ)).2 u
    exact abs_le.mpr ⟨by linarith only [band.1,ll],by linarith only [band.2,uu]⟩
  have smaller : |2*Real.pi*(t-m)|≤2*Real.pi*h := by
    rw [abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
    exact mul_le_mul_of_nonneg_left near (by positivity)
  have hi : h≤1/2 := by
    simpa only [h,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 ok'.1.2.2
  have cosnear := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (2*Real.pi*(t-m)))
    (by nlinarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le] : 2*Real.pi*h≤Real.pi) smaller
  rw [Real.cos_abs] at cosnear
  have sn := DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ ok'.2.2.1
  have cs := DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ ok'.2.1
  have low := (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ ok'.2.2.2).1
  have arg : 2*Real.pi*(m+(p.shift:ℝ))=2*Real.pi*m+(p.shift:ℝ)*(2*Real.pi) := by ring
  push_cast at sn cs low
  change _≤Real.cos (2*Real.pi*(m+(p.shift:ℝ))) ∧ _≤_ at cs
  change _≤Real.sin (2*Real.pi*(m+(p.shift:ℝ))) ∧ _≤_ at sn
  rw [arg,Real.cos_add_int_mul_two_pi] at cs
  rw [arg,Real.sin_add_int_mul_two_pi] at sn
  have dx : |(p.normal.x:ℝ)-scale*Real.cos (2*Real.pi*m)|≤2 := by
    norm_num [scale] at cs ⊢; exact abs_le.mpr ⟨by linarith only [cs.2],by linarith only [cs.1]⟩
  have dy : |(p.normal.y:ℝ)-scale*Real.sin (2*Real.pi*m)|≤2 := by
    norm_num [scale] at sn ⊢; exact abs_le.mpr ⟨by linarith only [sn.2],by linarith only [sn.1]⟩
  let t' := 2*Real.pi*t
  let m' := 2*Real.pi*m
  have charge := approximated_dot _ _ (Real.cos m') (Real.sin m') (Real.cos t') (Real.sin t')
    dx dy (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
  rw [show Real.cos m'*Real.cos t'+Real.sin m'*Real.sin t'=Real.cos (2*Real.pi*(t-m)) by
    rw [mul_sub,Real.cos_sub]; dsimp [m',t']; ring] at charge
  change (4-(p.ceiling:ℝ))/(scale:ℝ)≤Real.cos (2*Real.pi*h) at low
  dsimp [t',m'] at charge
  dsimp [boundaryPoint,Axis.point,dot]
  norm_num [scale] at low charge
  linarith only [low,cosnear,charge]

end
end DiskCovering.N26.Lower.B16.Spatial.Residual.B16Spatial
