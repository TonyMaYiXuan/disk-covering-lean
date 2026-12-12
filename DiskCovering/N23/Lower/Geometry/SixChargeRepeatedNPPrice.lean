module

public import DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate
public import DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate

@[expose] public section

/-! A single three-anchor certificate covers both original four-face
orders with a repeated NP owner. The adjacent order keeps its true PP
max twice; the alternating order keeps the repeated normal/patch arc
and the other normal's paired max. Both demands use five original arcs.
The certificate has two E records, one J record, and three joint records.
-/
namespace DiskCovering.N23.Lower.Geometry.SixChargeRepeatedNPPrice
open Root (U gapCap)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.EarJointEnvelope

structure Certificate where
  zt : DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.Certificate
  tx : DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.Certificate
  tt : DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.Certificate
  deriving DecidableEq, Repr

def arcIntercept (a : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate) : ℚ :=
  a.value-a.eta*a.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError a).hi+
    (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope a).hi*a.anchor

def jointIntercept (a : DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.Certificate) : ℚ :=
  DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.upperValue a+
    (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeLeft a).hi*a.left.anchor+
    (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeRight a).hi*a.right.anchor

def zNormal (d : Certificate) : ℚ := (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.zt.left).lo
def xNormal (d : Certificate) : ℚ := (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.tx.right).lo
def zJoint (d : Certificate) : ℚ := (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeLeft d.zt).lo
def tFirst (d : Certificate) : ℚ := (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeRight d.zt).lo
def tSecond (d : Certificate) : ℚ := (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeLeft d.tx).lo
def xJoint (d : Certificate) : ℚ := (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeRight d.tx).lo
def altLeft (d : Certificate) : ℚ := (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeLeft d.tt).lo
def altRight (d : Certificate) : ℚ := (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeRight d.tt).lo

def adjacentConstant (d : Certificate) : ℚ :=
  arcIntercept d.zt.left+arcIntercept d.tx.right+jointIntercept d.zt+jointIntercept d.tx
def alternatingConstant (d : Certificate) : ℚ :=
  arcIntercept d.zt.left+arcIntercept d.tx.right+jointIntercept d.zt+jointIntercept d.tt

def LinkFacts (d : Certificate) : Prop :=
  d.zt.left.kind=.E ∧ d.tx.right.kind=.E ∧ d.zt.left.eta=0 ∧
  d.tx.left=d.zt.right ∧ d.tt.left=d.zt.right ∧ d.tt.right=d.zt.right

def SlopeFacts (d : Certificate) : Prop :=
  0≤tFirst d ∧ 0≤tSecond d ∧ 0≤xJoint d ∧ 0≤altLeft d ∧ 0≤altRight d ∧
  3/2≤zNormal d+zJoint d ∧
  3/2≤xNormal d+(2/7)*xJoint d ∧ 3/2≤(5/7)*xJoint d ∧
  3/2≤(tFirst d+tSecond d)/2 ∧
  3/2≤xNormal d+(2/7)*tFirst d ∧ 3/2≤(5/7)*tFirst d ∧
  3/2≤altLeft d ∧ 3/2≤altRight d

def BudgetFacts (d : Certificate) : Prop :=
  adjacentConstant d-(3/2)*(1-9*gapCap)≤99/100 ∧
  alternatingConstant d-(3/2)*(1-9*gapCap)≤49/50

instance (d : Certificate) : Decidable (LinkFacts d) := by unfold LinkFacts;infer_instance
instance (d : Certificate) : Decidable (SlopeFacts d) := by unfold SlopeFacts;infer_instance
instance (d : Certificate) : Decidable (BudgetFacts d) := by unfold BudgetFacts;infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check d.zt && DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check d.tx &&
    DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check d.tt && decide (LinkFacts d) &&
    decide (SlopeFacts d) && decide (BudgetFacts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check d.zt=true ∧
    DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check d.tx=true ∧
    DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check d.tt=true ∧
    LinkFacts d ∧ SlopeFacts d ∧ BudgetFacts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,
    of_decide_eq_true h.1.1.2,of_decide_eq_true h.1.2,of_decide_eq_true h.2⟩

noncomputable section

def adjacentCapacity (z x a b v : ℝ) : ℝ :=
  pricedEnvelope .E U 0 z+pricedEnvelope .E U 0 x+
    joint 0 z (max a b)+joint 0 (max a b) (max x v)

def alternatingCapacity (z x u v w : ℝ) : ℝ :=
  pricedEnvelope .E U 0 z+pricedEnvelope .E U 0 x+
    joint 0 z (max x u)+joint 0 (max x v) (max z w)

private theorem normal_line {a : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.Certificate}
    (h : DiskCovering.N23.Lower.Geometry.EarPriceCertificate.check a=true) (hk : a.kind=.E) (hη : a.eta=0)
    {x : ℝ} (hx : x∈physicalDomain U) :
    pricedEnvelope .E U 0 x≤(arcIntercept a : ℝ)-
      ((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope a).lo : ℝ)*x := by
  have hh:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope h hx
  rw [hk,hη] at hh
  simpa only [arcIntercept,hη,zero_mul,sub_zero,Rat.cast_add,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_zero] using hh

private theorem joint_line {a : DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.Certificate}
    (h : DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check a=true) (hη : a.left.eta=0)
    {x y : ℝ} (hx : x∈physicalDomain U) (hy : y∈physicalDomain U) :
    joint 0 x y≤(jointIntercept a : ℝ)-
      ((DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeLeft a).lo : ℝ)*x-
      ((DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeRight a).lo : ℝ)*y := by
  have hh:=DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.linear_joint h hx hy
  rw [hη] at hh
  simpa only [jointIntercept,Rat.cast_add,Rat.cast_mul,Rat.cast_zero] using hh

private theorem eta_links {d : Certificate} (h : check d=true) :
    d.zt.left.eta=0 ∧ d.tx.left.eta=0 ∧ d.tx.right.eta=0 ∧ d.tt.left.eta=0 := by
  obtain ⟨hp,hq,_,hl,_,_⟩:=check_parts h
  obtain ⟨_,_,hz,hqleft,htleft,_⟩:=hl
  have ht : d.zt.right.eta=0:=
    ((DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check_facts hp).2.2.1).symm.trans hz
  have hql : d.tx.left.eta=0:=by rw [hqleft,ht]
  have hqr : d.tx.right.eta=0:=
    ((DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check_facts hq).2.2.1).symm.trans hql
  exact ⟨hz,hql,hqr,by rw [htleft,ht]⟩

private theorem max_two_sevenths (x u : ℝ) : (2/7)*x+(5/7)*u≤max x u := by
  linarith only [le_max_left x u,le_max_right x u]

theorem adjacent_plane {d : Certificate} (h : check d=true)
    {z x a b v : ℝ} (hz : z∈physicalDomain U) (hx : x∈physicalDomain U)
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) (hv : v∈physicalDomain U) :
    adjacentCapacity z x a b v≤(adjacentConstant d : ℝ)-
      ((zNormal d : ℝ)+(zJoint d : ℝ))*z-
      ((xNormal d : ℝ)+(2/7)*(xJoint d : ℝ))*x-
      ((5/7)*(xJoint d : ℝ))*v-
      (((tFirst d : ℝ)+(tSecond d : ℝ))/2)*(a+b) := by
  obtain ⟨hp,hq,_,hl,hs,_⟩:=check_parts h
  obtain ⟨hkz,hkx,_⟩:=hl
  obtain ⟨hzη,hqlη,hqrη,_⟩:=eta_links h
  have hnz:=normal_line (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check_facts hp).1 hkz hzη hz
  have hnx:=normal_line (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check_facts hq).2.1 hkx hqrη hx
  have hp':=joint_line hp hzη hz (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical ha hb)
  have hq':=joint_line hq hqlη (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical ha hb)
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical hx hv)
  have hpos : (0 : ℝ)≤(tFirst d : ℝ)+(tSecond d : ℝ) := by
    exact_mod_cast add_nonneg hs.1 hs.2.1
  have hqx : (0 : ℝ)≤(xJoint d : ℝ):=by exact_mod_cast hs.2.2.1
  have hmaxab:=mul_le_mul_of_nonneg_left
    (show (a+b)/2≤max a b by linarith only [le_max_left a b,le_max_right a b]) hpos
  have hmaxxv:=mul_le_mul_of_nonneg_left (max_two_sevenths x v) hqx
  simp only [adjacentCapacity,adjacentConstant,zNormal,xNormal,zJoint,tFirst,tSecond,
    xJoint,Rat.cast_add] at *
  nlinarith only [hnz,hnx,hp',hq',hmaxab,hmaxxv]

theorem alternating_plane {d : Certificate} (h : check d=true)
    {z x u v w : ℝ} (hz : z∈physicalDomain U) (hx : x∈physicalDomain U)
    (hu : u∈physicalDomain U) (hv : v∈physicalDomain U) (hw : w∈physicalDomain U) :
    alternatingCapacity z x u v w≤(alternatingConstant d : ℝ)-
      ((zNormal d : ℝ)+(zJoint d : ℝ))*z-
      ((xNormal d : ℝ)+(2/7)*(tFirst d : ℝ))*x-
      ((5/7)*(tFirst d : ℝ))*u-
      (altLeft d : ℝ)*v-(altRight d : ℝ)*w := by
  obtain ⟨hp,hq,ht,hl,hs,_⟩:=check_parts h
  obtain ⟨hkz,hkx,_⟩:=hl
  obtain ⟨hzη,_,hqrη,htη⟩:=eta_links h
  have hnz:=normal_line (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check_facts hp).1 hkz hzη hz
  have hnx:=normal_line (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check_facts hq).2.1 hkx hqrη hx
  have hp':=joint_line hp hzη hz (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical hx hu)
  have ht':=joint_line ht htη (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical hx hv)
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical hz hw)
  have hpt : (0 : ℝ)≤(tFirst d : ℝ):=by exact_mod_cast hs.1
  have htl : (0 : ℝ)≤(altLeft d : ℝ):=by exact_mod_cast hs.2.2.2.1
  have htr : (0 : ℝ)≤(altRight d : ℝ):=by exact_mod_cast hs.2.2.2.2.1
  have hmaxxu:=mul_le_mul_of_nonneg_left (max_two_sevenths x u) hpt
  have hmaxxv:=mul_le_mul_of_nonneg_left (le_max_right x v) htl
  have hmaxzw:=mul_le_mul_of_nonneg_left (le_max_right z w) htr
  simp only [alternatingCapacity,alternatingConstant,zNormal,xNormal,zJoint,tFirst,
    altLeft,altRight,Rat.cast_add] at *
  nlinarith only [hnz,hnx,hp',ht',hmaxxu,hmaxxv,hmaxzw]

private theorem five_arc_finish {a b c d e A B C D E k l : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (he : 0≤e)
    (hA : 3/2≤A) (hB : 3/2≤B) (hC : 3/2≤C) (hD : 3/2≤D) (hE : 3/2≤E)
    (hbudget : k-(3/2)*(1-9*(gapCap : ℝ))≤l)
    (hresource : 1-9*(gapCap : ℝ)≤a+b+c+d+e) :
    k-A*a-B*b-C*c-D*d-E*e≤l := by
  have h0:=mul_le_mul_of_nonneg_right hA ha
  have h1:=mul_le_mul_of_nonneg_right hB hb
  have h2:=mul_le_mul_of_nonneg_right hC hc
  have h3:=mul_le_mul_of_nonneg_right hD hd
  have h4:=mul_le_mul_of_nonneg_right hE he
  nlinarith only [h0,h1,h2,h3,h4,hbudget,hresource]

theorem adjacent_sound {d : Certificate} (h : check d=true)
    {z x a b v : ℝ} (hz : z∈physicalDomain U) (hx : x∈physicalDomain U)
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U) (hv : v∈physicalDomain U)
    (hr : 1-9*(gapCap : ℝ)≤z+x+a+b+v) : adjacentCapacity z x a b v≤99/100 := by
  obtain ⟨_,_,_,_,hs,hbudget⟩:=check_parts h
  obtain ⟨_,_,_,_,_,hZ,hX,hV,hAB,_⟩:=hs
  have hZ' : (3/2 : ℝ)≤(zNormal d : ℝ)+(zJoint d : ℝ):=by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hZ
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hX' : (3/2 : ℝ)≤(xNormal d : ℝ)+(2/7)*(xJoint d : ℝ):=by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hX
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hV' : (3/2 : ℝ)≤(5/7)*(xJoint d : ℝ):=by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hV
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hAB' : (3/2 : ℝ)≤((tFirst d : ℝ)+(tSecond d : ℝ))/2:=by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hAB
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hb' : (adjacentConstant d : ℝ)-(3/2)*(1-9*(gapCap : ℝ))≤99/100 := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hbudget.1
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hfinish:=five_arc_finish hz.1 hx.1 ha.1 hb.1 hv.1
    hZ' hX' hAB' hAB' hV' hb' hr
  have hplane:=adjacent_plane h hz hx ha hb hv
  nlinarith only [hfinish,hplane]

theorem alternating_sound {d : Certificate} (h : check d=true)
    {z x u v w : ℝ} (hz : z∈physicalDomain U) (hx : x∈physicalDomain U)
    (hu : u∈physicalDomain U) (hv : v∈physicalDomain U) (hw : w∈physicalDomain U)
    (hr : 1-9*(gapCap : ℝ)≤z+x+u+v+w) : alternatingCapacity z x u v w≤49/50 := by
  obtain ⟨_,_,_,_,hs,hbudget⟩:=check_parts h
  obtain ⟨_,_,_,_,_,hZ,_,_,_,hX,hU,hV,hW⟩:=hs
  have hZ' : (3/2 : ℝ)≤(zNormal d : ℝ)+(zJoint d : ℝ):=by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hZ
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hX' : (3/2 : ℝ)≤(xNormal d : ℝ)+(2/7)*(tFirst d : ℝ):=by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hX
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hU' : (3/2 : ℝ)≤(5/7)*(tFirst d : ℝ):=by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hU
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hV' : (3/2 : ℝ)≤(altLeft d : ℝ):=by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hV
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hW' : (3/2 : ℝ)≤(altRight d : ℝ):=by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hW
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hb' : (alternatingConstant d : ℝ)-(3/2)*(1-9*(gapCap : ℝ))≤49/50 := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hbudget.2
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hfinish:=five_arc_finish hz.1 hx.1 hu.1 hv.1 hw.1
    hZ' hX' hU' hV' hW' hb' hr
  exact (alternating_plane h hz hx hu hv hw).trans hfinish

end
end DiskCovering.N23.Lower.Geometry.SixChargeRepeatedNPPrice
