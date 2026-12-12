module

public import DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate
public import DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate

@[expose] public section

/-! Two real normal faces and two adjacent real patches with one
repeated PP owner. The common PP endpoint has one original arc z.
Each whole patch keeps its joint chord envelope and its opposite
max-paired raw arcs. A single supporting plane at two fixed radial
anchors suffices; no angular or configuration subdivision is used.
-/
namespace DiskCovering.N23.Lower.Geometry.SixChargeRepeatedPPPrice
open Root (U gapCap)

open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.EarJointEnvelope

abbrev Certificate:=DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.Certificate

def normalSlope (d : Certificate) : ℚ :=
  (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.left).lo
def leftSlope (d : Certificate) : ℚ :=
  (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeLeft d).lo
def rightSlope (d : Certificate) : ℚ :=
  (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeRight d).lo
def normalValue (d : Certificate) : ℚ :=
  d.left.value-d.left.eta*d.left.phase+(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.phaseError d.left).hi

def constantTerm (d : Certificate) : ℚ :=
  2*normalValue d+2*DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.upperValue d+
    2*((DiskCovering.N23.Lower.Geometry.EarPriceCertificate.negativeSlope d.left).hi+
      (DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeLeft d).hi)*d.left.anchor+
    2*(DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeRight d).hi*d.right.anchor

def limit : ℚ := 499/500

def Facts (d : Certificate) : Prop :=
  d.left.kind=.E ∧ d.left.eta=0 ∧
  0≤leftSlope d ∧
  3/2≤normalSlope d+leftSlope d/3 ∧
  3/2≤(2/3)*leftSlope d ∧
  3/2≤2*rightSlope d ∧
  constantTerm d-(3/2)*(1-9*gapCap)≤limit

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts;infer_instance

def check (d : Certificate) : Bool := DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check d && decide (Facts d)

theorem check_parts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check d=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1,of_decide_eq_true h.2⟩

noncomputable section

/-- Four nonshared original arcs and the single repeated PP arc.
Both common-chord terms use exactly that same z.
-/
def capacity (x y u v z : ℝ) : ℝ :=
  pricedEnvelope .E U 0 x+pricedEnvelope .E U 0 y+
    joint 0 (max x u) z+joint 0 (max y v) z

private theorem max_third (x u : ℝ) : x/3+(2/3)*u≤max x u := by
  have hx:=le_max_left x u
  have hu:=le_max_right x u
  linarith only [hx,hu]

theorem supporting_plane {d : Certificate} (h : check d=true)
    {x y u v z : ℝ}
    (hx : x∈physicalDomain U) (hy : y∈physicalDomain U)
    (hu : u∈physicalDomain U) (hv : v∈physicalDomain U)
    (hz : z∈physicalDomain U) :
    capacity x y u v z≤(constantTerm d : ℝ)-
      ((normalSlope d : ℝ)+(leftSlope d : ℝ)/3)*(x+y)-
      ((2/3 : ℝ)*(leftSlope d : ℝ))*(u+v)-2*(rightSlope d : ℝ)*z := by
  obtain ⟨hc,hkind,hη,hL,_⟩:=check_parts h
  have hleft:=(DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check_facts hc).1
  have hnx:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope hleft hx
  have hny:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope hleft hy
  have hp:=DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.linear_joint hc
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical hx hu) hz
  have hq:=DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.linear_joint hc
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical hy hv) hz
  have hLR : (0 : ℝ)≤(leftSlope d : ℝ):=by exact_mod_cast hL
  have hmx:=mul_le_mul_of_nonneg_left (max_third x u) hLR
  have hmy:=mul_le_mul_of_nonneg_left (max_third y v) hLR
  rw [hkind,hη] at hnx hny
  rw [hη] at hp hq
  norm_num only [Rat.cast_zero] at hnx hny hp hq
  simp only [capacity,constantTerm,normalValue,normalSlope,leftSlope,rightSlope,
    hη,zero_mul,sub_zero,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] at *
  linarith only [hnx,hny,hp,hq,hmx,hmy]

theorem sound {d : Certificate} (h : check d=true)
    {x y u v z : ℝ}
    (hx : x∈physicalDomain U) (hy : y∈physicalDomain U)
    (hu : u∈physicalDomain U) (hv : v∈physicalDomain U)
    (hz : z∈physicalDomain U)
    (hresource : 1-9*(gapCap : ℝ)≤x+y+u+v+z) :
    capacity x y u v z≤(limit : ℝ) := by
  obtain ⟨_,_,_,_,hN,hP,hZ,hbudget⟩:=check_parts h
  have hNR : (3/2 : ℝ)≤(normalSlope d : ℝ)+(leftSlope d : ℝ)/3 := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hN
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hPR : (3/2 : ℝ)≤(2/3 : ℝ)*(leftSlope d : ℝ) := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hP
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hZR : (3/2 : ℝ)≤2*(rightSlope d : ℝ) := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hZ
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hn:=mul_le_mul_of_nonneg_right hNR (add_nonneg hx.1 hy.1)
  have hp:=mul_le_mul_of_nonneg_right hPR (add_nonneg hu.1 hv.1)
  have hz':=mul_le_mul_of_nonneg_right hZR hz.1
  have hb : (constantTerm d : ℝ)-(3/2)*(1-9*(gapCap : ℝ))≤(limit : ℝ) := by
    have castBound := (Rat.cast_le (K:=ℝ)).mpr hbudget
    norm_num only [U, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_pow] at castBound ⊢
    exact castBound
  have hplane:=supporting_plane h hx hy hu hv hz
  linarith only [hplane,hn,hp,hz',hb,hresource]

theorem strict {d : Certificate} (h : check d=true)
    {x y u v z : ℝ}
    (hx : x∈physicalDomain U) (hy : y∈physicalDomain U)
    (hu : u∈physicalDomain U) (hv : v∈physicalDomain U)
    (hz : z∈physicalDomain U)
    (hresource : 1-9*(gapCap : ℝ)≤x+y+u+v+z) :
    capacity x y u v z<1 :=
  (sound h hx hy hu hv hz hresource).trans_lt (by norm_num [limit])

end
end DiskCovering.N23.Lower.Geometry.SixChargeRepeatedPPPrice
