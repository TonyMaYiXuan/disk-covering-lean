module

public import DiskCovering.N29.Lower.B17.Fan.Telescoping
meta import DiskCovering.N29.Lower.B17.Fan.Telescoping
public import DiskCovering.Energy.Analytic.RadialEndpointCapacity
meta import DiskCovering.Energy.Analytic.RadialEndpointCapacity

@[expose] public section

section
section
section
section
/-! Exact continuous interpretation of a source squared-chord bucket. Square
roots are only used in the producer: their outward directions and both
arccos endpoints are checked again on rationals here. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
open Classification.B17Unit22.FanOuter (endpoint_cap)
open Exact.Interval Exact.Interval.ScalarTrigInterval

structure CapRow where
  i : Nat
  chord : Nat
  cosLo : Nat
  cosHi : Nat
  angleLo : Nat
  angleHi : Nat
  maximum : Nat
deriving DecidableEq, Inhabited

def cu (row : CapRow) := (row.chord:ℚ)/10000000
def Cℓ (row : CapRow) := (row.cosLo:ℚ)/10000000
def Cᵤ (row : CapRow) := (row.cosHi:ℚ)/10000000
def Aℓ (row : CapRow) := (row.angleLo:ℚ)/20000
def Aᵤ (row : CapRow) := (row.angleHi:ℚ)/20000
def loSq (row : CapRow) := (row.i:ℚ)/8192
def hiSq (row : CapRow) := ((min 32768 (row.i+1):Nat):ℚ)/8192
def cost (row : CapRow) := (row.maximum:ℚ)/10000000

def checkCap (v : CapRow) : Bool := decide (
    v.i≤32768 ∧ 0≤cu v ∧ hiSq v≤(cu v)^2 ∧ 0≤Cℓ v ∧ Cℓ v≤1 ∧ 0≤Cᵤ v ∧
    (Cℓ v)^2≤1-hiSq v/4 ∧ 1-loSq v/4≤(Cᵤ v)^2 ∧
    0≤Aℓ v ∧ Aℓ v≤3 ∧ 0≤Aᵤ v ∧ Aᵤ v≤3 ∧
    (Aℓ v=0 ∨ Cᵤ v≤(Exact.Interval.RationalTrig.cosRadianBounds (Aℓ v)).1) ∧
    (Exact.Interval.RationalTrig.cosRadianBounds (Aᵤ v)).2≤Cℓ v ∧
    cu v*(1+Cᵤ v)/2+DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta*Aᵤ v≤cost v ∧
    cu v*(1-Cℓ v)/2+DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta*(piBounds.hi-Aℓ v)≤cost v)

theorem cap_sound {v : CapRow} (ok : checkCap v=true)
    {d R β : ℝ} (dp : 0<d) (r0 : 0≤R) (r1 : R≤1) (br : β∈Set.Ioo (0:ℝ) Real.pi)
    (side : d=2*R*Real.sin β) (bin : (loSq v:ℝ)≤d^2 ∧ d^2≤(hiSq v:ℝ)) :
    R^2*(Real.sin (2*β)/2+Real.sin β)+(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ)*β≤(cost v:ℝ) := by
  obtain ⟨_,dc,du,lc,one,uc,l2,u2,al0,al3,au0,au3,al,au,small,big⟩ := of_decide_eq_true ok
  let φ := Real.arcsin (d/2)
  have half : d/2≤1 := by nlinarith only [side,mul_le_mul_of_nonneg_left (Real.sin_le_one β) r0,r1]
  have sinφ : Real.sin φ=d/2 := Real.sin_arcsin (by linarith only [dp]) half
  have φ0 : 0≤φ := by dsimp [φ];simpa using (Real.arcsin_le_arcsin (show 0≤d/2 by linarith))
  have φ2 : φ≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have cp := Real.cos_nonneg_of_mem_Icc (show φ∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith only [φ0,Real.pi_pos],φ2⟩)
  have eq : (Real.cos φ)^2=1-d^2/4 := by have h := Real.sin_sq_add_cos_sq φ;rw [sinφ] at h;nlinarith only [h]
  have ub : d≤(cu v:ℝ) := (sq_le_sq₀ dp.le (by exact_mod_cast dc)).mp (bin.2.trans (by exact_mod_cast du))
  have cl : (Cℓ v:ℝ)≤Real.cos φ := by
    apply (sq_le_sq₀ (by exact_mod_cast lc) cp).mp
    rw [eq]
    have h : (Cℓ v:ℝ)^2≤1-(hiSq v:ℝ)/4 := by exact_mod_cast l2
    linarith only [h,bin.2]
  have ch : Real.cos φ≤(Cᵤ v:ℝ) := by
    apply (sq_le_sq₀ cp (by exact_mod_cast uc)).mp
    rw [eq]
    have h : 1-(loSq v:ℝ)/4≤(Cᵤ v:ℝ)^2 := by exact_mod_cast u2
    linarith only [h,bin.1]
  have hav (x y : ℝ) (x0 : 0≤x) (xπ : x≤Real.pi) (y0 : 0≤y) (yπ : y≤Real.pi)
      (cc : Real.cos y≤Real.cos x) : x≤y := by
    have c := Real.arccos_le_arccos cc
    rwa [Real.arccos_cos x0 xπ,Real.arccos_cos y0 yπ] at c
  have φπ : φ≤Real.pi := by linarith only [φ2,Real.pi_pos]
  have x0 : (0:ℝ)≤Aℓ v := by exact_mod_cast al0
  have y0 : (0:ℝ)≤Aᵤ v := by exact_mod_cast au0
  have x3 : (Aℓ v:ℝ)≤3 := by exact_mod_cast al3
  have y3 : (Aᵤ v:ℝ)≤3 := by exact_mod_cast au3
  have below : (Aℓ v:ℝ)≤φ := by
    rcases al with zero | guard
    · rw [zero];simpa using φ0
    · have s := (Exact.Interval.RationalTrig.cosRadian_enclosed (Aℓ v) (by rw [abs_of_nonneg al0];linarith only [al3])).1
      exact hav _ _ x0 (x3.trans Real.pi_gt_three.le) φ0 φπ (ch.trans ((show (Cᵤ v:ℝ)≤((Exact.Interval.RationalTrig.cosRadianBounds (Aℓ v)).1:ℝ) by exact_mod_cast guard).trans s))
  have above : φ≤(Aᵤ v:ℝ) := by
    have s := (Exact.Interval.RationalTrig.cosRadian_enclosed (Aᵤ v) (by rw [abs_of_nonneg au0];linarith only [au3])).2
    have guard : ((Exact.Interval.RationalTrig.cosRadianBounds (Aᵤ v)).2:ℝ)≤(Cℓ v:ℝ) := by exact_mod_cast au
    exact hav _ _ φ0 φπ y0 (y3.trans Real.pi_gt_three.le) (s.trans (guard.trans cl))
  have rate : 0≤(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ) := by norm_num [DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta]
  have acute : (cu v:ℝ)*(1+(Cᵤ v:ℝ))/2+(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ)*(Aᵤ v:ℝ)≤(cost v:ℝ) := by exact_mod_cast small
  have obtuse : (cu v:ℝ)*(1-(Cℓ v:ℝ))/2+(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ)*(piBounds.hi-(Aℓ v:ℝ))≤(cost v:ℝ) := by exact_mod_cast big
  have A := mul_le_mul ub (add_le_add_left ch 1) (by linarith only [cp]) (by exact_mod_cast dc)
  have B := mul_le_mul ub (sub_le_sub_left cl 1) (by linarith only [Real.cos_le_one φ]) (by exact_mod_cast dc)
  apply (endpoint_cap (k:=(DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta:ℝ)) dp r0 r1 br side).trans
  apply max_le
  · linarith only [A,acute,mul_le_mul_of_nonneg_left above rate]
  · linarith only [B,obtuse,mul_le_mul_of_nonneg_left (sub_le_sub pi_contains.2 below) rate]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
def originalCaps : Array CapRow := #[⟨0,110486,9999847,10000000,0,111,14137168⟩, ⟨1,156250,9999694,9999848,110,157,14112420⟩, ⟨2,191367,9999542,9999695,156,192,14102072⟩, ⟨8191,10000000,8660254,8660431,10471,10472,12451065⟩, ⟨8192,10000611,8660077,8660255,10471,10473,12451195⟩, ⟨9406,10715949,8443465,8443647,11308,11310,12426855⟩, ⟨9407,10716518,8443285,8443466,11309,11310,12427237⟩, ⟨16384,14142568,7070852,7071068,15707,15709,15605963⟩, ⟨24576,17320861,4999694,5000000,20943,20945,17703271⟩, ⟨32767,20000000,0,55243,31305,31416,17123843⟩, ⟨32768,20000000,0,0,31415,31416,17068792⟩]
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
open Geometry.Basic (cross length length_sq sqDist_pos vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral Classification.B17Unit22.FanTriangle DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger

theorem source_caps : originalCaps.toList.all checkCap=true := by native_decide

/-- Actual SOO net charge on an independently checked original bucket. The
bucket condition is a condition on the squared distance of the two physical
owners, so overlapping closed endpoints cause no branch ambiguity. -/
theorem actual_bucket {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1) {j : Nat} (index : j∈1::ordinary)
    {v : CapRow} (cert : checkCap v=true) : let p := scaled d label
    let a := p (chord j).1
    let b := p (chord j).2
    (loSq v:ℝ)≤sqDist a b → sqDist a b≤(hiSq v:ℝ) →
    length a*length b*Real.sin (angle p j)/2-((price:ℝ)-(eta:ℝ))*angle p j-(cost v:ℝ)≤net word p j := by
  dsimp only
  intro low high
  let p := scaled d label
  let a := p (chord j).1
  let b := p (chord j).2
  let S := p (row j).a
  let β := shellAngle word p j
  have pos : 0<cross (vsub a S) (vsub b S) := shell_orientation L freq order real index
  have br : β∈Set.Ioo (0:ℝ) Real.pi := Geometry.Basic.VectorAngle.angle_pos_lt_pi_of_cross_pos pos
  have ne : a≠b := by intro equal;rw [equal] at pos;dsimp [cross] at pos;nlinarith only [pos]
  let D := length (vsub a b)
  have dp : 0<D := Real.sqrt_pos.mpr (sqDist_pos ne)
  have d2 : D^2=sqDist a b := length_sq _
  obtain ⟨R,rl,ru,base,_,nett⟩ := face_charge L freq cap real index
  have non : 0≤2*R*Real.sin β := mul_nonneg (by linarith only [rl]) (Real.sin_pos_of_pos_of_lt_pi br.1 br.2).le
  have eq : D=2*R*Real.sin β := (sq_eq_sq₀ dp.le non).mp (by rw [d2];change sqDist a b=4*R^2*(Real.sin β)^2 at base;rw [base];ring)
  have upper := cap_sound cert dp rl ru br eq (by rw [d2];exact ⟨low,high⟩)
  change length a*length b*Real.sin (angle p j)/2-((price:ℝ)-(eta:ℝ))*angle p j-
    R^2*(Real.sin (2*β)/2+Real.sin β)-(eta:ℝ)*β≤net word p j at nett
  change length a*length b*Real.sin (angle p j)/2-((price:ℝ)-(eta:ℝ))*angle p j-(cost v:ℝ)≤net word p j
  linarith only [upper,nett]

theorem actual_source_bucket {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1) {j : Nat} (index : j∈1::ordinary)
    {v : CapRow} (member : v∈originalCaps.toList) : let p := scaled d label
    let a := p (chord j).1
    let b := p (chord j).2
    (loSq v:ℝ)≤sqDist a b → sqDist a b≤(hiSq v:ℝ) →
    length a*length b*Real.sin (angle p j)/2-((price:ℝ)-(eta:ℝ))*angle p j-(cost v:ℝ)≤net word p j :=
  actual_bucket L freq cap order real index (List.all_eq_true.mp source_caps v member)

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
end

/-! The clipped SOO crosses precisely the two supporting handovers of the
removed ear. Each uses its original rim witness, with no shared switch
point assumed between the two sides. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
open Geometry.Basic (dot length length_nonneg length_sq sqNorm)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample

noncomputable def earCap := Real.arcsin (1/(q:ℝ))
noncomputable def clippedFoot (x : ℝ) := min (foot x) earCap

theorem capped_handover {w : List Int} {p : Nat→Point} (D : Ring w p) (i : Fin 17) :
    |Geometry.Basic.SignedAngle.value (p i.val) (p ((i.val+1)%17))|≤
      clippedFoot (length (p i.val))+clippedFoot (length (p ((i.val+1)%17))) := by
  let a := p i.val
  let j : Fin 17 := ⟨(i.val+1)%17,Nat.mod_lt _ (by decide)⟩
  let b := p j.val
  obtain ⟨z,norm,left,right⟩ := D.switches i
  have zl : length z=(q:ℝ) := (sq_eq_sq₀ (length_nonneg _) (by norm_num [q])).mp ((length_sq _).trans norm)
  have bound (v : Fin 17) (h : sqDist (p v.val) z≤1) : Geometry.Basic.VectorAngle.angle z (p v.val)≤clippedFoot (length (p v.val)) := by
    apply le_min
    · rw [Geometry.Basic.VectorAngle.angle_symm];apply individual_foot zl _ h;linarith only [(D.radial v).1]
    · have c := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (w:=z) (x:=p v.val) (r:=1) (by norm_num)
            (by rw [zl];norm_num [q]) (by simpa using h)
      simpa only [earCap,zl] using c
  have pos (v : Fin 17) (h : sqDist (p v.val) z≤1) : 0<dot z (p v.val) := by
    apply Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (by norm_num) (by linarith only [(D.radial v).1])
    rw [show sqDist z (p v.val)=sqDist (p v.val) z by dsimp [sqDist];ring]
    simpa using h
  have center : 0<dot z z := by rw [show dot z z=sqNorm z by dsimp [sqNorm,dot];ring,norm];norm_num [q]
  have chain := Geometry.Basic.SignedAngle.value_add_of_halfPlane (pos i left) center (pos j right)
  rw [←chain]
  apply (abs_add_le _ _).trans
  rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.VectorAngle.angle_symm (p i.val) z]
  exact add_le_add (bound i left) (bound j right)

theorem jump_handover {w : List Int} {p : Nat→Point} (D : Ring w p) :
    |angle p 1|≤foot (length (p 0))+foot (length (p 2))+2*earCap := by
  obtain ⟨o,h⟩ := D.common 0
  change ∀ i ∈ [0,1,2],sqDist (p i) o≤1 at h
  have pos (i : Fin 17) (m : i.val∈[0,1,2]) : 0<dot o (p i.val) := by
    apply Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (by norm_num) (by linarith only [(D.radial i).1])
    rw [show sqDist o (p i.val)=sqDist (p i.val) o by dsimp [sqDist];ring]
    simpa using h i.val m
  have sum := Geometry.Basic.SignedAngle.value_add_of_halfPlane (pos 0 (by decide)) (pos 1 (by decide)) (pos 2 (by decide))
  change Geometry.Basic.SignedAngle.value (p 0) (p 1)+Geometry.Basic.SignedAngle.value (p 1) (p 2)=Geometry.Basic.SignedAngle.value (p 0) (p 2) at sum
  change |Geometry.Basic.SignedAngle.value (p 0) (p 2)|≤_
  rw [←sum];apply (abs_add_le _ _).trans
  have a := capped_handover D 0
  have b := capped_handover D 1
  change |Geometry.Basic.SignedAngle.value (p 0) (p 1)|≤clippedFoot (length (p 0))+clippedFoot (length (p 1)) at a
  change |Geometry.Basic.SignedAngle.value (p 1) (p 2)|≤clippedFoot (length (p 1))+clippedFoot (length (p 2)) at b
  unfold clippedFoot at a b
  linarith only [a,b,min_le_left (foot (length (p 0))) earCap,min_le_right (foot (length (p 1))) earCap,
    min_le_left (foot (length (p 2))) earCap]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
end

/-! The two end charts have the same rotation and shell radius. A half-plane
reflection provides the nonnegative angles of the scalar endpoint majorant,
including an endpoint exactly on the horizontal axis. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
open Geometry.Basic (Rotation cross dot length length_nonneg length_sq sqNorm vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger

structure DomainFor (e s u g : ℝ) : Prop where
  values : ∃ a b v : ℝ, a∈Set.Icc (0:ℝ) (61/100) ∧ b∈Set.Icc (0:ℝ) Real.pi ∧
    v∈Set.Icc (0:ℝ) 2 ∧ u*Real.cos a-s=v*Real.cos b ∧ u*Real.sin a=v*Real.sin b ∧
    v^2=(u-s)^2+2*u*s*(1-Real.cos a) ∧
    |g|=|s*u*Real.sin a/2-e*b-((price:ℝ)-(eta:ℝ))*a|

abbrev EndpointDomain := DomainFor (eta:ℝ)

private theorem axial (y : Point) :
    y.1=length y*Real.cos (az y) ∧ y.2=length y*Real.sin (az y) := by
  have x := Geometry.Basic.SignedAngle.gram_value axis y
  have z := Geometry.Basic.SignedAngle.cross_value axis y
  have unit : length axis=1 := by norm_num [length,axis,sqNorm]
  rw [unit] at x z
  simpa only [one_mul,axis,dot,cross,zero_mul,add_zero,sub_zero,az] using And.intro x z

private theorem horizontal (x : ℝ) (h : 0<x) : length (x,0)=x := by
  simp [length,sqNorm,Real.sqrt_sq,h.le]

/-- The physical chord length and both oriented endpoint arguments are
simultaneously reflected. Arbitrary real angular prices share this frame. -/
theorem polar (s : ℝ) (y : Point) (sp : 0<s) (low : (3609/800-1:ℝ)≤length y) (rod : sqDist y (s,0)≤4) :
    let u:=length y;let v:=length (vsub y (s,0))
    ∃ a b : ℝ,a∈Set.Icc (0:ℝ) (61/100) ∧ b∈Set.Icc (0:ℝ) Real.pi ∧ v∈Set.Icc (0:ℝ) 2 ∧
      u*Real.cos a-s=v*Real.cos b ∧ u*Real.sin a=v*Real.sin b ∧
      v^2=(u-s)^2+2*u*s*(1-Real.cos a) ∧
      ∀ slope apex : ℝ,|s*y.2/2-apex*az (vsub y (s,0))-slope*az y|=
        |s*u*Real.sin a/2-apex*b-slope*a| := by
  let v := length (vsub y (s,0))
  let A := az y
  let B := az (vsub y (s,0))
  have u0 : 0<length y := by linarith only [low]
  have same : Geometry.Basic.VectorAngle.angle y (s,0)=Geometry.Basic.VectorAngle.angle axis y := by
    unfold Geometry.Basic.VectorAngle.angle
    congr 1
    rw [horizontal s sp,show length axis=1 by norm_num [axis,length,sqNorm]]
    dsimp [dot,axis];field_simp;ring
  have range := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (r:=2) (w:=y) (x:=(s,0)) (by norm_num)
    (by linarith only [low]) (by rw [show sqDist (s,0) y=sqDist y (s,0) by dsimp [sqDist];ring];rw [show (2:ℝ)^2=4 by norm_num];exact rod)
  have ratio : 2/length y≤1600/2809 := (div_le_iff₀ u0).mpr (by linarith only [low])
  have asin : Real.arcsin (1600/2809:ℝ)≤61/100 := by
    have chk : (1600/2809:ℚ)<(Exact.Interval.RationalTrig.sinRadianBounds (61/100)).1 := by native_decide
    have lower : (1600/2809:ℝ)<((Exact.Interval.RationalTrig.sinRadianBounds (61/100)).1:ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using
        (Rat.cast_lt.mpr chk : ((1600/2809:ℚ):ℝ)<((Exact.Interval.RationalTrig.sinRadianBounds (61/100)).1:ℝ))
    apply le_of_lt
    apply (Real.arcsin_lt_iff_lt_sin (by norm_num : (1600/2809:ℝ)∈Set.Icc (-1) 1)
      (by constructor <;> linarith only [Real.pi_gt_three] : (61/100:ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2))).mpr
    exact lower.trans_le (by simpa using (Exact.Interval.RationalTrig.sinRadian_enclosed (61/100) (by norm_num)).1)
  rw [same,←Geometry.Basic.SignedAngle.abs_value] at range
  have amax : |A|≤61/100 := range.trans ((Real.arcsin_le_arcsin ratio).trans asin)
  have bmax : |B|≤Real.pi := by rw [show B=Geometry.Basic.SignedAngle.value axis (vsub y (s,0)) by rfl,Geometry.Basic.SignedAngle.abs_value];exact (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).2
  have dist : v^2=sqDist y (s,0) := length_sq _
  have vlow : 0≤v := length_nonneg _
  have vhi : v≤2 := (sq_le_sq₀ vlow (by norm_num)).mp (by rw [dist];rw [show (2:ℝ)^2=4 by norm_num];exact rod)
  obtain ⟨cx,sy⟩ := axial y
  obtain ⟨cx',sy'⟩ := axial (vsub y (s,0))
  change y.1-s=v*Real.cos B at cx'
  change y.2-0=v*Real.sin B at sy'
  change y.1=length y*Real.cos A at cx
  change y.2=length y*Real.sin A at sy
  have form : v^2=(length y-s)^2+2*length y*s*(1-Real.cos A) := by
    rw [dist]
    have len := length_sq y
    dsimp [sqDist,sqNorm] at len ⊢
    nlinarith only [len,congrArg (fun z : ℝ => s*z) cx]
  have hsign (z : Point) (h : 0≤z.2) : 0≤az z := by
    have cc : 0≤cross axis z := by simpa [cross,axis] using h
    simpa [az,Geometry.Basic.SignedAngle.value,cc] using (Geometry.Basic.VectorAngle.angle_mem_Icc axis z).1
  have nsign (z : Point) (h : z.2<0) : az z≤0 := by
    have cc : ¬0≤cross axis z := by simpa [cross,axis] using not_le.mpr h
    simp [az,Geometry.Basic.SignedAngle.value,cc,(Geometry.Basic.VectorAngle.angle_mem_Icc axis z).1]
  by_cases h : 0≤y.2
  · have posA := hsign y h
    have posB := hsign (vsub y (s,0)) (by simpa [vsub] using h)
    change 0≤A at posA;change 0≤B at posB
    rw [abs_of_nonneg posA] at amax;rw [abs_of_nonneg posB] at bmax
    refine ⟨A,B,⟨posA,amax⟩,⟨posB,bmax⟩,⟨vlow,vhi⟩,by linarith only [cx,cx'],by linarith only [sy,sy'],form,?_⟩
    intro slope apex
    change |s*y.2/2-apex*B-slope*A|=_
    rw [sy, ← mul_assoc]
  · have negA := nsign y (lt_of_not_ge h)
    have negB := nsign (vsub y (s,0)) (by simpa [vsub] using lt_of_not_ge h)
    change A≤0 at negA;change B≤0 at negB
    rw [abs_of_nonpos negA] at amax;rw [abs_of_nonpos negB] at bmax
    refine ⟨-A,-B,⟨neg_nonneg.mpr negA,amax⟩,⟨neg_nonneg.mpr negB,bmax⟩,⟨vlow,vhi⟩,?_,?_,?_,?_⟩
    · simp only [Real.cos_neg];linarith only [cx,cx']
    · simp only [Real.sin_neg,mul_neg];linarith only [sy,sy']
    · rwa [Real.cos_neg]
    · intro slope apex
      change |s*y.2/2-apex*B-slope*A|=_
      rw [Real.sin_neg,sy,←abs_neg (s*(length y*Real.sin A)/2-apex*B-slope*A)]
      congr 1;ring

theorem domain_for (e : ℝ) {s : ℝ} {y : Point} (sp : 0<s) (low : (3609/800-1:ℝ)≤length y)
    (rod : sqDist y (s,0)≤4) : DomainFor e s (length y) (potentialFor e s y) := by
  obtain ⟨a,b,ha,hb,hv,cx,sy,dist,pay⟩:=polar s y sp low rod
  exact ⟨a,b,length (vsub y (s,0)),ha,hb,hv,cx,sy,dist,pay ((price:ℝ)-(eta:ℝ)) e⟩

theorem endpoint_domain {s : ℝ} {y : Point} (sp : 0<s) (low : (3609/800-1:ℝ)≤length y)
    (rod : sqDist y (s,0)≤4) : EndpointDomain s (length y) (potential s y) := domain_for (eta:ℝ) sp low rod

theorem priced_domains_of_word (e : ℝ) {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (good : outerRows w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1)
    (s : Step) (mem : portTrace w s=true) : let p := scaled d label
    let σ := length (p (17+s.shell))
    σ∈Set.Icc (3609/800-3:ℝ) (441631/100000) ∧
      ∃ g h : ℝ, segmentFor e w p s=h-g ∧ DomainFor e σ (length (p s.first)) g ∧
        DomainFor e σ (length (p s.last)) h := by
  let p := scaled d label
  let S := p (17+s.shell)
  obtain ⟨rot,aligned,geom⟩ := endpoints_for_price e good L freq cap order H real s mem
  obtain ⟨valid,sh,endpt,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp mem).1).2
  have D := from_original w freq L.covering cap H (Bool.and_eq_true_iff.mp good).1 real
  have nine := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.shell_min D ⟨s.shell,valid⟩ (owner s.last) ⟨sh,endpt⟩
  have sp : 0<length S := by linarith only [nine]
  have sites : ∀ i∈[s.first,s.last],i<17 ∧ ∃ j : Fin 39,i∈fs w j.val ∧ 17+s.shell∈fs w j.val :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp mem).2
  have chart (i : Nat) (h : i∈[s.first,s.last]) : DomainFor e (length S) (length (p i))
      (frameFor e rot (length S) p i) := by
    obtain ⟨small,j,vertex,shell⟩ := sites i h
    obtain ⟨o,hit⟩ := D.common j
    have rod := same_ball (r:=1) (p:=p i) (q:=S) (o:=o) (by simpa using hit i vertex)
      (by simpa [S] using hit (17+s.shell) shell)
    have inv : length (rot.apply (p i))=length (p i) := by simp only [length,Geometry.Basic.Rotation.sqNorm_apply]
    have hi : sqDist (rot.apply (p i)) (length S,0)≤4 := by
      rw [←aligned,Geometry.Basic.Rotation.sqDist_apply]
      norm_num at rod
      exact rod
    have lo : (3609/800-1:ℝ)≤length (rot.apply (p i)) := by rw [inv];exact DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.owner_min D ⟨i,small⟩
    simpa only [inv,frameFor] using domain_for e sp lo hi
  exact ⟨⟨nine,DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.site_max (label:=label) L coarse _⟩,_,_,geom,chart _ (by simp),chart _ (by simp)⟩

theorem domains_of_word {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (good : outerRows w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1)
    (s : Step) (mem : portTrace w s=true) : let p := scaled d label
    let σ := length (p (17+s.shell))
    σ∈Set.Icc (3609/800-3:ℝ) (441631/100000) ∧
      ∃ g h : ℝ, charge w p s=h-g ∧ EndpointDomain σ (length (p s.first)) g ∧
        EndpointDomain σ (length (p s.last)) h :=
  priced_domains_of_word (eta:ℝ) good L freq coarse cap order H real s mem

theorem actual_endpoint_domains {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1)
    (s : Step) (mem : s∈steps) : let p := scaled d label
    let σ := length (p (17+s.shell))
    σ∈Set.Icc (3609/800-3:ℝ) (441631/100000) ∧
      ∃ g h : ℝ, charge word p s=h-g ∧ EndpointDomain σ (length (p s.first)) g ∧
        EndpointDomain σ (length (p s.last)) h :=
  domains_of_word outerRows_checked L freq coarse cap order H real s (ports_shapes s mem)

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter
