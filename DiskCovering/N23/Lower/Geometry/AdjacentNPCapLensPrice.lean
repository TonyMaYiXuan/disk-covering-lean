module

public import DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice
meta import DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice

@[expose] public section

/-! A cap at a true N-P spoke upgrades just that patch endpoint by the
same-shallow lens radius.  The normal face keeps its original capacity.
The original adjacent supporting plane retains the max defect instead of
discarding it; its existing seven rounding allowances are unchanged.
Only three rational conditions on the frozen certificate are rechecked. -/
namespace DiskCovering.N23.Lower.Geometry.AdjacentNPCapLensPrice
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry Exact.Interval DiskCovering.N23.Lower.Geometry.EarJointEnvelope
open scoped BigOperators

abbrev Certificate := DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.Certificate

def gain (d : Certificate) : ℚ :=
  d.theta*(DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeLeft d.common).lo

def budget (d : Certificate) : ℚ :=
  d.intercept-d.price*(1-5*gapCap)+2*d.normal.eta+
    gain d*(27/100-2*d.common.left.anchor)+(d.price-gain d)/6

def Facts (d : Certificate) : Prop :=
  d.theta≤1/2 ∧ gain d≤d.price ∧ budget d≤124/125

instance (d : Certificate) : Decidable (Facts d) := by unfold Facts; infer_instance

def check (d : Certificate) : Bool :=
  DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.check d && decide (Facts d)

theorem check_facts {d : Certificate} (h : check d=true) :
    DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.check d=true ∧ Facts d := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1,of_decide_eq_true h.2⟩

noncomputable section

/-- The actual P0,P1,N2,N3,N4 cycle uses c2,c3,c4,x0,x1,y0,y1.
The original price uses middle N, side N, side N, NP port, NP port,
PP port, PP port.  This is only a permutation of the seven real charges. -/
def oldOrder (a : Fin 7→ℝ) : Fin 7→ℝ := ![a 1,a 2,a 0,a 6,a 5,a 3,a 4]

def pricedCapacity (d : Certificate) (a : Fin 7→ℝ) : ℝ :=
  pricedEnvelope .E U d.normal.eta (a 0)+
  pricedEnvelope .E U d.normal.eta (a 1)+
  pricedEnvelope .E U d.normal.eta (a 2)+
  joint d.normal.eta (max (max (a 2) (a 5)) d.common.left.anchor) (max (a 3) (a 4))+
  joint d.normal.eta (max (a 0) (a 6)) (max (a 3) (a 4))

private theorem max_combo {θ x y : ℝ} (hθ0 : 0≤θ) (hθ1 : θ≤1) :
    θ*x+(1-θ)*y≤max x y := by
  have h0:=mul_le_mul_of_nonneg_left (le_max_left x y) hθ0
  have h1:=mul_le_mul_of_nonneg_left (le_max_right x y) (by linarith : 0≤1-θ)
  nlinarith only [h0,h1]

/-- Exact retained defect of the upgraded P endpoint.  Its two lower
supports are y and sigma, with weights 1-2 theta and 2 theta. -/
theorem raised_max_defect {θ x y σ : ℝ} (hθ0 : 0≤θ) (hθhalf : θ≤1/2) :
    θ*x+(1-θ)*y+θ*(2*σ-x-y)≤max (max x y) σ := by
  have hy : y≤max (max x y) σ:=(le_max_right x y).trans (le_max_left _ _)
  have hσ : σ≤max (max x y) σ:=le_max_right _ _
  have h0:=mul_le_mul_of_nonneg_left hy (by linarith : 0≤1-2*θ)
  have h1:=mul_le_mul_of_nonneg_left hσ (by positivity : 0≤2*θ)
  nlinarith only [h0,h1]

private theorem oldOrder_mem {a : Fin 7→ℝ} (ha : ∀i,a i∈physicalDomain U) :
    ∀i,oldOrder a i∈physicalDomain U := by
  intro i
  fin_cases i <;> exact ha _

theorem oldOrder_sum (a : Fin 7→ℝ) :
    (∑i : Fin 7,oldOrder a i)=∑i : Fin 7,a i := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change a 1+(a 2+(a 0+(a 6+(a 5+(a 3+(a 4+0)))))) =
    a 0+(a 1+(a 2+(a 3+(a 4+(a 5+(a 6+0))))))
  ring

theorem supporting_plane {d : Certificate} (h : check d=true)
    {a : Fin 7→ℝ} (ha : ∀i,a i∈physicalDomain U) :
    pricedCapacity d a≤(DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.constantTerm d : ℝ)-
      (∑i : Fin 7,(DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.coefficients d i : ℝ)*oldOrder a i)-
      (gain d : ℝ)*(2*(d.common.left.anchor : ℝ)-a 2-a 5) := by
  have hbase:=(check_facts h).1
  obtain ⟨hn,hc,hkn,hkx,hη,hθ0,hθ1,hq,hK,hL,_⟩:=
    DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.check_facts hbase
  have hx:=(DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.check_facts hc).1
  have hσ:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.anchor_mem hx
  have hσD : (d.common.left.anchor : ℝ)∈physicalDomain U:=⟨hσ.1,hσ.2.le⟩
  have hn0:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope hn (ha 1)
  have hn1:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope hx (ha 2)
  have hn2:=DiskCovering.N23.Lower.Geometry.EarPriceCertificate.linear_envelope hx (ha 0)
  have hp0:=DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.linear_joint hc
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical
      (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical (ha 2) (ha 5)) hσD)
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical (ha 3) (ha 4))
  have hp1:=DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.linear_joint hc
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical (ha 0) (ha 6))
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical (ha 3) (ha 4))
  have hθ0R : (0 : ℝ)≤d.theta:=by exact_mod_cast hθ0
  have hθ1R : (d.theta : ℝ)≤1:=by exact_mod_cast hθ1
  have hθhalfR : (d.theta : ℝ)≤1/2:=by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr (check_facts h).2.1
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  have hKR : (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeLeft d.common).lo:=by exact_mod_cast hK
  have hLR : (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeRight d.common).lo:=by exact_mod_cast hL
  have hm0:=mul_le_mul_of_nonneg_left
    (raised_max_defect (x:=a 2) (y:=a 5) (σ:=d.common.left.anchor) hθ0R hθhalfR) hKR
  have hm1:=mul_le_mul_of_nonneg_left
    (max_combo (x:=a 0) (y:=a 6) hθ0R hθ1R) hKR
  have hm2:=mul_le_mul_of_nonneg_left (le_max_left (a 3) (a 4)) hLR
  have hm3:=mul_le_mul_of_nonneg_left (le_max_right (a 3) (a 4)) hLR
  rw [hkn] at hn0
  rw [hkx,←hη] at hn1 hn2
  rw [←hη] at hp0 hp1
  simp only [pricedCapacity,DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.constantTerm,
    DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.valueE,DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.coefficients,
    oldOrder,gain,Fin.sum_univ_succ,Fin.sum_univ_zero] at *
  dsimp only [Matrix.cons_val] at *
  push_cast at *
  rw [←hη]
  nlinarith only [hn0,hn1,hn2,hp0,hp1,hm0,hm1,hm2,hm3]

theorem sound {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ)) {a : Fin 7→ℝ}
    (ha : ∀i,a i∈physicalDomain U) :
    pricedCapacity d a≤(d.intercept : ℝ)-(d.price : ℝ)*(∑i : Fin 7,a i)-
      (gain d : ℝ)*(2*(d.common.left.anchor : ℝ)-a 2-a 5) := by
  have hp:=supporting_plane h ha
  have hv:=oldOrder_mem ha
  have hround (i : Fin 7) :
      ((d.price : ℝ)-(DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.coefficients d i : ℝ))*oldOrder a i≤
      ((max 0 (d.price-DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.coefficients d i) : ℚ) : ℝ)*(gapCap : ℝ) := by
    have hm : (d.price : ℝ)-(DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.coefficients d i : ℝ)≤
        ((max 0 (d.price-DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.coefficients d i) : ℚ) : ℝ) := by
      exact_mod_cast le_max_right (0 : ℚ) (d.price-DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.coefficients d i)
    have hpos : (0 : ℝ)≤((max 0 (d.price-DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.coefficients d i) : ℚ) : ℝ) := by
      exact_mod_cast le_max_left (0 : ℚ) (d.price-DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.coefficients d i)
    exact (mul_le_mul_of_nonneg_right hm (hv i).1).trans
      (mul_le_mul_of_nonneg_left ((hv i).2.trans hA) hpos)
  have hs:=Finset.sum_le_sum (fun (i : Fin 7) (_ : i∈Finset.univ)=>hround i)
  have hfinal : (DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.constantTerm d : ℝ)+
      (DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.roundingLoss d : ℝ)≤(d.intercept : ℝ) := by
    exact_mod_cast (DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.check_facts (check_facts h).1).2.2.2.2.2.2.2.2.2.2.1
  have he : (∑i : Fin 7,((d.price : ℝ)-
      (DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.coefficients d i : ℝ))*oldOrder a i)=
      (d.price : ℝ)*(∑i : Fin 7,oldOrder a i)-
        ∑i : Fin 7,(DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.coefficients d i : ℝ)*oldOrder a i := by
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  have hr : (∑i : Fin 7,((max 0 (d.price-DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.coefficients d i) : ℚ) : ℝ)*
      (gapCap : ℝ))=(DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.roundingLoss d : ℝ) := by
    simp only [DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.roundingLoss,Rat.cast_sum,Rat.cast_mul]
  rw [he,hr,oldOrder_sum] at hs
  linarith only [hp,hs,hfinal]

theorem budget_bound {d : Certificate} (h : check d=true)
    (hA : maxArc U≤(gapCap : ℝ)) {a : Fin 7→ℝ} {γ phaseTotal : ℝ}
    (ha : ∀i,a i∈physicalDomain U)
    (hresource : 1-5*(gapCap : ℝ)≤(∑i : Fin 7,a i)+γ)
    (hcap : a 2+a 5+γ≤27/100) (hγ : γ≤1/6) (hphase : phaseTotal≤2) :
    pricedCapacity d a+(d.normal.eta : ℝ)*phaseTotal≤124/125 := by
  obtain ⟨hn,hc,hkn,hkx,hη,hθ0,hθ1,hq,hK,hL,_⟩:=
    DiskCovering.N23.Lower.Geometry.EarAdjacentPriceCertificate.check_facts (check_facts h).1
  have hp:=sound h hA ha
  have hqR : (0 : ℝ)≤d.price:=by exact_mod_cast hq
  have hθR : (0 : ℝ)≤d.theta:=by exact_mod_cast hθ0
  have hKR : (0 : ℝ)≤(DiskCovering.N23.Lower.Geometry.EarJointPriceCertificate.negativeLeft d.common).lo:=by exact_mod_cast hK
  have hkR : (0 : ℝ)≤(gain d : ℝ):=by
    simpa only [gain,Rat.cast_mul] using mul_nonneg hθR hKR
  have hkq : (gain d : ℝ)≤(d.price : ℝ):=by exact_mod_cast (check_facts h).2.2.1
  have heta:=(DiskCovering.N23.Lower.Geometry.EarPriceCertificate.eta_mem hn).1
  have hres:=mul_le_mul_of_nonneg_left hresource hqR
  have hcap':=mul_le_mul_of_nonneg_left hcap hkR
  have hgamma:=mul_le_mul_of_nonneg_left hγ (sub_nonneg.mpr hkq)
  have hph:=mul_le_mul_of_nonneg_left hphase heta
  have hbudget : (budget d : ℝ)≤124/125:=by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr (check_facts h).2.2.2
    norm_num only [budget, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  simp only [budget,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_ofNat,Rat.cast_one] at hbudget
  nlinarith only [hp,hres,hcap',hgamma,hph,hbudget]

/-- The accepted datum is exactly the previously frozen adjacent price. -/
theorem certificate_checked : check DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.certificate=true := by
  native_decide

def capacity (a : Fin 7→ℝ) : ℝ:=pricedCapacity DiskCovering.N23.Lower.Geometry.EarAdjacentPriceInput.certificate a

/-- The actual consumer can unfold this small head equality without
expanding any of the original certificate's interval payloads. -/
theorem capacity_eq (a : Fin 7→ℝ) :
    capacity a=
      pricedEnvelope .E U DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.eta (a 0)+
      pricedEnvelope .E U DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.eta (a 1)+
      pricedEnvelope .E U DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.eta (a 2)+
      joint DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.eta
        (max (max (a 2) (a 5)) DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.anchor) (max (a 3) (a 4))+
      joint DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.eta (max (a 0) (a 6)) (max (a 3) (a 4)) := rfl

theorem envelope_bound (hA : maxArc U≤(gapCap : ℝ)) {a : Fin 7→ℝ} {γ phaseTotal : ℝ}
    (ha : ∀i,a i∈physicalDomain U)
    (hresource : 1-5*(gapCap : ℝ)≤(∑i : Fin 7,a i)+γ)
    (hcap : a 2+a 5+γ≤27/100) (hγ : γ≤1/6) (hphase : phaseTotal≤2) :
    capacity a+DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.eta*phaseTotal≤124/125 :=
  budget_bound certificate_checked hA ha hresource hcap hγ hphase

theorem viewShare_le_raisedChord {p q : Point} {a b u : ℝ}
    (ha : a∈physicalDomain U) (hb : b∈physicalDomain U)
    (hp : U*X a≤length p) (hlens : (1/3 : ℝ)<length p)
    (hq : U*X b≤length q)
    (hsin : Real.sin (Real.pi*u)=edgeLength p q/(2*U)) :
    viewShare p q≤commonChord (max a DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.anchor) b u := by
  have hmax : U*X (max a DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.anchor)≤length p := by
    by_cases h : a≤DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.anchor
    · rw [max_eq_right h]
      exact (DiskCovering.N23.Lower.Geometry.CapShallowRadiusInput.old_side_radius_lt_third.trans hlens).le
    · rw [max_eq_left (le_of_not_ge h)]
      exact hp
  exact DiskCovering.N23.Lower.Geometry.EarJointGeometry.viewShare_le_commonChord
    (DiskCovering.N23.Lower.Geometry.EarMixedPriceCertificate.max_physical ha DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.anchor_mem) hb hmax hq hsin

end
end DiskCovering.N23.Lower.Geometry.AdjacentNPCapLensPrice
