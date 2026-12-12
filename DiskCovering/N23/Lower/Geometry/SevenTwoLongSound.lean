module

public import DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate
public import DiskCovering.N23.Lower.Geometry.PortSecantSound
public import DiskCovering.N23.Lower.Geometry.FanBandSound
public import DiskCovering.N23.Lower.Geometry.NormalFanPhase
public import DiskCovering.N23.Lower.Geometry.SharedEarPort

@[expose] public section

/-! Soundness of the twelve fixed seven-root fan prices. The original
two endpoint arcs, one fan span, one internal arc sum and original root
phases are retained in the common local resource identity. -/
namespace DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate
open Root (U)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.SharedEarShadow
open scoped BigOperators
noncomputable section

theorem angle_bound {d : Certificate} (h : check d = true) {s : ℝ}
    (hs : 1 ≤ s) (hl : (d.radius.lower : ℝ) ≤ s) :
    Real.arcsin (1/s)/Real.pi ≤ (d.angle : ℝ) := by
  rcases components h with ⟨hr,hn,hp,ha,hf⟩
  rcases hf with ⟨hk,hkI,hθ,hθ₁,ha₀,ha₁,hgate,hN,hP,hcost⟩
  have hs0 : 0 < s := by linarith only [hs]
  rcases hgate with he | hg
  · have he' : (d.angle : ℝ) = 1/2 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using congrArg (fun x : ℚ => (x : ℝ)) he
    rw [he']
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith only [Real.arcsin_le_pi_div_two (1/s)])
  · have hlo : (1 : ℝ) ≤ d.radius.lower := by exact_mod_cast (DiskCovering.N23.Lower.Geometry.FanBandCertificate.facts hr).1
    have hlt : 1/((d.radius.lower : ℚ) : ℝ) < (d.angleSine.lo : ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_one] using (Rat.cast_lt (K:=ℝ)).mpr hg
    have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (show (0 : ℝ) < d.radius.lower by linarith only [hlo]) hl
    have hsin := Energy.SupportCapacity.TangentCertificate.checkSinPi_sound ha
    have hh := Real.arcsin_le_arcsin ((hinv.trans hlt.le).trans hsin.1)
    have ha0 : (0 : ℝ) ≤ d.angle := by exact_mod_cast ha₀
    have ha1 : (d.angle : ℝ) ≤ 1/2 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr ha₁
    rw [Real.arcsin_sin (by nlinarith only [ha0,Real.pi_pos])
      (by nlinarith only [ha1,Real.pi_pos])] at hh
    exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith only [hh])

theorem normal_bound {d : Certificate} (h : check d = true) (hk : d.kind ≠ .T)
    {a p v : ℝ} (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hview : v ≤ E U a p) (hratio : (d.radius.ratio : ℝ)*v ≤ p) :
    v-(eta : ℝ)*p+((arcPrice : ℝ)+(d.localPrice : ℝ))*a ≤
      (d.theta : ℝ)*(d.normal.intercept : ℝ) := by
  rcases components h with ⟨hr,hn,hP,hA,hf⟩
  rcases hf with ⟨hk₀,hkI,hθ₀,hθ₁,ha₀,ha₁,hangle,hN,hport,hbudget⟩
  rw [ite_eq_right hk] at hN
  have hθ : (d.theta : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hθ₀.le,by exact_mod_cast hθ₁⟩
  have hbalance : (d.theta : ℝ)*(d.normal.eta : ℝ)*(d.radius.ratio : ℝ)+1-d.theta =
      (eta : ℝ)*(d.radius.ratio : ℝ) := by exact_mod_cast hN.2.1
  have hnet := DiskCovering.N23.Lower.Geometry.NormalFanPhase.interpolated_net ha hp (DiskCovering.N23.Lower.Geometry.EarPriceCertificate.eta_mem hn)
    hθ (DiskCovering.N23.Lower.Geometry.FanBandCertificate.ratio_gate hr).1 hbalance hview hratio
  have he := DiskCovering.N23.Lower.Geometry.EarPriceCertificate.envelope_sound hn DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  rw [hN.1] at he
  have hw := mul_le_mul_of_nonneg_left he hθ.1
  have hprice : (d.theta : ℝ)*(d.normal.price : ℝ) =
      (arcPrice : ℝ)+(d.localPrice : ℝ) := by exact_mod_cast hN.2.2
  have hpa := congrArg (fun x : ℝ => x*a) hprice
  nlinarith only [hnet,hw,hpa]

theorem port_bound {d : Certificate} (h : check d = true) (hk : d.kind ≠ .N)
    {a p v : ℝ} (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hview : v ≤ DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort a p)
    (hendpoint : d.kind = .M → v ≤ normal a/2+Real.sin (Real.pi*p)*(d.angle : ℝ)/4)
    (htip : d.kind = .T → v ≤ DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort a p+((d.angle : ℝ)-normal a)/4) :
    v-(eta : ℝ)*p/2+((arcPrice : ℝ)+(d.localPrice : ℝ))*a ≤ (d.port.bound : ℝ) := by
  rcases components h with ⟨hr,hn,hP,hA,hf⟩
  rcases hf with ⟨hk₀,hkI,hθ₀,hθ₁,ha₀,ha₁,hangle,hN,hport,hbudget⟩
  unfold PortShape at hport
  rw [ite_eq_right hk] at hport
  rcases hport with ⟨hη,hprice,hshape⟩
  have hb := DiskCovering.N23.Lower.Geometry.PortSecantCertificate.bound hP ha hp
  rw [hη,hprice] at hb
  have hv : v ≤ DiskCovering.N23.Lower.Geometry.PortSecantCertificate.shadow d.port a (Real.sin (Real.pi*p)) := by
    cases hrad : d.radialPort
    · simp only [hrad,Bool.false_eq_true,ite_false] at hshape
      rcases hshape with ⟨hc,hn,hconst,hs⟩
      norm_num only [DiskCovering.N23.Lower.Geometry.PortSecantCertificate.shadow,hc,hn,hconst,hs,
        Rat.cast_one,Rat.cast_zero,one_mul,zero_mul,add_zero,
        DiskCovering.N23.Lower.Geometry.VariableShadow.value,DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort,normal,profile,basicCapacity,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span] at hview ⊢
      exact hview
    · simp only [hrad] at hshape
      by_cases hM : d.kind = .M
      · rw [ite_eq_left hM] at hshape
        rcases hshape with ⟨hc,hn,hconst,hs⟩
        have hh := hendpoint hM
        unfold DiskCovering.N23.Lower.Geometry.PortSecantCertificate.shadow
        rw [hc,hn,hconst,hs]
        push_cast
        change v ≤ (0*DiskCovering.N23.Lower.Geometry.VariableShadow.value (1+Real.sin (Real.pi*p)) a+
          2*DiskCovering.N23.Lower.Geometry.VariableShadow.value 1 a)/4+0+((d.angle : ℝ)/4)*Real.sin (Real.pi*p)
        change v ≤ normal a/2+Real.sin (Real.pi*p)*(d.angle : ℝ)/4 at hh
        norm_num only [normal,DiskCovering.N23.Lower.Geometry.VariableShadow.value,profile,basicCapacity,Energy.SupportCapacity.BasicKind.shift,
          Energy.SupportCapacity.BasicKind.span,Rat.cast_one] at hh ⊢
        nlinarith only [hh]
      · rw [ite_eq_right hM] at hshape
        have hT : d.kind = .T := by
          cases hkind : d.kind
          · exact (hk hkind).elim
          · exact (hM hkind).elim
          · rfl
        rcases hshape with ⟨hc,hn,hconst,hs⟩
        have hh := htip hT
        unfold DiskCovering.N23.Lower.Geometry.PortSecantCertificate.shadow
        rw [hc,hn,hconst,hs]
        push_cast
        simp only [one_mul,zero_mul,add_zero]
        unfold DiskCovering.N23.Lower.Geometry.SharedEarPhase.phasePort at hh
        change v ≤ (DiskCovering.N23.Lower.Geometry.VariableShadow.value (1+Real.sin (Real.pi*p)) a+normal a)/4+
          ((d.angle : ℝ)-normal a)/4 at hh
        nlinarith only [hh]
  push_cast at hb
  linarith only [hv,hb]

def endpointCost (d : Certificate) (isNormal : Bool) : ℝ :=
  if isNormal then (d.theta : ℝ)*(d.normal.intercept : ℝ) else (d.port.bound : ℝ)

theorem cluster_bound {ι : Type*} [DecidableEq ι] {d : Certificate}
    (h : check d = true) (s : Finset ι) (normal : ι → Bool)
    (hcard : s.card = 2) (hnormal : (s.filter (fun c => normal c = true)).card = d.kind.normalCount)
    (a v : ι → ℝ) {δ σ : ℝ}
    (hδ : δ ≤ (d.radius.span : ℝ)) (hσ : σ ≤ (d.radius.inside : ℝ))
    (hresource : (∑ c ∈ s,a c)+σ = δ)
    (hendpoint : ∀ c ∈ s,v c+((arcPrice : ℝ)+(d.localPrice : ℝ))*a c ≤ endpointCost d (normal c)) :
    (∑ c ∈ s,v c)+(outerPrice : ℝ)*δ+(arcPrice : ℝ)*(∑ c ∈ s,a c) ≤ (d.bound : ℝ) := by
  rcases components h with ⟨hr,hn,hP,hA,hf⟩
  rcases hf with ⟨hk₀,hkI,hθ₀,hθ₁,ha₀,ha₁,hangle,hN,hport,hbudget⟩
  have hnot : (s.filter (fun c => normal c ≠ true)).card = 2-d.kind.normalCount := by
    have hd : Disjoint (s.filter (fun c => normal c=true)) (s.filter (fun c => normal c≠true)) := by
      apply Finset.disjoint_left.mpr
      intro c hc hn
      exact (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hc).2
    have hu : s.filter (fun c => normal c=true)∪s.filter (fun c => normal c≠true)=s := by
      ext c
      simp only [Finset.mem_union,Finset.mem_filter]
      tauto
    have hc := Finset.card_union_of_disjoint hd
    rw [hu] at hc
    omega
  have hsum := Finset.sum_le_sum hendpoint
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,endpointCost,Finset.sum_ite,
    Finset.sum_const,nsmul_eq_mul,hnormal,hnot] at hsum
  have hk0 : (0 : ℝ) ≤ d.localPrice := by exact_mod_cast hk₀
  have hkI' : (d.localPrice : ℝ) ≤ (outerPrice : ℝ) := by exact_mod_cast hkI
  have hδ' := mul_le_mul_of_nonneg_left hδ (sub_nonneg.mpr hkI')
  have hσ' := mul_le_mul_of_nonneg_left hσ hk0
  have hres := congrArg (fun x : ℝ => (d.localPrice : ℝ)*x) hresource
  have hcost : ((outerPrice : ℝ)-(d.localPrice : ℝ))*(d.radius.span : ℝ)+
      (d.localPrice : ℝ)*(d.radius.inside : ℝ)+
        (d.kind.normalCount : ℝ)*(d.theta : ℝ)*(d.normal.intercept : ℝ)+
          ((2-d.kind.normalCount : ℕ) : ℝ)*(d.port.bound : ℝ) ≤ (d.bound : ℝ) := by
    exact_mod_cast hbudget
  nlinarith only [hsum,hδ',hσ',hres,hcost]

end
end DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate
