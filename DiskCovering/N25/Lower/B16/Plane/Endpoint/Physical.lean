module

public import DiskCovering.N25.Lower.B16.Plane.Endpoint.Catalog
public import DiskCovering.N25.Lower.B16.LensEnvelope.Catalog
public import DiskCovering.N25.Lower.B15.K9.Exterior.LensPrices.Catalog

@[expose] public section

/-! The same scalar endpoint validity proof applies to every one- and
two-coordinate ear envelope. The convex coefficient of the true root
chord preserves the association of the two endpoint halfsteps. -/

namespace DiskCovering.N25.Lower.B16.Plane.Endpoint

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity

inductive Selector where
  | original (k : Fin 7)
  | nine (k : Fin 9)
  | four (k : Fin 4)
  deriving DecidableEq, Repr

def profile : Selector → DiskCovering.N25.Lower.B16.LensEnvelope.Source
  | .original k => DiskCovering.N25.Lower.B16.LensEnvelope.entry k
  | .nine k => B15.K9.Exterior.LensPrices.NineExterior.entry k
  | .four k => entry k

theorem valid (s : Selector) : (profile s).check=true := by
  cases s with
  | original k => exact DiskCovering.N25.Lower.B16.LensEnvelope.checked k
  | nine k => exact B15.K9.Exterior.LensPrices.NineExterior.checked k
  | four k => exact checked k

theorem limit (s : Selector) {a g : ℝ} (phys : a∈physicalDomain Residual.Capacity.upper)
    (hg : g≤F Residual.Capacity.upper a/2) :
    ((profile s).arcPrice:ℝ)*a+((profile s).turnPrice:ℝ)*g≤((profile s).limit:ℝ) := by
  cases s with
  | original k => exact DiskCovering.N25.Lower.B16.LensEnvelope.projected_limit_of k phys hg
  | nine k => exact B15.K9.Exterior.LensPrices.NineExterior.limit_of k phys hg
  | four k => exact limit_of k phys hg

variable {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n}
    {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame)

noncomputable def projected (s : Selector) (i : Fin 8) (side : Bool) : ℝ :=
  ((profile s).arcPrice:ℝ)*P.arc (Classification.B16CandidateSource.CatalogPlacement.incident i side)+
  ((profile s).turnPrice:ℝ)*P.endpointHalf i side

theorem proj_actual (s : Selector) (i : Fin 8) (side : Bool) :
    Real.arcsin (1/P.endpointRadius i)/Real.pi+projected P s i side≤((profile s).upper:ℝ) := by
  obtain ⟨a,g,r,f,small⟩:=P.endpoint_facts i side
  have checked:=valid s
  have price:= (profile s).sound checked a (by norm_num [DiskCovering.N25.Lower.B16.LensEnvelope.B]; simpa only [abs_abs] using small) g r (abs_nonneg _)
    (limit s a.1 f)
  simp only [LensEnvelope.Source.check,Bool.and_eq_true] at checked
  have qpos : (0:ℝ)≤((profile s).turnPrice:ℝ) := by exact_mod_cast (of_decide_eq_true checked.1).2.1
  have h:=mul_le_mul_of_nonneg_left (le_abs_self (P.endpointHalf i side)) qpos
  dsimp only [projected]
  linarith only [h,price]

def CapOk (s : Selector) (j : Fin 40) (L : ℚ) : Prop :=
  (Classification.B16CandidateSource.CatalogPlacement.priceRow j).kind=.F ∧
  (profile s).turnPrice*(Classification.B16CandidateSource.CatalogPlacement.priceRow j).intercept/2+
  max 0 ((profile s).arcPrice-(profile s).turnPrice*(Classification.B16CandidateSource.CatalogPlacement.priceRow j).price/2)*DiskCovering.N25.Lower.B16.LensEnvelope.A≤L

instance (s : Selector) (j : Fin 40) (L : ℚ) : Decidable (CapOk s j L) := by
  dsimp only [CapOk]
  infer_instance

theorem proj_cap (s : Selector) (j : Fin 40) (L : ℚ) (cap : CapOk s j L) (i : Fin 8) (side : Bool) :
    projected P s i side≤(L:ℝ) := by
  let a:=P.arc (Classification.B16CandidateSource.CatalogPlacement.incident i side)
  let p:=((profile s).arcPrice:ℝ)
  let q:=((profile s).turnPrice:ℝ)
  let m:=((Classification.B16CandidateSource.CatalogPlacement.priceRow j).price:ℝ)
  let t:=((Classification.B16CandidateSource.CatalogPlacement.priceRow j).intercept:ℝ)
  have raw:=P.cap_price j (Classification.B16CandidateSource.CatalogPlacement.incident i side) .F cap.1
  change F Residual.Capacity.upper a≤t-m*a at raw
  obtain ⟨_,_,_,fc,_⟩:=P.endpoint_facts i side
  have turn : P.endpointHalf i side≤F Residual.Capacity.upper a/2 := (le_abs_self _).trans fc
  have checked:=valid s
  simp only [LensEnvelope.Source.check,Bool.and_eq_true] at checked
  have qpos : 0≤q := Rat.cast_nonneg.mpr (of_decide_eq_true checked.1).2.1
  have aq : a≤(DiskCovering.N25.Lower.B16.LensEnvelope.A:ℝ) := by
    have h := (P.arc_box (Classification.B16CandidateSource.CatalogPlacement.incident i side)).2
    norm_num [a, DiskCovering.N25.Lower.B16.LensEnvelope.A, Classification.AngularCaps.cap] at h ⊢
    exact h
  have tpay:=mul_le_mul_of_nonneg_left (turn.trans (div_le_div_of_nonneg_right raw (by norm_num))) qpos
  have v₁:=mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (p-q*m/2)) (P.arc_box (Classification.B16CandidateSource.CatalogPlacement.incident i side)).1
  have v₂:=mul_le_mul_of_nonneg_left aq (le_max_left (0:ℝ) (p-q*m/2))
  have lim : q*t/2+max 0 (p-q*m/2)*(DiskCovering.N25.Lower.B16.LensEnvelope.A:ℝ)≤(L:ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr cap.2
    push_cast at h
    exact h
  change p*a+q*P.endpointHalf i side≤_
  change (p-q*m/2)*a≤max 0 (p-q*m/2)*a at v₁
  nlinarith only [tpay,v₁,v₂,lim]

theorem joint (s : Selector) (i : Fin 8) (ear : P.Ear i) (l r : Bool) :
    P.earPath i+(projected P s i l+projected P s (nextShell (nextShell i)) r)/2≤((profile s).upper:ℝ) := by
  have ht:=(le_abs_self _).trans (P.ear_endpoint_turn i ear)
  linarith only [ht,proj_actual P s i l,proj_actual P s (nextShell (nextShell i)) r]

theorem coupled (s : Selector) (j : Fin 40) (L b : ℚ) (cap : CapOk s j L) (high : (profile s).upper≤b)
    (i : Fin 8) (ear : P.Ear i) (l r : Bool) :
    P.earPath i+(projected P s i l+projected P s (nextShell (nextShell i)) r)/2+
      ((L:ℝ)-(b:ℝ))*P.earHalf i≤(L:ℝ) := by
  obtain ⟨hx,ht⟩:=P.ear_half_actual i ear
  have hb : ((profile s).upper:ℝ)≤(b:ℝ) := by exact_mod_cast high
  have v₁:=proj_actual P s i l
  have v₂:=proj_actual P s (nextShell (nextShell i)) r
  have v₃:=proj_cap P s j L cap i l
  have v₄:=proj_cap P s j L cap (nextShell (nextShell i)) r
  let z:=(projected P s i l+projected P s (nextShell (nextShell i)) r)/2
  have rate : (Real.arcsin (1/P.endpointRadius i)/Real.pi+
      Real.arcsin (1/P.endpointRadius (nextShell (nextShell i)))/Real.pi)/2≤(b:ℝ)-z := by
    dsimp only [z]; linarith only [v₁,v₂,hb]
  have cost:=mul_le_mul_of_nonneg_left rate hx.1
  have tail:=mul_le_mul_of_nonneg_left (show z≤(L:ℝ) by dsimp only [z]; linarith only [v₃,v₄])
    (sub_nonneg.mpr hx.2)
  change P.earPath i+z+_≤_
  nlinarith only [(le_abs_self (P.earPath i)).trans ht,cost,tail]

end DiskCovering.N25.Lower.B16.Plane.Endpoint
