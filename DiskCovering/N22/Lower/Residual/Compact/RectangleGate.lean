module

public import DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives
public import DiskCovering.Geometry.CentralPatch.MarkedLensTransport

@[expose] public section

/-!
Complete rectangular certificates for the remaining radial capacities.

The variables are actual Euclidean endpoints.  Each closed rectangle binds
the same responsibility arc, the same radial endpoint and its actual circular
footprint.  The unbounded radial tail is checked separately.  No concavity,
sample interpolation or externally supplied numerical conclusion is used.
-/

namespace DiskCovering.N22.Lower.Residual.Compact.RectangleGate
open DiskCovering.Geometry.Basic (length sqNorm)

open Exact.Interval DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives DiskCovering.N22.Lower.Residual.RadialCalculus DiskCovering.N22.Lower.Residual.MarkedCalculus
open DiskCovering.N22.Lower.Residual.BallEndpoint DiskCovering.N22.Lower.Residual.RadialFootprint

inductive Kind where
  | ordinary | lens | markedSingle | markedMixed
  deriving DecidableEq, Repr

def offset : Kind → ℚ | .lens => 0 | _ => 1
def ballRadius : Kind → ℚ | .lens => 2 | _ => 1
def factor : Kind → ℚ | .markedSingle => 1/2 | .markedMixed => 3/2 | _ => 1
def eCoeff (k : Kind) (τ : ℚ) : ℚ :=
  match k with
  | .markedSingle => 1/2
  | .markedMixed => 3/2*(1-τ)
  | _ => 1
def hCoeff (k : Kind) (τ : ℚ) : ℚ :=
  match k with
  | .markedSingle => 1/2
  | .markedMixed => (1-τ)/2
  | _ => 0
def gCoeff (k : Kind) (τ : ℚ) : ℚ := if k = .markedMixed then τ else 0

noncomputable def H (a : ℝ) : ℝ := Real.arccos ((radial U a-1)/2)/Real.pi
noncomputable def G (a : ℝ) : ℝ := Real.arcsin (2/radial U a)/Real.pi
noncomputable def resource (paired : Bool) (d : ℝ) : ℝ :=
  if paired then DiskCovering.N22.Lower.Residual.RadialFootprint.paired d else DiskCovering.N22.Lower.Residual.RadialFootprint.small d
def tailCut (paired : Bool) : ℚ := if paired then 21/10 else 6/5

/-- The geometric inputs are actual points, with the common lens witness
retained for N.  `second_radius` is the identity used by the resource term. -/
structure Geometry (k : Kind) (a d : ℝ) where
  first : Point
  second : Point
  second_pos : 0 < length second
  second_radius : length second = d
  first_lower : radial U a - (offset k : ℝ) ≤ length first
  contact : sqDist first second ≤ (ballRadius k : ℝ)^2
  marked : k ≠ .ordinary → radial U a ≤ 3
  common_lens : k = .lens → length first ≤ 3 ∧ ∃ w : Point,
    sqNorm w ≤ 4 ∧ sqDist w first ≤ 1 ∧ sqDist second w ≤ 1

noncomputable def Geometry.angle {k a d} (g : Geometry k a d) : ℝ :=
  DiskCovering.Geometry.Basic.VectorAngle.angle g.first g.second/Real.pi
noncomputable def Geometry.value {k a d} (g : Geometry k a d) (τ : ℚ) : ℝ :=
  (eCoeff k τ : ℝ)*g.angle + (hCoeff k τ : ℝ)*H a + (gCoeff k τ : ℝ)*G a

theorem sqDist_two_step (p q r : Point) :
    sqDist p r ≤ 2*sqDist p q+2*sqDist q r := by
  dsimp [sqDist]
  nlinarith [sq_nonneg (p.1+r.1-2*q.1), sq_nonneg (p.2+r.2-2*q.2)]

def Geometry.ofOrdinary {a d : ℝ} (w y : Point)
    (hy : 0 < length y) (hd : length y=d)
    (hw : radial U a-1 ≤ length w) (hc : sqDist w y ≤ 1) :
    Geometry .ordinary a d where
  first := w
  second := y
  second_pos := hy
  second_radius := hd
  first_lower := by simpa [offset] using hw
  contact := by simpa [ballRadius] using hc
  marked := by simp
  common_lens := by simp

def Geometry.ofMarked {k : Kind} (hk : k = .markedSingle ∨ k = .markedMixed)
    {a d : ℝ} (w y : Point) (hy : 0 < length y) (hd : length y=d)
    (hw : radial U a-1 ≤ length w) (hc : sqDist w y ≤ 1)
    (hm : radial U a ≤ 3) : Geometry k a d where
  first := w
  second := y
  second_pos := hy
  second_radius := hd
  first_lower := by rcases hk with rfl | rfl <;> simpa [offset] using hw
  contact := by rcases hk with rfl | rfl <;> simpa [ballRadius] using hc
  marked := fun _ => hm
  common_lens := by rcases hk with rfl | rfl <;> simp

def Geometry.ofLens {a d : ℝ} (O w y : Point)
    (hy : 0 < length y) (hd : length y=d)
    (hO : radial U a ≤ length O) (hO3 : length O ≤ 3)
    (hw : sqNorm w ≤ 4) (hwO : sqDist w O ≤ 1)
    (hyw : sqDist y w ≤ 1) : Geometry .lens a d where
  first := O
  second := y
  second_pos := hy
  second_radius := hd
  first_lower := by simpa [offset] using hO
  contact := by
    have h := sqDist_two_step O w y
    have hswap (p q : Point) : sqDist p q=sqDist q p := by dsimp [sqDist]; ring
    have hOw : sqDist O w ≤ 1 := by rw [hswap O w]; exact hwO
    have hwy : sqDist w y ≤ 1 := by rw [hswap w y]; exact hyw
    norm_num [ballRadius]
    linarith
  marked := fun _ => hO.trans hO3
  common_lens := fun _ => ⟨hO3,w,hw,hwO,hyw⟩

structure AuxCaps where
  h : ℚ
  m : ℚ
  g : ℚ

def auxCheck (T : ℚ) (c : AuxCaps) : Bool := decide
  (0 ≤ c.h ∧ c.h ≤ 1 ∧ (cosine c.h).hi ≤ (T-1)/2 ∧
   0 ≤ c.m ∧ c.m ≤ 1 ∧ (cosine c.m).hi ≤ (T^2+3)/(4*T) ∧
   0 ≤ c.g ∧ c.g ≤ 1/2 ∧ 2/T ≤ (sine c.g).lo)

theorem auxCheck_sound (T : ℚ) (c : AuxCaps) (hT : 11/4 ≤ T)
    (hc : auxCheck T c = true) {a : ℝ} (ha : (T : ℝ) ≤ radial U a) :
    H a ≤ (c.h : ℝ) ∧ G a ≤ (c.g : ℝ) := by
  unfold auxCheck at hc
  have hh := of_decide_eq_true hc
  rcases hh with ⟨hh0,hh1,hhc,_,_,_,hg0,hg1,hgs⟩
  have hTR : (11/4 : ℝ) ≤ T := by
    have hh := Rat.cast_le (K := ℝ).mpr (hT)
    norm_num at hh ⊢
    exact hh
  have hT0 : (0 : ℝ) < T := by linarith
  have hr0 : 0 < radial U a := by linarith
  have hharg : ((cosine c.h).hi : ℝ) ≤ (radial U a-1)/2 := by
    have h : ((cosine c.h).hi : ℝ) ≤ ((T : ℝ)-1)/2 := by exact_mod_cast hhc
    linarith
  refine ⟨acos_upper ⟨hh0,hh1⟩ hharg, ?_⟩
  have hdiv : 2/radial U a ≤ (2 : ℝ)/T :=
    div_le_div_of_nonneg_left (by norm_num) hT0 ha
  have hs : (2 : ℝ)/T ≤ ((sine c.g).lo : ℝ) := by exact_mod_cast hgs
  apply asin_upper ⟨hg0,hg1⟩ ?_ (hdiv.trans hs)
  constructor
  · have hz : 0≤2/radial U a := by positivity
    linarith
  · apply (div_le_iff₀ hr0).2
    linarith

theorem auxCheck_lens (T : ℚ) (c : AuxCaps) (hT : 11/4 ≤ T)
    (hc : auxCheck T c = true) {a d : ℝ} (g : Geometry .lens a d)
    (ha : (T : ℝ) ≤ radial U a) : g.angle ≤ (c.m : ℝ)+1/6 := by
  unfold auxCheck at hc
  have hh := of_decide_eq_true hc
  rcases hh with ⟨_,_,_,hm0,hm1,hmc,_,_,_⟩
  obtain ⟨hO3,w,hw,hwO,hyw⟩ := g.common_lens rfl
  have hlower : (T : ℝ) ≤ length g.first := by
    have hl := g.first_lower
    simp only [offset, Rat.cast_zero, sub_zero] at hl
    exact ha.trans hl
  have hm := DiskCovering.Geometry.CentralPatch.MarkedLensCone.physical_lens_angle (R := 1) (T := (T : ℝ))
    (by norm_num) (by
      have hh := Rat.cast_le (K := ℝ).mpr (hT)
      norm_num at hh ⊢
      exact hh) (by simpa using hlower)
    (by simpa using hO3) (by simpa using hw) (by simpa using hwO)
    (by simpa using hyw) g.second_pos
  have harg : ((cosine c.m).hi : ℝ) ≤ ((T : ℝ)^2+3)/(4*T) := by exact_mod_cast hmc
  have hcap := acos_upper ⟨hm0,hm1⟩ harg
  have heq : DiskCovering.Geometry.CentralPatch.MarkedLensCone.aperture (T : ℝ) =
      Real.arccos (((T : ℝ)^2+3)/(4*T))/Real.pi+1/6 := by
    unfold DiskCovering.Geometry.CentralPatch.MarkedLensCone.aperture DiskCovering.Geometry.CentralPatch.MarkedLensCone.halfAngle
    field_simp [Real.pi_ne_zero]
  rw [heq] at hm
  exact hm.trans (by linarith)

structure ResourceCap where
  first : ℚ
  second : ℚ

def footprintCertificate (q lo upper : ℚ) : DiskCovering.N22.Lower.Residual.RadialFootprint.Certificate :=
  ⟨q,lo,upper,cosine upper⟩
def resourceUpper (paired : Bool) (r : ResourceCap) : ℚ :=
  if paired then r.first+11/10*r.second else r.first
def resourceCheck (paired : Bool) (lo : ℚ) (r : ResourceCap) : Bool :=
  if paired then
    DiskCovering.N22.Lower.Residual.RadialFootprint.check (footprintCertificate (9/10) lo r.first) &&
    DiskCovering.N22.Lower.Residual.RadialFootprint.check (footprintCertificate (11/10) lo r.second)
  else DiskCovering.N22.Lower.Residual.RadialFootprint.check (footprintCertificate (1/5) lo r.first)

theorem resourceCheck_sound (paired : Bool) (lo : ℚ) (r : ResourceCap)
    (hc : resourceCheck paired lo r = true) {d : ℝ} (hd : (lo : ℝ) ≤ d) :
    resource paired d ≤ (resourceUpper paired r : ℝ) := by
  cases paired
  · have h := DiskCovering.N22.Lower.Residual.RadialFootprint.check_sound _ hc d hd
    simpa [resource,DiskCovering.N22.Lower.Residual.RadialFootprint.small,resourceUpper,footprintCertificate] using h
  · have hh := Bool.and_eq_true_iff.mp hc
    have h1 := DiskCovering.N22.Lower.Residual.RadialFootprint.check_sound _ hh.1 d hd
    have h2 := DiskCovering.N22.Lower.Residual.RadialFootprint.check_sound _ hh.2 d hd
    simp only [footprintCertificate] at h1 h2
    dsimp [resource, DiskCovering.N22.Lower.Residual.RadialFootprint.paired, resourceUpper]
    push_cast
    linarith

theorem resource_tail (paired : Bool) {d : ℝ} (hd : (tailCut paired : ℝ) ≤ d) :
    resource paired d = 0 := by
  cases paired
  · have h := footprint_zero (q := (1/5 : ℝ)) (d := d) (by norm_num)
      (by norm_num [tailCut] at hd ⊢; exact hd)
    simpa [resource,DiskCovering.N22.Lower.Residual.RadialFootprint.small] using h
  · have h1 := footprint_zero (q := (9/10 : ℝ)) (d := d) (by norm_num)
      (by norm_num [tailCut] at hd ⊢; linarith)
    have h2 := footprint_zero (q := (11/10 : ℝ)) (d := d) (by norm_num)
      (by norm_num [tailCut] at hd ⊢; exact hd)
    simp [resource,DiskCovering.N22.Lower.Residual.RadialFootprint.paired,h1,h2]

structure AngleCap where
  useLens : Bool
  ball : BallCap

def angleUpper (aux : AuxCaps) (c : AngleCap) : ℚ :=
  if c.useLens then aux.m+1/6 else c.ball.upper
def angleCheck (k : Kind) (T D : ℚ) (c : AngleCap) : Bool :=
  if c.useLens then decide (k = .lens)
  else ballCheck (T-offset k) (ballRadius k) D c.ball

theorem angleCheck_sound {k : Kind} (T D : ℚ) (aux : AuxCaps) (c : AngleCap)
    (hT : 11/4 ≤ T) (haux : auxCheck T aux = true)
    (hc : angleCheck k T D c = true) {a d : ℝ} (g : Geometry k a d)
    (ha : (T : ℝ) ≤ radial U a)
    (hD : c.useLens = false → c.ball.useSine = false → d ≤ (D : ℝ)) :
    g.angle ≤ (angleUpper aux c : ℝ) := by
  cases hm : c.useLens
  · have hball : ballCheck (T-offset k) (ballRadius k) D c.ball = true := by
      simpa [angleCheck,hm] using hc
    have hw : ((T-offset k : ℚ) : ℝ) ≤ length g.first := by
      push_cast
      linarith [g.first_lower]
    have h := ballCheck_sound _ _ _ _ hball hw g.second_pos
      (fun hs => by rw [g.second_radius]; exact hD hm hs) g.contact
    simpa [DiskCovering.N22.Lower.Residual.Compact.RectangleGate.Geometry.angle,angleUpper,hm] using h
  · unfold angleCheck at hc
    have hk : k = .lens := by simpa [hm] using hc
    subst k
    simpa [angleUpper,hm] using auxCheck_lens T aux hT haux g ha

structure Certificate (na nd : ℕ) where
  kind : Kind
  paired : Bool
  price : ℚ
  radialPrice : ℚ
  mixing : ℚ
  intercept : ℚ
  arcCut : Fin (na+1) → ℚ
  radial : Fin na → RadialLower
  aux : Fin na → AuxCaps
  dCut : Fin (nd+1) → ℚ
  resourceCap : Fin nd → ResourceCap
  cell : Fin na → Fin nd → AngleCap
  tail : Fin na → AngleCap

def active {na nd} (c : Certificate na nd) (i : Fin na) : Prop :=
  c.kind = .ordinary ∨ (c.radial i).lower ≤ 3
instance {na nd} (c : Certificate na nd) (i : Fin na) : Decidable (active c i) :=
  inferInstanceAs (Decidable (c.kind = .ordinary ∨ (c.radial i).lower ≤ 3))

def upperValue {na nd} (c : Certificate na nd) (i : Fin na) (cap : AngleCap) : ℚ :=
  eCoeff c.kind c.mixing*angleUpper (c.aux i) cap +
  hCoeff c.kind c.mixing*(c.aux i).h + gCoeff c.kind c.mixing*(c.aux i).g

def basicCheck {na nd} (c : Certificate na nd) : Bool := decide
  (0 < na ∧ 0 < nd ∧ 0 ≤ c.price ∧ 0 ≤ c.radialPrice ∧
   0 ≤ c.mixing ∧ c.mixing ≤ 1 ∧
   c.arcCut 0 = 0 ∧ c.arcCut (Fin.last na) = DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap ∧
   c.dCut 0 = radialFloor ∧ c.dCut (Fin.last nd) = tailCut c.paired)

def rowCheck {na nd} (c : Certificate na nd) (i : Fin na) : Bool :=
  radialCheck (c.arcCut i.castSucc) (c.radial i) &&
  decide (11/4 ≤ (c.radial i).lower) &&
  if active c i then
    auxCheck (c.radial i).lower (c.aux i) &&
    angleCheck c.kind (c.radial i).lower (tailCut c.paired) (c.tail i) &&
    decide ((c.tail i).useLens = true ∨ (c.tail i).ball.useSine = true) &&
    decide (upperValue c i (c.tail i)+c.price*c.arcCut i.succ ≤ c.intercept)
  else true

def cellCheck {na nd} (c : Certificate na nd) (i : Fin na) (j : Fin nd) : Bool :=
  if active c i ∧ (c.radial i).lower-offset c.kind-ballRadius c.kind ≤ c.dCut j.succ then
    angleCheck c.kind (c.radial i).lower (c.dCut j.succ) (c.cell i j) &&
    decide (upperValue c i (c.cell i j)+c.price*c.arcCut i.succ+
      c.radialPrice*factor c.kind*resourceUpper c.paired (c.resourceCap j) ≤ c.intercept)
  else true

def check {na nd} (c : Certificate na nd) : Bool :=
  basicCheck c && decide (∀ i, rowCheck c i = true) &&
  decide (∀ j, resourceCheck c.paired (c.dCut j.castSucc) (c.resourceCap j) = true) &&
  decide (∀ i j, cellCheck c i j = true)

theorem coefficients_nonneg (k : Kind) (τ : ℚ) (hτ : 0 ≤ τ ∧ τ ≤ 1) :
    0 ≤ eCoeff k τ ∧ 0 ≤ hCoeff k τ ∧ 0 ≤ gCoeff k τ ∧ 0 ≤ factor k := by
  cases k <;> norm_num [eCoeff,hCoeff,gCoeff,factor, hτ.1, hτ.2]
  exact div_nonneg (sub_nonneg.mpr hτ.2) (by norm_num)

theorem value_le_upper {na nd} (c : Certificate na nd) (i : Fin na) (cap : AngleCap)
    (hτ : 0 ≤ c.mixing ∧ c.mixing ≤ 1) {a d : ℝ} (g : Geometry c.kind a d)
    (he : g.angle ≤ (angleUpper (c.aux i) cap : ℝ))
    (hh : H a ≤ ((c.aux i).h : ℝ)) (hg : G a ≤ ((c.aux i).g : ℝ)) :
    g.value c.mixing ≤ (upperValue c i cap : ℝ) := by
  obtain ⟨he0,hh0,hg0,_⟩ := coefficients_nonneg c.kind c.mixing hτ
  have he0R : (0 : ℝ) ≤ eCoeff c.kind c.mixing := by exact_mod_cast he0
  have hh0R : (0 : ℝ) ≤ hCoeff c.kind c.mixing := by exact_mod_cast hh0
  have hg0R : (0 : ℝ) ≤ gCoeff c.kind c.mixing := by exact_mod_cast hg0
  have h1 := mul_le_mul_of_nonneg_left he he0R
  have h2 := mul_le_mul_of_nonneg_left hh hh0R
  have h3 := mul_le_mul_of_nonneg_left hg hg0R
  dsimp [DiskCovering.N22.Lower.Residual.Compact.RectangleGate.Geometry.value,upperValue]
  push_cast
  linarith

/-- The checked complete mesh gives a global bound on every actual endpoint.
The radial resource and the geometric angle refer to the same `g.second`. -/
theorem check_sound {na nd} (c : Certificate na nd) (hc : check c = true)
    {a d : ℝ} (ha : a ∈ physical U) (hd : (radialFloor : ℝ) ≤ d)
    (g : Geometry c.kind a d) :
    g.value c.mixing+(c.price : ℝ)*a+
      (c.radialPrice*factor c.kind : ℚ)*resource c.paired d ≤ (c.intercept : ℝ) := by
  have hchecks := hc
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hchecks
  rcases hchecks with ⟨⟨⟨hb,hrows⟩,hresources⟩,hcells⟩
  unfold basicCheck at hb
  have hb' := of_decide_eq_true hb
  rcases hb' with ⟨hna,hnd,hp,«hλ»,hτ0,hτ1,ha0,ha1,hd0,hd1⟩
  have hpR : (0 : ℝ) ≤ c.price := by exact_mod_cast hp
  have «hλR» : (0 : ℝ) ≤ c.radialPrice*factor c.kind := by
    have hf := (coefficients_nonneg c.kind c.mixing ⟨hτ0,hτ1⟩).2.2.2
    exact_mod_cast mul_nonneg «hλ» hf
  have hacap : a ≤ (DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap : ℝ) := by
    exact ha.2.trans (by simpa [DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap,arcCap] using DiskCovering.N22.Lower.Residual.ScalarPointCertificate.cap_bound)
  obtain ⟨i,hailo,haihi⟩ := finite_mesh_cover hna (fun i => (c.arcCut i : ℝ))
    (by simpa only [ha0,Rat.cast_zero] using ha.1) (by simpa only [ha1] using hacap)
  have hr := hrows i
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at hr
  rcases hr with ⟨⟨hrad,hT⟩,hactive⟩
  have hTa := radialCheck_sound_after _ _ hrad ha hailo
  have hact : active c i := by
    by_cases hk : c.kind = .ordinary
    · exact Or.inl hk
    · right
      have h := hTa.trans (g.marked hk)
      exact_mod_cast h
  simp only [hact,ite_true,Bool.and_eq_true,decide_eq_true_eq] at hactive
  rcases hactive with ⟨⟨⟨haux,htail⟩,htailfree⟩,htailbudget⟩
  have hHG := auxCheck_sound _ _ hT haux hTa
  have hprice : (c.price : ℝ)*a ≤ ((c.price*c.arcCut i.succ : ℚ) : ℝ) := by
    simpa only [Rat.cast_mul] using mul_le_mul_of_nonneg_left haihi hpR
  by_cases hdtail : (tailCut c.paired : ℝ) ≤ d
  · have he := angleCheck_sound _ _ _ _ hT haux htail g hTa (by
      intro hl hs
      rcases htailfree with hh | hh
      · simp [hl] at hh
      · simp [hs] at hh)
    have hv := value_le_upper c i (c.tail i) ⟨hτ0,hτ1⟩ g he hHG.1 hHG.2
    have hbudget : ((upperValue c i (c.tail i) : ℚ) : ℝ)+
        ((c.price*c.arcCut i.succ : ℚ) : ℝ) ≤ (c.intercept : ℝ) := by
      exact_mod_cast htailbudget
    rw [resource_tail c.paired hdtail]
    linarith
  · have hdup : d ≤ (tailCut c.paired : ℝ) := (lt_of_not_ge hdtail).le
    obtain ⟨j,hdjlo,hdjhi⟩ := finite_mesh_cover hnd (fun j => (c.dCut j : ℝ))
      (by simpa only [hd0] using hd) (by simpa only [hd1] using hdup)
    have hj := hcells i j
    have hfeasible : (c.radial i).lower-offset c.kind-ballRadius c.kind ≤ c.dCut j.succ := by
      have hb0 : (0 : ℝ) ≤ ballRadius c.kind := by cases c.kind <;> norm_num [ballRadius]
      have hfirst : ((c.radial i).lower : ℝ)-(offset c.kind : ℝ) ≤ length g.first := by
        linarith [g.first_lower]
      have hl := endpoint_radius_lower hb0 hfirst g.contact
      rw [g.second_radius] at hl
      have h := hl.trans hdjhi
      exact_mod_cast h
    simp only [cellCheck,hact,hfeasible,and_self,ite_true,Bool.and_eq_true,decide_eq_true_eq] at hj
    have he := angleCheck_sound _ _ _ _ hT haux hj.1 g hTa (fun _ _ => hdjhi)
    have hv := value_le_upper c i (c.cell i j) ⟨hτ0,hτ1⟩ g he hHG.1 hHG.2
    have hres := resourceCheck_sound _ _ _ (hresources j) hdjlo
    have hres' := mul_le_mul_of_nonneg_left hres «hλR»
    have hbudget : ((upperValue c i (c.cell i j) : ℚ) : ℝ)+
        ((c.price*c.arcCut i.succ : ℚ) : ℝ)+
        ((c.radialPrice*factor c.kind : ℚ) : ℝ)*
          (resourceUpper c.paired (c.resourceCap j) : ℝ) ≤ (c.intercept : ℝ) := by
      exact_mod_cast hj.2
    push_cast at hbudget hprice ⊢
    linarith

end DiskCovering.N22.Lower.Residual.Compact.RectangleGate
