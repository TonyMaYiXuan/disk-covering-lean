module

public import DiskCovering.N29.Lower.B17.K10.Single.ProviderArc
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength DiskCovering.N29.Lower.B17.B17Unit22 Geometry.Basic.OrthogonalPhase
open scoped BigOperators Classical Fin.NatCast

noncomputable section
private theorem cos_tangent {a b:ℝ} (a0:a∈Set.Icc (-(Real.pi/2)) (Real.pi/2))
    (b0:b∈Set.Icc (-(Real.pi/2)) (Real.pi/2)) :
    Real.cos a≤Real.cos b-Real.sin b*(a-b):=by
  have conc:=strictConcaveOn_cos_Icc.concaveOn
  rcases lt_trichotomy a b with ab|eq|ba
  · have h:=conc.le_slope_of_hasDerivWithinAt a0 b0 ab (Real.hasDerivAt_cos b).hasDerivWithinAt
    rw [slope_def_field] at h
    have h' : (-Real.sin b) * (b-a) ≤ Real.cos b-Real.cos a := (le_div_iff₀ (sub_pos.mpr ab)).mp h
    nlinarith only [h']
  · rw [eq];simp
  · have h:=conc.slope_le_of_hasDerivWithinAt b0 a0 ba (Real.hasDerivAt_cos b).hasDerivWithinAt
    rw [slope_def_field] at h
    have h':= (div_le_iff₀ (sub_pos.mpr ba)).mp h
    nlinarith only [h']

def penalty (phase x:ℝ) := 1-Real.cos (2*Real.pi*(x-phase))
def slopeAt (phase x:ℝ) := 2*Real.pi*Real.sin (2*Real.pi*(x-phase))
theorem linear_fee {a b phase:ℝ} (ai:|a-phase|≤1/4) (bi:|b-phase|≤1/4) :
    penalty phase b+slopeAt phase b*(a-b)≤penalty phase a:=by
  have inside (x:ℝ) (h:|x-phase|≤1/4):2*Real.pi*(x-phase)∈Set.Icc (-(Real.pi/2)) (Real.pi/2):=by
    obtain ⟨l,u⟩:=abs_le.mp h
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ)≤2*Real.pi),
      mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ)≤2*Real.pi)]
  have tangent:=cos_tangent (inside a ai) (inside b bi)
  dsimp only [penalty,slopeAt];nlinarith only [tangent]

theorem difference {x y:Point} {g phase lo:ℝ} (positive:0≤lo)
    (xlo:lo≤length x) (ylo:lo≤length y)
    (cs:dot x y=length x*length y*Real.cos (2*Real.pi*g))
    (sn:cross x y=length x*length y*Real.sin (2*Real.pi*g)) :
    2*lo^2*penalty phase g ≤ sqNorm x+sqNorm y-
      2*(Real.cos (2*Real.pi*phase)*dot x y+Real.sin (2*Real.pi*phase)*cross x y) := by
  have norm:lo^2≤length x*length y:=by
    rw [pow_two];exact mul_le_mul xlo ylo positive (length_nonneg _)
  have non:0≤penalty phase g:=sub_nonneg.mpr (Real.cos_le_one _)
  have h:=mul_le_mul_of_nonneg_right norm non
  have trig:Real.cos (2*Real.pi*(g-phase))=
      Real.cos (2*Real.pi*g)*Real.cos (2*Real.pi*phase)+Real.sin (2*Real.pi*g)*Real.sin (2*Real.pi*phase):=by
    rw [mul_sub,Real.cos_sub]
  dsimp only [penalty] at h ⊢
  rw [trig] at h
  rw [cs,sn,←length_sq,←length_sq,trig]
  nlinarith only [h,sq_nonneg (length x-length y)]

variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}

theorem current (W:Drawn C) (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3) (j:Slot10) :
    let x:=owners W j;let y:=owners W (j+1);let g:=ownerGap W j
    dot x y=length x*length y*Real.cos (2*Real.pi*g) ∧ cross x y=length x*length y*Real.sin (2*Real.pi*g):=by
  have fee:=provider_window W M coarse cap E short j (1:Fin 11)
  have succ : (((1 : Fin 11).val : ℕ) : Slot10) = 1 := rfl
  simpa [ownerWalk,succ] using fee.2.2

def variation (o:Slot10→Point) (phase:ℝ) := ∑ j,(sqNorm (o j)+sqNorm (o (j+1))-
  2*(Real.cos (2*Real.pi*phase)*dot (o j) (o (j+1))+Real.sin (2*Real.pi*phase)*cross (o j) (o (j+1))))

theorem spent (W:Drawn C) (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3) (phase:ℝ):
    2*((q:ℝ)-1)^2*(∑ j,penalty phase (ownerGap W j))≤variation (owners W) phase:=by
  rw [Finset.mul_sum]
  unfold variation
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨cs,sn⟩:=current W M coarse cap E short j
  exact difference (by norm_num [q]) (ar_radii W M coarse cap j).1.1 (ar_radii W M coarse cap (j+1)).1.1 cs sn

/-- A common slope is shared by the ten original gaps. The summation retains
the slack from a genuinely shorter gap, or an actual repeated provider. -/
theorem aggregate (W:Drawn C) (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3)
    (phase price:ℝ) (base:Slot10→ℝ) (within:∀ j,|base j-phase|≤1/4)
    (eligible:0≤phase ∧ phase≤(ownerCap:ℝ))
    (adjust:∀ j,0≤(slopeAt phase (base j)-price)*(ownerGap W j-base j)) :
    2*((q:ℝ)-1)^2*(price+∑ j,(penalty phase (base j)-price*base j))≤variation (owners W) phase:=by
  have gaps:=edge_bill W M coarse cap E short
  have each (j):penalty phase (base j)-price*base j+price*ownerGap W j≤penalty phase (ownerGap W j):=by
    have z:=gaps.1 j
    have a:|ownerGap W j-phase|≤1/4:=by
      apply abs_le.mpr;norm_num [ownerCap] at z eligible;constructor <;> linarith
    have fee:=linear_fee a (within j)
    nlinarith only [fee,adjust j]
  have bill:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,gaps.2,mul_one,add_comm] at bill
  exact (mul_le_mul_of_nonneg_left bill (by positivity)).trans (spent W M coarse cap E short phase)

theorem polygon (W:Drawn C) (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (E:EarOffset (origins D hb) C.frame C.cumulative) (short:∀ j,paidRun C.cumulative j≤3) :
    ((q:ℝ)-1)^2*Real.sin (2*Real.pi*(ownerCap:ℝ))/(ownerCap:ℝ)≤
      ∑j,cross (owners W j) (owners W (j+1)):=by
  let H:ℝ:=ownerCap
  have hp:0<H:=by norm_num [H,ownerCap]
  have piBound:2*Real.pi*H≤Real.pi:=by dsimp [H,ownerCap];norm_num;linarith only [Real.pi_pos]
  have ang:0≤2*Real.pi*H:=by positivity
  have sgn:=Real.sin_nonneg_of_nonneg_of_le_pi ang piBound
  have bill:=edge_bill W M coarse cap E short
  have each (j):ownerGap W j*(((q:ℝ)-1)^2*Real.sin (2*Real.pi*H)/H)≤cross (owners W j) (owners W (j+1)):=by
    let g:=ownerGap W j
    have gr:=bill.1 j
    have frac:0≤g/H ∧ g/H≤1:=⟨div_nonneg gr.1 hp.le,(div_le_one hp).mpr gr.2⟩
    have conc:=strictConcaveOn_sin_Icc.concaveOn.2 (show (0:ℝ)∈Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show 2*Real.pi*H∈Set.Icc 0 Real.pi from ⟨ang,piBound⟩) (sub_nonneg.mpr frac.2) frac.1 (sub_add_cancel _ _)
    have sq:((q:ℝ)-1)^2≤length (owners W j)*length (owners W (j+1)):=by
      rw [pow_two];exact mul_le_mul (ar_radii W M coarse cap j).1.1 (ar_radii W M coarse cap (j+1)).1.1
        (by norm_num [q]) (length_nonneg _)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.sin_zero] at conc
    rw [show g/H*(2*Real.pi*H)=2*Real.pi*g by field_simp] at conc
    have prod:=mul_le_mul sq conc (mul_nonneg frac.1 sgn) (mul_nonneg (length_nonneg _) (length_nonneg _))
    rw [(current W M coarse cap E short j).2]
    calc
      _ = ((q:ℝ)-1)^2*(g/H*Real.sin (2*Real.pi*H)) := by ring
      _ ≤ _ := prod
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)
  simpa only [←Finset.sum_mul,bill.2,one_mul,H] using sum
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments
