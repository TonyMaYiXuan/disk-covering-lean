module

public import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Arms
meta import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Arms

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineDual
open Dual.B18Actual.NineDual (original_bill_eq power rimBill totalFee)
open DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual (coefficients each_core each_side shapeB sideBill sideFee)
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open B16.StarFaceGeometry
open scoped BigOperators Classical

def zeroRow (back : Bool) (d : Fin 3) : Fin 4:=
  if d=0 then 1 else if (if back then d=2 else d=1) then 2 else 3
def zeroFee (back : Bool) (d : Fin 3) : ℚ:=if zeroRow back d=3 then 2.187407 else 2.729203

theorem zeroSign (back : Bool) (d : Fin 3) :
    DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZeroTurns.check (coefficients back (zeroRow back d) d) (zeroFee back d) 16 0 6.2832=true:=by
  have h : (coefficients back (zeroRow back d) d = 0.434 ∧ zeroFee back d = 2.729203) ∨
      (coefficients back (zeroRow back d) d = 0.117 ∧ zeroFee back d = 2.187407) := by
    cases back <;> fin_cases d <;> decide +kernel
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZeroTurns.deep_first
  · rw [h1, h2]; exact DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZeroTurns.deep_third

def revised (back : Bool) (d : Fin 3) :=
  let r:=zeroRow back d
  totalFee back r - 2*sideFee back r d + zeroFee back d + 1.277634

theorem one_excess (back : Bool) (d : Fin 3) :
    0<7.59+(1/2:ℚ)+(∑v,coefficients back (zeroRow back d) v) ∧
    revised back d+1/20 <
    (7.59+1/2+(∑v,coefficients back (zeroRow back d) v))*(2*3.141592)-16*1.5968-2.63 := by
  cases back <;> fin_cases d <;> decide +kernel

noncomputable section

private theorem replace_pair {ι : Type} [Fintype ι] [DecidableEq ι] (A C : ι→ℝ)
    (i j : ι) (hij : i≠j) (K : ℝ) (joined : A i+A j≤K) (localFee : ∀z,A z≤C z) :
    (∑k,A k) ≤ (∑k,C k)-C i-C j+K := by
  let S:=(Finset.univ:Finset ι).erase i
  have jm : j∈S:=Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have residual:=Finset.sum_le_sum (s:=S.erase j) (fun z _=>localFee z)
  have a:=Finset.sum_erase_add S A jm
  have a':=Finset.sum_erase_add Finset.univ A (Finset.mem_univ i)
  have c:=Finset.sum_erase_add S C jm
  have c':=Finset.sum_erase_add Finset.univ C (Finset.mem_univ i)
  change (∑k∈S,A k)+A i=_ at a'
  change (∑k∈S,C k)+C i=_ at c'
  linarith only [residual,a,a',c,c',joined]

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable (back : Bool) (T : Marking M P hk 2 (shapeB back)) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

theorem zero_total_upper (hm : M.diagram.m=30) (hb : M.diagram.B=18) (i : Fin 9)
    (zero : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole (finRotate 9 i)=0)
    (ordinary : paint 2 (shapeB back) (finRotate 9 i)=paint 2 (shapeB back) i) :
    let d:=paint 2 (shapeB back) i
    let r:=zeroRow back d
    (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,rimBill f)+
      (∑v,power back r v)*(2*Real.pi)≤(revised back d:ℝ):=by
  let d:=paint 2 (shapeB back) i
  let r:=zeroRow back d
  let j:=finRotate 9 i
  let w:=zeroFee back d
  let S:=sideBill back T whole r
  let C:=fun k=>((sideFee back r (paint 2 (shapeB back) k)):ℝ)
  have few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  have owned:=zero_owner T whole hb few i zero
  have z:=original_zero T whole (zeroSign back d) hb few i zero ordinary
  have close : S i+S j≤(w:ℝ)+1.277634:=by
    dsimp only [S,sideBill,j]
    rw [ordinary,owned]
    dsimp only at z
    linarith only [z]
  have apart : i≠j:=(show ∀k : Fin 9, k≠finRotate 9 k by decide +kernel) i
  have side:=replace_pair S C i j apart _ close (each_side back T whole r few)
  have core:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>each_core back T whole r k)
  have joint:=original_bill_eq back T whole r hm hb
  have fee : C j=C i:=by dsimp [C,j];rw [ordinary]
  rw [fee] at side
  dsimp only [S,C,revised,totalFee,w,r,d,rimBill] at side core joint ⊢
  push_cast
  linarith only [side,core,joint]

theorem zero_margins (hm : M.diagram.m=30) (hb : M.diagram.B=18) (i : Fin 9)
    (zero : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole (finRotate 9 i)=0)
    (ordinary : paint 2 (shapeB back) (finRotate 9 i)=paint 2 (shapeB back) i) :
    let d:=paint 2 (shapeB back) i
    let r:=zeroRow back d
    (7.59+1/2+(∑v,power back r v))*(2*Real.pi)-18*1.5968+
      (ears D:ℝ)*(2*1.5968-2.63)≤ (revised back d:ℝ):=by
  have upper:=zero_total_upper back T whole hm hb i zero ordinary
  have lower:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineAnnulus.inner_lower M P whole hm hb
  dsimp only [rimBill] at upper
  linarith only [lower,upper]

/-- At one original ear every empty receiver of the unequal fan must be a genuine
junction of two different deep vertices, in either orientation of the shell. -/
theorem one_zero_is_port (hm : M.diagram.m=30) (hb : M.diagram.B=18) (one : ears D=1) (i : Fin 9)
    (zero : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole (finRotate 9 i)=0) :
    paint 2 (shapeB back) (finRotate 9 i)≠paint 2 (shapeB back) i:=by
  intro ordinary
  let d:=paint 2 (shapeB back) i
  let r:=zeroRow back d
  have actual:=zero_margins back T whole hm hb i zero ordinary
  rw [one,Nat.cast_one] at actual
  have a:=one_excess back d
  have pos : 0<(7.59+1/2+(∑v,power back r v):ℝ):=by
    have h : ((0:ℚ):ℝ)<((7.59+(1/2:ℚ)+(∑v,coefficients back (zeroRow back d) v):ℚ):ℝ):=by exact_mod_cast a.1
    dsimp only [power,r]; push_cast at h; norm_num at h ⊢; linarith only [h]
  have small : (revised back d:ℝ)+1/20<
      (7.59+1/2+(∑v,power back r v))*(2*3.141592)-16*1.5968-2.63:=by
    have h : ((revised back d+1/20:ℚ):ℝ)<
        (((7.59+1/2+(∑v,coefficients back (zeroRow back d) v))*(2*3.141592)-16*1.5968-2.63:ℚ):ℝ):=by exact_mod_cast a.2
    dsimp only [power,r]; push_cast at h; norm_num at h ⊢; linarith only [h]
  have pi:=mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left Real.pi_gt_d6 (by norm_num : (0:ℝ)<2)) pos
  dsimp only at actual
  linarith only [small,pi,actual]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineDual
