module

public import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Ledger
public import DiskCovering.N30.Lower.B18.K9.Shell.StrongScore

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualOriginal
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open B16.StarFaceGeometry Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual Zero.B18Actual.NineDual Dual.B18Actual.NineDual DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualChart DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualFacePrices
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable (T : Marking M P hk 3 3) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

def wires (p : Fin 4) (u : Pose) (r : Fin 22) :=
  ∑j : Fin 3, rate (cedge p u r j)*squared T whole (sideKey p u r j).1 (sideKey p u r j).2/4

theorem transfer_zero (p : Fin 4) (u : Pose) : (∑r,wires T whole p u r)=0:=by
  let X:=fun e : Fin 21×Fin 21=>squared T whole e.1 e.2/40000
  let F:=fun (e : Fin 21×Fin 21) (r : Fin 22) (j : Fin 3)=>if sideKey p u r j=e then cedge p u r j else 0
  have each (r : Fin 22) (j : Fin 3) :
      rate (cedge p u r j)*squared T whole (sideKey p u r j).1 (sideKey p u r j).2/4=
      ∑e,(F e r j:ℝ)*X e:=by
    rw [Finset.sum_eq_single (sideKey p u r j)]
    · simp only [F,ite_true,rate,X];ring
    · intro e _ no
      simp only [F,ite_eq_right (Ne.symm no),Int.cast_zero,zero_mul]
    · simp
  simp only [wires,each]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Fin 3))) (t:=(Finset.univ : Finset (Fin 21×Fin 21)))]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  simp only [←Finset.sum_mul]
  change ((∑r,∑j,(F e r j:ℝ))*X e)=0
  have value : (∑r,∑j,(F e r j:ℝ))=0:=by exact_mod_cast cancel p u e
  rw [value,zero_mul]

theorem one (hm : M.diagram.m=30) (hb : M.diagram.B=18) (p : Fin 4) (u : Pose) (h : zeros T whole p u) (r : Fin 22) :
    areas T whole r+(∑v,rate (iffRate p u v)*angleAt (siteAt T v) (actual T whole r))+
      wires T whole p u r ≤ ((localRow p u r).fare:ℝ)/1000000:=by
  have few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  have A:=mounted T whole few r
  let v:=here T whole r
  have ne (a b : Fin 3) (diff : a≠b) : v a≠v b:=fun eq=>diff (A.2 eq)
  have paid:=Ears.NinePath.Ring.Faces.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) (faced p u r) (charged p u r)
    (actual T whole r) (A.1 0) (A.1 1) (A.1 2) (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))
  have rev (i j : Fin 3) : TwoEars.Fan.Zero.sideSq D (v i) (v j)=TwoEars.Fan.Zero.sideSq D (v j) (v i):=by
    dsimp only [TwoEars.Fan.Zero.sideSq];rw [length_vsub_swap]
  have sumprice:=cost_split T whole p u few r
  unfold wires
  simp_rw [physical_side T whole p u hm hb h]
  rw [Fin.sum_univ_three] at sumprice ⊢
  dsimp only [faced] at paid
  change area (actual T whole r) upperRadius+rate (cangle p u r 0)*ang T whole r 0+
    rate (cangle p u r 1)*ang T whole r 1+rate (cangle p u r 2)*ang T whole r 2+
    (rate (cedge p u r 0)*TwoEars.Fan.Zero.sideSq D (v 2) (v 1)+
     rate (cedge p u r 1)*TwoEars.Fan.Zero.sideSq D (v 0) (v 2)+
     rate (cedge p u r 2)*TwoEars.Fan.Zero.sideSq D (v 1) (v 0))/4≤_ at paid
  rw [rev 2 1,rev 0 2,rev 1 0] at paid
  dsimp only [v, DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualChart.reindex] at paid
  dsimp only [areas]
  simp only [show (0+1:Fin 3)=1 by decide, show (0+2:Fin 3)=2 by decide,
    show (1+1:Fin 3)=2 by decide, show (1+2:Fin 3)=0 by decide,
    show (2+1:Fin 3)=0 by decide, show (2+2:Fin 3)=1 by decide]
  linarith only [paid,sumprice]

theorem constrained (hm : M.diagram.m=30) (hb : M.diagram.B=18) (p : Fin 4) (u : Pose) (h : zeros T whole p u)
    (B : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding) (j : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole B) (good : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut B (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole)) :
    DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineScore.enhanced (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) B.mark<threshold p:=by
  let few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  let qw:=∑v : Fin 12,iffRate p u v
  have earned:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineScore.enhanced_earned T whole hb few B j good
  have lower:=Fans.Four.B18Actual.FourFanGain.inner M P whole hb few
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun r _=>one T whole hm hb p u h r)
  have credit : (∑r : Fin 22,∑v,rate (iffRate p u v)*angleAt (siteAt T v) (actual T whole r))=
      ((qw:ℝ)/10000)*(2*Real.pi):=by
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    dsimp only [qw]
    rw [Int.cast_sum,Finset.sum_div,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    by_cases active : iffRate p u v=0
    · simp [rate,active]
    · rw [turn_full T whole p u h hm hb v active];rfl
  simp only [Finset.sum_add_distrib,credit,transfer_zero,add_zero,←Finset.sum_div,←Int.cast_sum,
    original_area T whole hm hb few] at paid
  change _+_+((qw:ℝ)/10000)*(2*Real.pi)≤(mass p u:ℝ)/1000000 at paid
  obtain ⟨pos,fee⟩:=slack p u
  have pos' : (0:ℝ)<8.09+(qw:ℝ)/10000:=by
    have h : ((0:ℚ):ℝ)<((8.09+(qw:ℚ)/10000:ℚ):ℝ):=Rat.cast_lt.mpr pos
    push_cast at h; norm_num at h ⊢; linarith only [h]
  have fee' : (mass p u:ℝ)/1000000<(8.09+(qw:ℝ)/10000)*(2*3.141592)-18*1.5968+(threshold p:ℝ)/10000:=by
    have h : (((mass p u:ℚ)/1000000:ℚ):ℝ)<(((8.09+(qw:ℚ)/10000)*(2*3.141592)-18*1.5968+(threshold p:ℚ)/10000:ℚ):ℝ):=
      Rat.cast_lt.mpr fee
    push_cast at h; norm_num at h ⊢; linarith only [h]
  have circle:=mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left Real.pi_gt_d6 (by norm_num : (0:ℝ)<2)) pos'
  dsimp only [rimBill] at paid
  have result : (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineScore.enhanced (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) B.mark:ℝ)<(threshold p:ℝ):=by
    linarith only [earned,lower,paid,circle,fee']
  exact_mod_cast result

end
end DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualOriginal
