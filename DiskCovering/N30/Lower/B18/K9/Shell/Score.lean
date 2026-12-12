module

public import DiskCovering.N30.Lower.B18.K9.Shell.FourExclusion
public import DiskCovering.N30.Lower.B18.Fans.Three.Gain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineScore
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open B16.StarFaceGeometry B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual Zero.B18Actual.NineDual Dual.B18Actual.NineDual
open scoped Classical BigOperators

def rate (w m : Nat) (i : Fin 9) : Nat :=
  if w=4 then 12462 else if m=i.val+1 then 5636 else if w=3 then 2254 else 0
def score (w : Fin 9→Nat) (m : Nat) := ∑i,rate (w i) m i
def limit (back : Bool) (d : Fin 3) := if d=0 then 4504 else if (if back then d=2 else d=1) then 3957 else 5087

private theorem global_ceiling (back : Bool) : 0<(7.59+1/2+(∑v,coefficients back 0 v):ℚ) ∧
    totalFee back 0 < (7.59+1/2+(∑v,coefficients back 0 v))*(2*3.141592)-18*1.5968+14340/10000:=by
  cases back <;> decide +kernel

private theorem zero_ceiling (back : Bool) (d : Fin 3) : 0<(7.59+1/2+(∑v,coefficients back (zeroRow back d) v):ℚ) ∧
    revised back d < (7.59+1/2+(∑v,coefficients back (zeroRow back d) v))*(2*3.141592)-18*1.5968+
      (limit back d:ℚ)/10000:=by
  cases back <;> fin_cases d <;> decide +kernel

noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable {a b : Nat} (T : Marking M P hk a b) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

theorem double_at (i : Fin 9) (B : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding) (jumps : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole B)
    (good : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut B (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole)) (mark : B.mark=i.val+1) :
    ∃j,jump M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j=2:=by
  let s:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val
  have hsh : s = Classification.TwoFanTours.index hk T.base i := by simp [s, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell]
  have valid:=good i B.offset (show DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.cutAt B i=some B.offset from ite_eq_left mark)
  have within : B.offset<width M P whole s:=by
    by_contra! h
    have plain (j : Fin (width M P whole s)) : jump M P whole s j=1:=by
      have hj : j.val < width M P whole s := j.isLt
      rw [jumps i j,ite_eq_right (by omega)]
    have eq : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=width M P whole s:=by
      rw [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word, ← hsh, Planar.B18Actual.RunGeometry.sum_steps]
      simp [plain]
    omega
  let j : Fin (width M P whole s):=⟨B.offset,within⟩
  have double : jump M P whole s j=2:=(jumps i j).trans (ite_eq_left ⟨mark,rfl⟩)
  exact ⟨j,double⟩

theorem on_receiver (hb : M.diagram.B=18) (few : ears D≤1) (i : Fin 9) (B : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding)
    (jumps : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole B) (good : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut B (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole)) :
    (rate (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i) B.mark i:ℝ)/10000≤Fans.Four.B18Actual.FourFanGain.received M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) few:=by
  let s:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val
  have hsh : s = Classification.TwoFanTours.index hk T.base i := by simp [s, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell]
  by_cases four : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=4
  · rw [rate,ite_eq_left four]
    have four' : Planar.B18Actual.RunGeometry.steps M P whole s = 4 := by rwa [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word, ← hsh] at four
    have pay:=Fans.Four.B18Actual.FourFanGain.four M P whole s hb few four'
    norm_num at pay ⊢
    exact pay
  by_cases mark : B.mark=i.val+1
  · obtain ⟨j,double⟩:=double_at T whole i B jumps good mark
    let pay:=fun v : Fin (width M P whole s)=>if jump M P whole s v=2 then Fans.Four.B18Actual.FourFanGain.bonus else 0
    have nonneg (v : Fin (width M P whole s)) : 0≤pay v:=by dsimp only [pay];split <;> norm_num [Fans.Four.B18Actual.FourFanGain.bonus]
    have got:=Finset.single_le_sum (s:=Finset.univ) (fun v _=>nonneg v) (Finset.mem_univ j)
    have current : pay j=Fans.Four.B18Actual.FourFanGain.bonus:=ite_eq_left double
    rw [current] at got
    have L:=got.trans (Fans.Four.B18Actual.FourFanGain.outside M P whole s (few:=few))
    norm_num [rate,four,mark,Fans.Four.B18Actual.FourFanGain.bonus] at L ⊢
    exact L
  by_cases three : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=3
  · have plain (j : Fin (width M P whole s)) : jump M P whole s j=1:=by
      rw [jumps i j,ite_eq_right (fun e=>mark e.1)]
    rw [rate,ite_eq_right four,ite_eq_right mark,ite_eq_left three]
    have three' : Planar.B18Actual.RunGeometry.steps M P whole s = 3 := by rwa [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word, ← hsh] at three
    have pay:=Fans.Three.B18Actual.ThreeFanGain.three M P whole s hb few three' plain
    norm_num at pay ⊢
    exact pay
  simp only [rate,ite_eq_right four,ite_eq_right mark,ite_eq_right three,Nat.cast_zero,zero_div]
  exact Fans.Four.B18Actual.FourFanGain.positive M P whole s few

theorem earned (hb : M.diagram.B=18) (few : ears D≤1) (B : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding)
    (jumps : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole B) (good : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut B (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole)) :
    (score (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) B.mark:ℝ)/10000≤∑s,Fans.Four.B18Actual.FourFanGain.received M P whole s few:=by
  let e : Fin 9≃Fin P.size:=(Equiv.addLeft (T.base.cast hk)).trans (finCongr hk.symm)
  rw [←e.sum_comp (fun s=>Fans.Four.B18Actual.FourFanGain.received M P whole s few)]
  unfold score
  rw [Nat.cast_sum,Finset.sum_div]
  exact Finset.sum_le_sum (fun i _=>by
    have hsh : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val = e i := by simp [e, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell, Classification.TwoFanTours.index]
    rw [← hsh]
    exact on_receiver T whole hb few i B jumps good)

end

noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable (back : Bool) (T : Marking M P hk 2 (shapeB back)) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

theorem bounds (hm : M.diagram.m=30) (hb : M.diagram.B=18) (B : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding) (j : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole B)
    (good : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut B (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole)) :
    let w:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole
    score w B.mark<14340 ∧ ∀i : Fin 9,w (finRotate 9 i)=0 →
      paint 2 (shapeB back) (finRotate 9 i)=paint 2 (shapeB back) i →
      score w B.mark<limit back (paint 2 (shapeB back) i):=by
  let few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  have price:=earned T whole hb few B j good
  have lower:=Fans.Four.B18Actual.FourFanGain.inner M P whole hb few
  constructor
  · have upper:=total_upper back T whole 0 hm hb
    have c:=global_ceiling back
    have pos : 0<(7.59+1/2+(∑v,power back 0 v):ℝ):=by
      have h : ((0:ℚ):ℝ)<((7.59+1/2+(∑v,coefficients back 0 v):ℚ):ℝ):=Rat.cast_lt.mpr c.1
      dsimp only [power]; push_cast at h; norm_num at h ⊢; linarith only [h]
    have less : (totalFee back 0:ℝ)<(7.59+1/2+(∑v,power back 0 v))*(2*3.141592)-18*1.5968+14340/10000:=by
      have h : ((totalFee back 0:ℚ):ℝ)<(((7.59+1/2+(∑v,coefficients back 0 v))*(2*3.141592)-18*1.5968+14340/10000:ℚ):ℝ):=Rat.cast_lt.mpr c.2
      dsimp only [power]; push_cast at h; norm_num at h ⊢; linarith only [h]
    have pi:=mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left Real.pi_gt_d6 (by norm_num : (0:ℝ)<2)) pos
    dsimp only [rimBill] at upper
    have p : (score (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) B.mark:ℝ)<14340:=by linarith only [price,lower,upper,pi,less]
    exact_mod_cast p
  · intro i zero ordinary
    let d:=paint 2 (shapeB back) i
    let r:=zeroRow back d
    have upper:=zero_total_upper back T whole hm hb i zero ordinary
    have c:=zero_ceiling back d
    have pos : 0<(7.59+1/2+(∑v,power back r v):ℝ):=by
      have h : ((0:ℚ):ℝ)<((7.59+1/2+(∑v,coefficients back (zeroRow back d) v):ℚ):ℝ):=Rat.cast_lt.mpr c.1
      dsimp only [power,r]; push_cast at h; norm_num at h ⊢; linarith only [h]
    have less : (revised back d:ℝ)<(7.59+1/2+(∑v,power back r v))*(2*3.141592)-18*1.5968+(limit back d:ℝ)/10000:=by
      have h : ((revised back d:ℚ):ℝ)<(((7.59+1/2+(∑v,coefficients back (zeroRow back d) v))*(2*3.141592)-18*1.5968+(limit back d:ℚ)/10000:ℚ):ℝ):=Rat.cast_lt.mpr c.2
      dsimp only [power,r]; push_cast at h; norm_num at h ⊢; linarith only [h]
    have pi:=mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left Real.pi_gt_d6 (by norm_num : (0:ℝ)<2)) pos
    dsimp only [rimBill] at upper
    change _+_+(∑v,power back r v)*(2*Real.pi)≤(revised back d:ℝ) at upper
    have p : (score (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) B.mark:ℝ)<(limit back d:ℝ):=by linarith only [price,lower,upper,pi,less]
    exact_mod_cast p

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineScore
