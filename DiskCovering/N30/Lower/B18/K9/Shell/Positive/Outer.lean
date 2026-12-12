module

public import DiskCovering.N30.Lower.B18.K9.Shell.Positive.Angles

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveOuter
open Root (upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open Classification.EighteenFan.OuterPairs B16.StarFaceGeometry B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveAngles Fans.Four.B18Actual.FourFanWalk
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable (T : Marking M P hk 3 3) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram
def amount (i : Fin 9) :=
  ∑j∈Finset.range (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i),edgeTurn D (path D (Planar.B18Actual.RunGeometry.first M P (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val)) j)

theorem one_turn (hb : M.diagram.B=18) (few : ears D≤1) : (∑i,amount T whole i)=2*Real.pi:=by
  let u:=Planar.B18Actual.RunGeometry.first M P (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T 0)
  let arr:=fun j : ℕ=>edgeTurn D (path D u j)
  let bill:=fun n : ℕ=>∑j∈Finset.range n,arr j
  have «prefix» (m : ℕ) (hm : m≤9) :
      (∑j∈Finset.range m,amount T whole (j:Fin 9))=bill (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix T whole m):=by
    induction m with
    | zero=>simp [bill,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix]
    | succ m ih=>
      have small : m<9:=by omega
      rw [Finset.sum_range_succ,ih (by omega)]
      rw [show DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix T whole (m+1)=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix T whole m+DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole (m:Fin 9) from Finset.sum_range_succ _ _]
      simp only [bill,Finset.sum_range_add];congr 1
      unfold amount
      rw [show ((m:Fin 9)).val=m from Nat.mod_eq_of_lt small,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.first_owner T whole few]
      simp only [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.ownerAt,B15.PositiveCells.ShellFan.path_add,arr,u]
  have total : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix T whole 9=18:=by
    unfold DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix
    rw [←Fin.sum_univ_eq_sum_range]
    simpa only [Fin.cast_val_eq_self] using DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.total T whole hb few
  have full:=Classification.ShortSeparator.full_turn D u
  unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» DiskCovering.Geometry.Basic.SignedAngle.turn at full
  rw [←Finset.sum_div] at full
  have raw : bill M.diagram.B=2*Real.pi:=by
    simpa only [bill,arr,edgeTurn,point,path_step,one_mul] using
      (div_eq_iff (by positivity : 2*Real.pi≠0)).mp full
  have h:=«prefix» 9 le_rfl
  rw [total,←hb,←Fin.sum_univ_eq_sum_range] at h
  simpa only [Fin.cast_val_eq_self] using h.trans raw

def walks (s : Fin P.size) :=
  ∑j∈Finset.range (width M P whole s),
    (cross (loc M P whole s j) (loc M P whole s (j+1))/(2*upperRadius^2)-areaAt M P whole s j)
def credit (i : Fin 9) := walks (M:=M) (P:=P) whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val)
  -0.55*receiver T whole i-8.1*amount T whole i+1.829*(DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i:ℝ)

theorem compared (hb : M.diagram.B=18) (few : ears D≤1) (i : Fin 9) :
    credit T whole i=Fans.Four.B18Actual.FourFanGain.received M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) few-
    0.05*receiver T whole i-0.51*amount T whole i+0.2322*(DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i:ℝ):=by
  unfold Fans.Four.B18Actual.FourFanGain.received
  rw [Fans.Four.B18Actual.FourFanGain.accum M P whole _ hb few _ le_rfl]
  have hsh : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val = Classification.TwoFanTours.index hk T.base i := by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell]
  dsimp only [credit,walks,receiver,amount,Fans.Four.B18Actual.FourFanGain.walkValue,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word,Planar.B18Actual.RunGeometry.steps]
  rw [← hsh]
  ring

theorem annulus (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    8.65*(2*Real.pi)-18*1.829+(∑i,credit T whole i)≤
      ∑r : Fin 22,(area (Equal.B18Actual.NineEqualOriginal.actual T whole r) upperRadius-0.55*Equal.B18Actual.NineEqualOriginal.boundary T whole r):=by
  let few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  let e : Fin 9≃Fin P.size:=(Equiv.addLeft (T.base.cast hk)).trans (finCongr hk.symm)
  have sums : (∑i : Fin 9,Fans.Four.B18Actual.FourFanGain.received M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) few)=
      ∑s,Fans.Four.B18Actual.FourFanGain.received M P whole s few:= by
    have hsh (i : Fin 9) : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val = e i := by simp [e, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell, Classification.TwoFanTours.index]
    simp_rw [hsh]
    exact e.sum_comp (fun s => Fans.Four.B18Actual.FourFanGain.received M P whole s few)
  simp_rw [compared T whole hb few]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum,
    DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.total T whole hb few,one_turn T whole hb few,total_angles T whole,sums]
  have low:=Fans.Four.B18Actual.FourFanGain.inner M P whole hb few
  have flux:=Classification.B17Profile.SeventeenProfile.flux M P whole
  dsimp only at flux
  rw [whole] at flux
  have area:=Equal.B18Actual.NineEqualOriginal.original_area T whole hm hb few
  dsimp only [Equal.B18Actual.NineEqualOriginal.areas,Dual.B18Actual.NineDual.rimBill] at area
  simp only [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveFaces.boundary_sum T whole hm hb few] at area
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveFaces.boundary_sum T whole hm hb few] at low ⊢
  norm_num only [Nat.cast_ofNat]
  linarith only [low,flux,area]

theorem three (i : Fin 9) (few : ears D≤1) (count : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=3)
    (plain : ∀j,jump M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j=1): 0.297≤credit T whole i:=by
  let s:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val
  have hsh : s = Classification.TwoFanTours.index hk T.base i := by simp [s, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell]
  have count' : Planar.B18Actual.RunGeometry.steps M P whole s = 3 := by rwa [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word, ← hsh] at count
  have h:=Fans.Three.B18Actual.ThreeFanGain.originalAt M P whole s Fans.Three.B18Actual.ThreeFanDecision.highRate (by norm_num [Fans.Three.B18Actual.ThreeFanDecision.highRate]) (by norm_num [Fans.Three.B18Actual.ThreeFanDecision.highRate])
    Fans.Three.B18Actual.ThreeFanRaised.certificate few count' plain
  dsimp only [Fans.Three.B18Actual.ThreeFanDecision.highRate] at h
  unfold credit amount
  rw [count]
  norm_num only [Nat.cast_ofNat,Rat.cast_ofScientific] at h ⊢
  dsimp only [walks,receiver,s] at *
  linarith only [h]

theorem four (i : Fin 9) (few : ears D≤1) (count : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=4) :
    1.484≤credit T whole i ∧ 2.575≤credit T whole i+0.45*receiver T whole i:=by
  let s:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val
  have hsh : s = Classification.TwoFanTours.index hk T.base i := by simp [s, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell]
  have count' : Planar.B18Actual.RunGeometry.steps M P whole s = 4 := by rwa [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word, ← hsh] at count
  have a:=Fans.Four.B18Actual.FourFanWalk.originalAt M P whole s Fans.Four.B18Actual.FourFanPrice.raised Fans.Four.B18Actual.FourFanPrice.raised_valid few count'
  have b:=Fans.Four.B18Actual.FourFanWalk.originalAt M P whole s Fans.Four.B18Actual.FourFanPrice.marked Fans.Four.B18Actual.FourFanPrice.marked_valid few count'
  dsimp only [Fans.Four.B18Actual.FourFanPrice.raised,Fans.Four.B18Actual.FourFanPrice.marked] at a b
  unfold credit amount
  rw [count]
  norm_num only [Nat.cast_ofNat,Rat.cast_ofScientific] at a b ⊢
  dsimp only [walks,receiver,s] at *
  constructor <;> linarith only [a,b]

theorem ordinary (i : Fin 9) (few : ears D≤1) (plain : ∀j,jump M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j=1) :
    0≤credit T whole i:=by
  let s:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val
  let w:=width M P whole s
  have offset (k : ℕ) (ok : k≤w) : Planar.B18Actual.RunGeometry.offset M P whole s k=k:=by
    induction k with
    | zero=>simp [Planar.B18Actual.RunGeometry.offset]
    | succ k ih=>
      let j : Fin w:=⟨k,by omega⟩
      rw [Planar.B18Actual.RunGeometry.next_offset M P whole s j,ih (by omega),plain j]
  have hsh : s = Classification.TwoFanTours.index hk T.base i := by simp [s, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell]
  have size : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=w:=by rw [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word, ← hsh]; exact offset w le_rfl
  have atFace (j : Fin w) :
      8.1*edgeTurn D (path D (Planar.B18Actual.RunGeometry.first M P s) j.val)-1.829≤
      cross (loc M P whole s j.val) (loc M P whole s (j.val+1))/(2*upperRadius^2)-
      areaAt M P whole s j.val-0.55*theta M P whole s j.val:=by
    let f:=atom M P whole s j
    let L:=left M P whole s j
    let R:=right M P whole s j
    obtain ⟨one,last,act⟩|⟨two,_,_⟩:=jump_shape M P whole few s j
    · have start : L=path D (Planar.B18Actual.RunGeometry.first M P s) j.val:=by
        rw [←offset _ j.isLt.le];exact Planar.B18Actual.RunGeometry.serial_at M P whole few s j.val j.isLt.le
      have inc:=atom_incidence M P whole s j
      have sf : P.vertex s∈f.val:=by rw [show f.val=_ from inc.1];simp
      have inner : P.vertex s∈Q D:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem s)).1
      have inter : f.val∩Q D={P.vertex s}:=by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨sf,inner⟩))
        rw [show (f.val∩Q D).card=1 from (Finset.mem_filter.mp inc.2.1).2,Finset.card_singleton]
      have bound:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineOrdinary.positive_face D L (act.symm ▸ inc.2.1)
      have angle : sector D (Q D) f=angleAt (P.vertex s) f:=by rw [sector_on,inter,Finset.sum_singleton]
      rw [act,angle] at bound
      have A : idx M P whole s j.val=L:=idx_at M P whole s j.isLt.le
      have E : idx M P whole s (j.val+1)=R:=idx_at M P whole s j.isLt
      rw [←start]
      have hj : j.val < width M P whole s := j.isLt
      simp only [loc,A,E,areaAt,theta,dite_eq_left hj]
      rw [show R = N D L from last]
      dsimp only [edgeCross, O, N, f] at bound ⊢
      linarith only [bound]
    · have one:=plain j; dsimp only [s] at two; omega
  have sums:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>atFace j)
  unfold credit walks amount receiver totalAngle
  rw [size]
  simp only [←Fin.sum_univ_eq_sum_range] at *
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sums ⊢
  linarith only [sums]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveOuter
