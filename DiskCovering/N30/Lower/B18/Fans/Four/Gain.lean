module

public import DiskCovering.N30.Lower.B18.Fans.Four.Ledger

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanGain
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry B15.PositiveCells.ShellFan K9.Shell.B18Actual.NineAnnulus DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanWalk DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanLedger
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=interiorSites M.diagram.center) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => width M P whole s

def bonus : ℝ:=2*1.5968-2.63
def award (few : ears D≤1) (k : ℕ) : ℝ:=if h:k<w then
  credit D (mixed_span M P whole few) (entry M P whole ⟨s,⟨k,h⟩⟩)+
  (if jump M P whole s ⟨k,h⟩=2 then bonus else 0) else 0
def walkValue (k : ℕ) : ℝ:=1.5968*(k:ℝ)-7.59*∑j∈Finset.range k,edgeTurn D (path D (Planar.B18Actual.RunGeometry.first M P s) j)
def cumulative (few : ears D≤1) (k : ℕ):=∑j∈Finset.range k,award M P whole s few j
def received (few : ears D≤1) := cumulative M P whole s few w

theorem port {k : ℕ} (hk : k<w) (hb : M.diagram.B=18) (few : ears D≤1) :
    award M P whole s few k =
    cross (loc M P whole s k) (loc M P whole s (k+1))/(2*upperRadius^2)-
      areaAt M P whole s k-theta M P whole s k/2 +
      (walkValue M P s (Planar.B18Actual.RunGeometry.offset M P whole s (k+1))-walkValue M P s (Planar.B18Actual.RunGeometry.offset M P whole s k)):=by
  let j : Fin w:=⟨k,hk⟩
  let f:=entry M P whole ⟨s,j⟩
  let L:=left M P whole s j
  let R:=right M P whole s j
  let off:=Planar.B18Actual.RunGeometry.offset M P whole s k
  let p:=Planar.B18Actual.RunGeometry.first M P s
  have A : L=path D p off:=Planar.B18Actual.RunGeometry.serial_at M P whole few s k hk.le
  have E : idx M P whole s k=L:=idx_at M P whole s hk.le
  have F : idx M P whole s (k+1)=R:=idx_at M P whole s hk
  have step:=Planar.B18Actual.RunGeometry.next_offset M P whole s j
  change Planar.B18Actual.RunGeometry.offset M P whole s (k+1)=off+jump M P whole s j at step
  have inc:=atom_incidence M P whole s j
  have sf : P.vertex s∈f.val.val:=by rw [show f.val.val=_ from inc.1];simp
  have inside : P.vertex s∈Q D:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem s)).1
  have inter : f.val.val∩Q D={P.vertex s}:=by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨sf,inside⟩))
    rw [show (f.val.val∩Q D).card=1 from (Finset.mem_filter.mp inc.2.1).2,Finset.card_singleton]
  have ang : sector D (Q D) f.val=angleAt (P.vertex s) f.val:=by rw [sector_on,inter,Finset.sum_singleton]
  have next (v : ℕ) : walkValue M P s (v+1)=walkValue M P s v+1.5968-7.59*edgeTurn D (path D p v):=by
    simp only [walkValue,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one,p]; ring
  rw [step]
  simp only [award,areaAt,theta,dite_eq_left hk,loc,E,F]
  rcases jump_shape M P whole few s j with ⟨one,last,act⟩|⟨two,last,ear⟩
  · change credit D _ f+(if jump M P whole s j=2 then bonus else 0)=_
    rw [ordinary_credit D _ f act,one,ite_eq_right (by decide : ¬ (1:ℕ)=2),add_zero,next]
    change R=N D L at last
    rw [←A,last]
    dsimp only [ordinaryBill,balance,edgeCross]
    rw [ang]
    ring
  · change credit D _ f+(if jump M P whole s j=2 then bonus else 0)=_
    rw [cut_credit D _ hb f ear,two,ite_eq_left rfl,show off+2=(off+1)+1 by omega,next,next,path_step,←A]
    change R=N D (N D L) at last
    rw [last]
    have actual:=Classification.B17Profile.Outer.SeventeenProfile.ear_identity D ear
    let U:=2*upperRadius^2
    have units : U≠0:=by norm_num [U,upperRadius,upperRadiusQ]
    have exactArea : area (face D L) upperRadius=(edgeCross D L+edgeCross D (N D L)-
      cross (M.diagram.center (O D L)) (M.diagram.center (O D (N D (N D L)))))/U:=by
      apply (eq_div_iff units).mpr
      dsimp only [U,edgeCross,O,N] at *
      linarith only [actual]
    dsimp only [balance,ordinaryBill,earBill,bonus]
    rw [ang,exactArea]
    dsimp only [U]
    ring

theorem accum (hb : M.diagram.B=18) (few : ears D≤1) (k : ℕ) (fit : k≤w) :
    cumulative M P whole s few k=
    (∑j∈Finset.range k,(cross (loc M P whole s j) (loc M P whole s (j+1))/(2*upperRadius^2)-areaAt M P whole s j))-
    totalAngle M P whole s k/2+walkValue M P s (Planar.B18Actual.RunGeometry.offset M P whole s k):=by
  induction k with
  | zero=>simp [cumulative,totalAngle,walkValue,Planar.B18Actual.RunGeometry.offset]
  | succ k ih=>
    rw [cumulative,Finset.sum_range_succ]
    change cumulative M P whole s few k+_=_
    rw [ih (by omega),port M P whole s (by omega : k<w) hb few]
    simp only [totalAngle,Finset.sum_range_succ]
    ring

theorem four (hb : M.diagram.B=18) (few : ears D≤1) (ht : Planar.B18Actual.RunGeometry.steps M P whole s=4) :
    1.2462≤received M P whole s few:=by
  rw [received,accum M P whole s hb few _ le_rfl]
  change _≤_ - _/2 +walkValue M P s (Planar.B18Actual.RunGeometry.steps M P whole s)
  rw [ht,walkValue]
  have geom:=DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanWalk.original M P whole s few ht
  norm_num only [Nat.cast_ofNat]
  linarith only [geom]

theorem outside {few : ears D≤1} :
    (∑ j : Fin w, if jump M P whole s j=2 then bonus else 0) ≤ received M P whole s few:=by
  rw [received,cumulative,←Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum (fun j _=>by
    change _≤award M P whole s few j.val
    rw [award,dite_eq_left j.isLt]
    linarith only [nonnegative D (mixed_span M P whole few) (entry M P whole ⟨s,j⟩)])

theorem positive (few : ears D≤1) : 0≤received M P whole s few:=
  (Finset.sum_nonneg (fun _ _=>by split <;> norm_num [bonus])).trans (outside M P whole s)

theorem joint (few : ears D≤1) :
    (∑s,received M P whole s few)=(∑s,shellCredit M P whole few s)+(ears D:ℝ)*bonus:=by
  have each (t : Fin P.size) : received M P whole t few=shellCredit M P whole few t+
      ∑j : Fin (width M P whole t),(if (⟨t,j⟩:Port M P whole)∈Planar.B18Actual.RunGeometry.marked M P whole then bonus else 0):=by
    rw [received,cumulative,←Fin.sum_univ_eq_sum_range,shellCredit,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [award,j.isLt,Planar.B18Actual.RunGeometry.marked]
  simp_rw [each]
  rw [Finset.sum_add_distrib]
  have hsig : (∑ x, ∑ j, if (⟨x, j⟩ : Port M P whole) ∈ Planar.B18Actual.RunGeometry.marked M P whole then bonus else 0) =
      ∑ p : Port M P whole, if p ∈ Planar.B18Actual.RunGeometry.marked M P whole then bonus else 0 :=
    (Fintype.sum_sigma (fun p : Port M P whole => if p ∈ Planar.B18Actual.RunGeometry.marked M P whole then bonus else 0)).symm
  rw [hsig]
  simp only [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Planar.B18Actual.RunGeometry.ear_count M P whole few]

theorem inner (hb : M.diagram.B=18) (few : ears D≤1) :
    (7.59+1/2)*(2*Real.pi)-18*1.5968+(∑s,received M P whole s few)≤
      (∑f∈layer D (Q D) 3,area f upperRadius)+
      ∑f∈layer D (Q D) 2,(area f upperRadius-(1/2)*sector D (Finset.univ\Q D) f):=by
  rw [joint M P whole few]
  dsimp only [bonus]
  linarith only [DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanLedger.inner M P whole hb few]

end
end DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanGain
