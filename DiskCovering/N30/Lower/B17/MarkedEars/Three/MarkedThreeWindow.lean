module

public import DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareTen
public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles
meta import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles
meta import DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareTen

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeWindow
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Rings.RingMesh Caps.MarkedCapMarket Bare.MarkedBareBox DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart
open scoped BigOperators
variable {k : Nat} [NeZero k]

def normalized (v : List Nat) : Bool:=
  let w:=digits (k:=k) v
  v.contains 3 && (v.getD 0 0==3 || (v.getD 0 0==2 && canonical w))

def words (k : Nat) [NeZero k] := (Unmarked.Three.ZeroThreeWords.allDigits k 17).filter (normalized (k:=k))
def possible (k : Nat) (v : List Nat) := Unmarked.ZeroAngles.possible ((blank v).mesh k).edges
def remaining (k : Nat) [NeZero k] := (words k).filter (possible k)

theorem recognize (w : Code k) (tag:w.ear=some (0,0)) (total:(∑i,advance w i)=17)
    (wide:∃i,advance w i=3) (first:2≤advance w 0) (half:advance w 0=2→canonical w=true) :
    spelling w∈words k:=by
  let v:=spelling w
  have ds:∀d∈v,d≤3:=by intro d m;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp m;have bound:=(w.step i).isLt;change (w.step i).val≤3;omega
  have mem:v∈Unmarked.Three.ZeroThreeWords.allDigits k 17:=by
    simpa only [v,spelling,List.sum_ofFn,List.length_ofFn,total] using Unmarked.Three.ZeroThreeWords.digits_cover v ds
  obtain ⟨i,atI⟩:=wide
  have three:3∈spelling w:=List.mem_ofFn.mpr ⟨i,atI⟩
  have head:(spelling w)[0]?.getD 0=advance w 0:=by simp [spelling,NeZero.pos k]
  refine List.mem_filter.mpr ⟨mem,?_⟩
  have lim:advance w 0<4:=(w.step 0).isLt
  simp [normalized,decode_spelling tag]
  rcases (show advance w 0=2 ∨ advance w 0=3 by omega) with a|a
  · exact ⟨three,Or.inr ⟨head.trans a,half a⟩⟩
  · exact ⟨three,Or.inl (head.trans a)⟩

noncomputable section
open scoped BigOperators
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=k) (hm:M.diagram.m=30) (hb:M.diagram.B=17)
variable (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb in
theorem oriented (ear:ears D=1) (has : ∃j,B18.Planar.B18Actual.RunGeometry.steps M P whole j=3) :
    ∃q : Motion k,∃w : Code k,Synchronized M P hk q whole w ∧ w.ear=some (0,0) ∧ spelling w∈words k:=by
  obtain ⟨p,w,tag,sync,_,_⟩:=Ears.EarOrigin.physical M P hk hm hb whole ear
  obtain ⟨j,high⟩:=has
  let j':=(rimOrder hk p).symm j
  have eq:receiver hk p j'=j:=by rw [←order_apply];exact (rimOrder hk p).apply_symm_apply j
  have atJ:advance w j'=3:=by rw [sync.steps,eq];exact high
  have first:2≤advance w 0:=by have h:=(sync.location 0 0 tag).1;simp only [Fin.val_zero,zero_add] at h;omega
  by_cases desired:advance w 0=2 ∧ canonical w=false
  · let u:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.reflect w
    have R:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.original M P hk hm hb whole ear p w tag sync desired.1
    have two:advance u 0=2:=by simpa [u,DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.reflect,advance] using desired.1
    have high':advance u (-j')=3:=by simpa [u,DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.reflect,advance] using atJ
    have invol:spelling (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.reflect u)=spelling w:=by
      apply congrArg List.ofFn
      funext i;simp only [u,DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.reflect,advance,neg_neg]
    have rev:spelling u≤spelling w:=le_of_lt (lt_of_not_ge (of_decide_eq_false desired.2))
    refine ⟨_,u,R.1,rfl,recognize u rfl R.1.total ⟨_,high'⟩ two.ge ?_⟩
    intro _; exact decide_eq_true (invol.symm ▸ rev)
  · refine ⟨p,w,sync,tag,recognize w tag sync.total ⟨_,atJ⟩ first ?_⟩
    intro two;cases h:canonical w with
    | true=>rfl
    | false=>exact False.elim (desired ⟨two,h⟩)

theorem necessary (q : Motion k) (v : List Nat) (net : Mesh M P hk hb q (blank v).word)
    (geom : genuine (k:=k) (blank v)) : possible k v=true:=by
  have no:trueTip M P hk hb q (blank v):=by simp [trueTip,blank,MarkedEarRows.Price.tipFaces]
  exact Unmarked.ZeroAngles.necessary D hb (chart M P hk hb q (blank v) net geom no) (Leaves.K9.LeafNineArea.original_radius M)

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem original_mesh (k : Nat) [NeZero k] (sz:k=10 ∨ k=11) :
    (words k).all (fun v=>decide (genuine (k:=k) (blank v)))=true:=by
  rcases sz with rfl|rfl
  · have hnz : ‹NeZero 10› = NeZero.mk (by decide) := Subsingleton.elim _ _
    rw [hnz]; clear hnz; native_decide
  · have hnz : ‹NeZero 11› = NeZero.mk (by decide) := Subsingleton.elim _ _
    rw [hnz]; clear hnz; native_decide

include hm hb in
theorem physical (sz:k=10 ∨ k=11) (ear:ears D=1) (has : ∃j,B18.Planar.B18Actual.RunGeometry.steps M P whole j=3) :
    ∃q : Motion k,∃w : Code k,Synchronized M P hk q whole w ∧ w.ear=some (0,0) ∧ spelling w∈remaining k:=by
  obtain ⟨q,w,sync,tag,inWords⟩:=oriented M P hk hm hb whole ear has
  have valid:=of_decide_eq_true (List.all_eq_true.mp (original_mesh k sz) _ inWords)
  have mesh:=Rings.RingMesh.mesh M P hk hb q whole sync ear.le
  have eq:(blank (spelling w)).word=w:=decode_spelling tag
  have yes:=necessary M P hk hb q _ (eq.symm ▸ mesh) valid
  exact ⟨_,w,sync,tag,List.mem_filter.mpr ⟨inWords,yes⟩⟩

end
end DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeWindow
