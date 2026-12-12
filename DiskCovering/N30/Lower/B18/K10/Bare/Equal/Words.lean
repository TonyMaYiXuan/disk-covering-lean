module

public import DiskCovering.N30.Lower.B18.K10.Bare.Area.Exit
public import DiskCovering.N30.Lower.B18.K10.Bare.Curves.Original
meta import DiskCovering.N30.Lower.B18.K10.Bare.Area.Exit
meta import DiskCovering.N30.Lower.B18.K10.Bare.Curves.Original

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Equal.B18Actual.TenBareEqualWords
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

/-- The ports and every receiver width are expressed in the original shell order. -/
def selected (s : Fin 10) (w : List Nat) : Bool :=
  let t:=s+5
  let z:=w.count 0
  let k:=w.count 3
  let l:=w.getD s.val 0
  let h:=w.getD t.val 0
  decide (w.length=10 ∧ w.sum=18 ∧ (∀i : Fin 10,i≠s → i≠t → 0<w.getD i.val 0) ∧
    z≤1 ∧ 1≤k ∧ k≤2+z ∧ (l=3 ∨ h=3 → k≤2) ∧ (l≠3 ∨ h≠3))

def cleared (s : Fin 10) (w : List Nat) :=
  !selected s w || Curves.B18Actual.TenBareCurveOriginal.detects s ⟨w,none⟩ || Area.B18Actual.TenBareArea.detects s ⟨w,none⟩

def explore (accept : List Nat→Bool) : Nat→Nat→List Nat→Bool
  | 0,k,p=>if k=0 then accept p else true
  | n+1,k,p=>if k>3*(n+1) then true else
    (List.range (min 3 k+1)).all (fun j=>explore accept n (k-j) (p++[j]))

private theorem sum_bound (w : List Nat) (cap : ∀d∈w,d≤3) : w.sum≤3*w.length:=by
  induction w with
  | nil=>simp
  | cons j tail ih=>
    have head:=cap j (by simp)
    have rest:=ih (fun d h=>cap d (List.mem_cons_of_mem _ h))
    simp only [List.sum_cons,List.length_cons]
    omega

theorem covers (accept : List Nat→Bool) (p rest : List Nat)
    (small : ∀d∈rest,d≤3) (ok : explore accept rest.length rest.sum p=true) : accept (p++rest)=true:=by
  induction rest generalizing p with
  | nil=>simpa [explore] using ok
  | cons j rest ih=>
    have h:=small j (by simp)
    have k:j<min 3 (j+rest.sum)+1:=by omega
    have room:=sum_bound rest (fun d m=>small d (List.mem_cons_of_mem _ m))
    have all:=List.all_eq_true.mp (show (List.range (min 3 (j+rest.sum)+1)).all
      (fun i=>explore accept rest.length (j+rest.sum-i) (p++[i]))=true by
        simpa [explore,show ¬j+rest.sum>3*(rest.length+1) by omega] using ok) j (List.mem_range.mpr k)
    have intake:explore accept rest.length rest.sum (p++[j])=true:=by simpa using all
    simpa [List.append_assoc] using
      ih (p++[j]) (fun v mem=>small v (List.mem_cons_of_mem _ mem)) intake

set_option maxRecDepth 150000 in
private theorem all_roots (s : Fin 10) : explore (cleared s) 10 18 []=true:=by
  revert s; native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

/-- A zero-ear equal fan in the enumerated range cannot belong to the original disk. -/
theorem excluded (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hm : M.diagram.m=30) (hb : M.diagram.B=18) (a : T.a=4) (b : T.b=4)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b)
    (center : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (none : T.tag=Option.none)
    (w : List Nat) (source : w=(Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps)
    (small : ∀d∈w,d≤3) (shape : selected c.left w=true) : False:=by
  have fits:=of_decide_eq_true shape
  have len:w.length=10:=fits.1
  have sum:w.sum=18:=fits.2.1
  have checked:=covers (cleared c.left) [] w small (by rw [len,sum];exact all_roots c.left)
  have area:=Area.B18Actual.TenBareArea.original M T hm hb a b c on center
  have curve:=Curves.B18Actual.TenBareCurveOriginal.physical M T hm hb a b c on center
  have exactRing : Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag=⟨w,Option.none⟩:=by
    subst w
    simp [Planar.B18Actual.MeasuredRing.measured,none]
  rw [exactRing] at curve area
  simp [cleared,shape,curve,area] at checked

end
end DiskCovering.N30.Lower.B18.K10.Bare.Equal.B18Actual.TenBareEqualWords
