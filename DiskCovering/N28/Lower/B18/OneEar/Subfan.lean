module

public import DiskCovering.N28.Lower.B18.OneEar.SmallFan
public import DiskCovering.N28.Lower.Classification.EarFanLedger

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Subfan
open Root (upperRadius)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier B16.OwnerCaps.RadialChain Classification.EarFanLedger
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

/-- Both endpoints belong to the original shell link. Exactly four original
owner steps lie between them. The omitted owner cannot be an endpoint. -/
structure Window (i : Fin A.rim.size) where
  first : Fin (A.advance i+1)
  last : Fin (A.advance i+1)
  ordered : first.val≤last.val
  span : T.ownerPrefix i last.val=T.ownerPrefix i first.val+4

theorem choose (i : Fin A.rim.size) (long : 4≤T.advances i) : Nonempty (Window T i) :=by
  by_cases cut : i=T.cut.1
  · subst i
    let c:=T.cut.2.val
    have upper : c<A.advance T.cut.1:=T.cut.2.isLt
    have n : 3≤A.advance T.cut.1:=by simpa [Classification.OuterEar.Reading.advances] using long
    by_cases small : c<3
    · refine ⟨⟨0,⟨3,by omega⟩,by change 0 ≤ (3 : Nat); decide,?_⟩⟩
      change 3+(if T.cut.1=T.cut.1 ∧ c<3 then 1 else 0)=0+(if T.cut.1=T.cut.1 ∧ c<0 then 1 else 0)+4
      simp [small]
    by_cases right : c=3
    · refine ⟨⟨⟨1,by omega⟩,⟨4,by omega⟩,by change 1 ≤ (4 : Nat); decide,?_⟩⟩
      simp [Classification.OuterEar.Reading.ownerPrefix,show T.cut.2.val=3 from right]
    · refine ⟨⟨0,⟨4,by omega⟩,by change 0 ≤ (4 : Nat); decide,?_⟩⟩
      simp [Classification.OuterEar.Reading.ownerPrefix,show ¬T.cut.2.val<4 by change ¬c<4; omega]
  · have n : 4≤A.advance i:=by simpa [Classification.OuterEar.Reading.advances,cut] using long
    exact ⟨⟨0,⟨4,by omega⟩,by change 0 ≤ (4 : Nat); decide,by simp [Classification.OuterEar.Reading.ownerPrefix,cut]⟩⟩

variable {i : Fin A.rim.size}
def start (W : Window T i) := A.ownerAt Q i W.first

theorem original_end (W : Window T i) : A.ownerAt Q i W.last=visit (start T W) 4 :=by
  rw [T.owner_at,W.span,Nat.add_comm _ 4,Function.iterate_add_apply]
  exact congrArg (C.next^[4]) (T.owner_at i W.first).symm

theorem rods (W : Window T i) (hn : NormalizedCover d upperRadius) :
    sqDist (node (start T W) 0) (point (d (A.rim.vertex i)))≤4 ∧
    sqDist (node (start T W) 4) (point (d (A.rim.vertex i)))≤4 :=by
  exact ⟨close A hn Q i W.first,by simpa only [node,←original_end T W] using close A hn Q i W.last⟩

/-- The two prefix sums are subtracted on the same shell link. An original
OOO contributes precisely if it is between the two retained endpoints. -/
theorem area (W : Window T i) :
    (∑ t∈Finset.range 4,triangles (start T W) (point (d (A.rim.vertex i))) t)=
      (∑ t∈Finset.range (W.last.val-W.first.val),middle A i (W.first.val+t))+
        if i=T.cut.1 ∧ W.first.val≤T.cut.2.val ∧ T.cut.2.val<W.last.val then value E.val else 0 :=by
  let b:=base A i
  let s:=point (d (A.rim.vertex i))
  let p:=T.ownerPrefix i W.first.val
  have left:=prefix_polygon A T i W.first.val (by omega)
  have right:=prefix_polygon A T i W.last.val (by omega)
  rw [W.span,Finset.sum_range_add] at right
  have last : W.last.val=W.first.val+(W.last.val-W.first.val):=by have:=W.ordered; omega
  conv_rhs at right => lhs; rw [last,Finset.sum_range_add]
  have move (n) : node b (p+n)=node (start T W) n :=by
    unfold node visit start
    rw [Nat.add_comm p n,Function.iterate_add_apply,T.owner_at]
    rfl
  have same (n) : triangles b s (p+n)=triangles (start T W) s n :=by
    simp only [triangles,move,Nat.add_assoc]
  change _+(∑ n∈Finset.range 4,triangles b s (p+n))=_ at right
  simp_rw [same] at right
  change (∑ n∈Finset.range 4,triangles (start T W) s n)=_
  split_ifs at left right ⊢ <;> first | linarith only [left,right] | exfalso; have:=W.ordered; omega

/-- The endpoints and angle are obtained from the same oriented original
owner cycle and two genuine rods with their common shell endpoint. -/
theorem angle (W : Window T i) (hn : NormalizedCover d upperRadius) :
    0≤turn (start T W) 4 ∧ turn (start T W) 4≤5/4 :=by
  obtain ⟨l,r⟩:=rods T W hn
  exact ⟨Finset.sum_nonneg (fun j _=>(gap hn _).1),short hn _ (by decide : 4≤6) (A.rim.vertex i) l r⟩

end
end DiskCovering.N28.Lower.B18.OneEar.Subfan
