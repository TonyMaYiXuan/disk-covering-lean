module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchExit
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources

meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPlacement
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchExit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRestoredData
open DiskCovering.Geometry.Basic (length)
open K9.LeafNineWords K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPlacement DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchSets
open K9.LeafNineBand K9.LeafNineRoles K9.LeafNineWalk DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open K9.LeafNineCoreChart K9.LeafNineRingExit

abbrev tail (i : Fin 17) := tails.getD i.val default

def finite (s : Source) : Bool :=
  decide (s.witnessStart=47 ∧ 47+s.faces.length≤88 ∧ (s.faces.map (vertices id)).Nodup) &&
    s.faces.all (fun t=>(slots t).all (fun v=>decide (17≤v ∧ v<47)))

private theorem complete : ∀i : Fin 17,(DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources.permitted i.val).all finite=true:=by native_decide
theorem bounds {i : Fin 17} {s : Source} (hit : s∈DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources.permitted i.val) :
    s.witnessStart=47 ∧ 47+s.faces.length≤88 ∧ (s.faces.map (vertices id)).Nodup ∧
      ∀t∈s.faces,∀v∈slots t,17≤v ∧ v<47:=by
  have success:=List.all_eq_true.mp (complete i) s hit
  simpa only [finite,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,and_assoc] using success

theorem outer_bounded (i : Fin 17) {marks : List ℕ}
    (hm : marks∈choose (tail i).fans.length ((List.range 9).map (1+·))) :
    ∀t∈DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords.outside (tail i) marks,∀v∈slots t,17≤v ∧ v<45:=by
  have checked : ∀j : Fin 17,(choose (tail j).fans.length ((List.range 9).map (1+·))).all (fun ms=>
       (DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords.outside (tail j) ms).all (fun t=>(slots t).all (fun v=>decide (17≤v ∧ v<45))))=true:=by native_decide
  intro t tm v vm
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (checked i) _ hm) _ tm) _ vm)

private theorem exterior_range : ∀(k : Fin 4) (b : Bool) (v : Fin 28),
    17≤exteriorName k b (17+v.val) ∧ exteriorName k b (17+v.val)<45 :=by decide
private theorem exterior_distinct : ∀(k : Fin 4) (b : Bool),Function.Injective (fun v : Fin 28=>exteriorName k b (17+v.val)):=by decide

theorem maps_to {k : Fin 4} {b : Bool} {v : ℕ} (range : v∈Set.Ico 17 45) :
    exteriorName k b v∈Set.Ico 17 45:=by
  obtain ⟨lo,hi⟩:=range
  have e : 17+(v-17)=v:=by omega
  simpa only [Set.mem_Ico,e] using exterior_range k b ⟨v-17,by omega⟩

theorem permutation (k : Fin 4) (b : Bool) : Set.InjOn (exteriorName k b) (Set.Ico 17 45):=by
  intro u ur v vr eq
  obtain ⟨ul,uh⟩:=ur;obtain ⟨vl,vh⟩:=vr
  have e : 17+(u-17)=u:=by omega
  have h : 17+(v-17)=v:=by omega
  have same:=exterior_distinct k b (a₁:=⟨u-17,by omega⟩) (a₂:=⟨v-17,by omega⟩)
    (by simpa only [e,h] using eq)
  have val:=congrArg Fin.val same
  dsimp only at val;omega

noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} {A : Leaf M p x} (Q : Installation M P A)

theorem restored (paid : K9.LeafNinePatterns.taxed Q.pattern=true) :
    ∃j : Fin 17,(markSlots Q.picks)∈choose (tail j).fans.length ((List.range 9).map (1+·)) ∧
      DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources.fits (tail j) (markSlots Q.picks)=true ∧
      ∀t∈DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords.outside (tail j) (markSlots Q.picks),∃u∈rawExterior 10 [Q.roles.l,Q.roles.q,Q.roles.r]
         Q.band.leafMask (DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenNumbering.word M P Q.roles Q.i Q.band),
         cyclic (image (exteriorName Q.k Q.back) Q.back t) u:=by
  have h:=Q.chosen.restored
  simp only [tailChecks,paid,ite_true,List.any_eq_true,List.all_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨j,_,⟨_,_,marks,fit⟩,cells⟩:=h
  exact ⟨j,marks,fit,by simpa only [Q.kind,Q.mark] using cells⟩

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRestoredData
