module

public import DiskCovering.N29.Lower.Residual.Nine.ShellFlux
public import DiskCovering.N29.Lower.Residual.Twelve.PatchRadial
public import DiskCovering.N29.Lower.Residual.Twelve.AreaBudget
public import DiskCovering.N29.Lower.Residual.Twelve.Chord
public import DiskCovering.N29.Lower.B15.K9

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open Nine.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.Patches (flux9 flux_relabel)
open DiskCovering.N29.Lower.Residual.Receiver (shell)
open Bridge.Receiver.BridgeLeaf (rim17)
open Geometry.Basic (cross)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

private theorem unique_support (K : CanonicalAnnulus Y) (single : ∀ i,K.w i≤2) :
    Function.Injective Y.frame.support := by
  intro x y eq
  by_contra ne
  let i := inverse K.action (Y.frame.support x)
  have sub : ({x,y} : Finset S)⊆selected (relabel K.action Y.frame) i := by
    intro k hk
    rcases Finset.mem_insert.mp hk with e|e
    · subst k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · have e' := Finset.mem_singleton.mp e
      subst k;simp [selected,relabel,i,eq]
  have card := Finset.card_le_card sub
  have two : 2≤(selected (relabel K.action Y.frame) i).card := by simpa [ne] using card
  have cost := single i
  change 1+(selected (relabel K.action Y.frame) i).card≤2 at cost
  omega

private theorem unoriented (K : CanonicalAnnulus Y) :
    |shellPoly K|=|flux9 (fun i => d (patchSite P hs i))| := by
  let f := K.read.flip
  let a := K.read.origin
  let h := Equiv.ofBijective (siteTurn a f) ((by decide : ∀ a f,Function.Bijective (siteTurn a f)) a f)
  have step : ∀ i,closeStep (h i) (h (i+1)) :=
    (by decide : ∀ a f i,closeStep (siteTurn a f i) (siteTurn a f (i+1))) a f
  let p := fun i => d (patchSite P hs i)
  have orient (u v : Point) (b : Bool) :
      flow (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b u) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b v)=(if b then -1 else 1:ℝ)*flow u v := by
    cases b <;> dsimp [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Geometry.Circle.mirror,DiskCovering.N29.Lower.Residual.Receiver.mirror,flow,cross] <;> ring
  have ein : shellPoly K=(if K.action.1 then -1 else 1:ℝ)*flux9 (p∘h) := by
    unfold shellPoly;simp only [realSite,orient,←Finset.mul_sum];rfl
  rw [ein,abs_mul,show |(if K.action.1 then -1 else 1:ℝ)|=1 by cases K.action.1 <;> norm_num,one_mul]
  exact flux_relabel h step p

/-- All nine supports are original, distinct owners. The angular nine-cycle and the
canonical residual patch may reverse orientation, but have the same unsigned area. -/
theorem physical_floor (K : CanonicalAnnulus Y) (single : ∀ i,K.w i≤2)
    (nonneg : 0≤shellPoly K) (aut : Autonomous d mark r A.labels Q) (M : CappedMinimum 29 n r d)
    (win : CountWindow d r) (cap : r≤(Root.cap:ℝ)) (full : Q=Finset.univ \ positiveOwners d)
    (attach : n<(positiveOwners d).card+Q.card+4) : (66/5:ℝ)*r^2≤shellPoly K := by
  have size : (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) A.labels.1).card=9 := by
    change (ownerShell Q (positiveOwners d) (diskEdges A.labels.1)).card=9
    rw [←P.vertex_set,Finset.card_image_of_injective _ P.vertices.injective,Finset.card_univ,Fintype.card_fin,hs]
  obtain ⟨v,o,a,L,G,_,forward,_⟩ := original_nine_positive aut cap attach (by omega) size
    (fun _ _ _ => True) (by intros;trivial)
  obtain ⟨h,labels,rows⟩ := align_cycle_owners Y full v o L
  have step (i) : closeStep (h i) (h (i+1)) := by
    obtain ⟨j,eq,_⟩ := rows i
    exact (by decide : ∀ x y j : S,({x,y}:Finset S)={j,j+1} → closeStep x y) _ _ j eq
  have inj : Function.Injective o := by
    intro i j eq
    obtain ⟨x,li,oi⟩ := rows i
    obtain ⟨y,lj,oj⟩ := rows j
    have xy := unique_support K single ((rim17 A hb).1 (oi.symm.trans (eq.trans oj)))
    have edge : ({i,i+1}:Finset S)={j,j+1} := by
      apply Finset.image_injective h.injective
      simp only [Finset.image_insert,Finset.image_singleton]
      exact li.trans (xy.symm ▸ lj.symm)
    exact (by decide : Function.Injective (fun k : S => ({k,k+1}:Finset S))) edge
  have price := DiskCovering.N29.Lower.Residual.Twelve.Classification.SharpShell.nine_singletons (D:=A) M win cap hb L G forward inj
  let p := fun i => d (patchSite P hs i)
  have same : (fun i => d (v i))=p∘h := funext (fun i => congrArg d (labels i))
  have sizeFlux : |flux9 (fun i => d (v i))|=shellPoly K := by
    rw [same,flux_relabel h step,←unoriented K,abs_of_nonneg nonneg]
  by_contra! fail
  have bound : (∑ i,cross (d (v i)) (d (v (finRotate 9 i))))≤2*r^2*(66/5) := by
    have small := (le_abs_self (flux9 (fun i => d (v i)))).trans sizeFlux.le
    simp only [flux9,flow,←Finset.sum_div] at small
    simp only [(by decide : ∀ i:S,finRotate 9 i=i+1)]
    linarith
  exact price.not_ge (DiskCovering.N29.Lower.Classification.SharpShell.to_physical (by norm_num) M.covering.1 cap bound)

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
