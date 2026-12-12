module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedLayout
public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ears.EarOrigin
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock B15.PositiveCells.ShellFan Rings.RingMesh
open scoped Classical BigOperators
noncomputable section

def body {k : Nat} [NeZero k] (w : Code k) : List Nat :=
  ((List.finRange k).drop 1).map (advance w)

def tailWidths {k : Nat} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
    (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k)
    (whole : originalBlock M.root=Q M.diagram) (start : Fin k) (b : Bool) :=
  ((List.finRange k).drop 1).map fun i=>
    B18.Planar.B18Actual.RunGeometry.steps M P whole (receiver hk (⟨start,b⟩:Motion k) i)

/-- The unique true double jump fixes the starting shell; its location
within that shell fixes a direction in which the ear starts at offset zero. -/
theorem physical {k : Nat} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
    (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k)
    (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (one : ears M.diagram=1) :
    ∃p : Motion k,∃w : Code k,w.ear=some (0,0) ∧ Synchronized M P hk p whole w ∧
      Mesh M P hk hb p w ∧ (advance w 0=2 → body w≤tailWidths M P hk whole p.start (!p.back)) := by
  have few : ears M.diagram≤1:=one.le
  have cnt:=B18.Planar.B18Actual.RunGeometry.ear_count M P whole few
  obtain ⟨q,only⟩:=Finset.card_eq_one.mp (cnt.trans one)
  let s:=q.1.cast hk
  let size:=B18.Planar.B18Actual.RunGeometry.steps M P whole q.1
  let fw:=tailWidths M P hk whole s false
  let bw:=tailWidths M P hk whole s true
  let p : Motion k:=⟨s,if size=2 then decide (bw<fw) else decide (q.2.val≠0)⟩
  obtain ⟨w,words⟩:=Rings.RingMesh.physical M P hk p whole hm hb few
  have zero : receiver hk p 0=q.1:=by
    apply Fin.ext
    cases b:p.back <;> simp only [receiver,Rings.RingMesh.Motion.site,b,Bool.false_eq_true,ite_true,ite_false,add_zero,sub_zero,Fin.val_cast]
    <;> rfl
  have step:advance w 0=size:=(words.steps 0).trans (congrArg _ zero)
  have bs : body w=tailWidths M P hk whole s p.back:=by
    unfold body tailWidths
    apply List.map_congr_left
    intro i _
    exact words.steps i
  refine ⟨p,w,?_,words,Rings.RingMesh.mesh M P hk hb p whole words few,?_⟩
  rotate_left
  · intro h
    have ss:size=2:=step.symm.trans h
    change body w≤tailWidths M P hk whole s (!p.back)
    rw [bs]
    change tailWidths M P hk whole s (if size=2 then decide (bw<fw) else _)≤
      tailWidths M P hk whole s (!(if size=2 then decide (bw<fw) else _))
    simp only [ss,ite_true]
    by_cases order:bw<fw
    · simpa [order] using order.le
    · simpa [order] using le_of_not_gt order
  have flag:=words.flag
  cases tag:w.ear with
  | none => simp [tag,one] at flag
  | some mark =>
    obtain ⟨j,a⟩:=mark
    obtain ⟨bound,u,alone,pos,lo⟩:=words.location j a tag
    have uq : u=q:=Finset.singleton_inj.mp (alone.symm.trans only)
    subst u
    have inj : Function.Injective (receiver hk p):=by
      intro a b e
      apply (rimOrder hk p).injective
      simpa only [order_apply] using e
    have j0:=inj (pos.symm.trans zero.symm)
    subst j
    have count:=one_width M P whole only q.1
    rw [ite_eq_left rfl] at count
    have slot:=q.2.isLt
    have limit:advance w 0≤3:=by have lim:=(w.step 0).isLt;change (w.step 0).val≤3;omega
    change size=width M P whole q.1+1 at count
    have a0:a.val=0:=by
      change (if (if size=2 then decide (bw<fw) else decide (q.2.val≠0)) then
        advance w 0-2-q.2.val else q.2.val)=a.val at lo
      by_cases two:size=2
      · simp only [two,ite_true] at lo
        split at lo <;> omega
      · simp only [two,ite_false] at lo
        by_cases off:q.2.val=0
        · simp [off] at lo;omega
        · simp [off] at lo;omega
    rw [show a=(0:Fin 3) from Fin.ext a0]

end
end DiskCovering.N30.Lower.B17.Ears.EarOrigin
