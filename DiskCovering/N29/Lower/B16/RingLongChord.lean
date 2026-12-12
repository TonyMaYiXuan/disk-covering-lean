module

public import DiskCovering.N29.Lower.B16.Sole.OrderedPatch
public import DiskCovering.N29.Lower.B15.Bridge.Order
public import DiskCovering.N29.Lower.B16.WholePatch
meta import DiskCovering.N29.Lower.B16.Sole.OrderedPatch
meta import DiskCovering.N29.Lower.B16.WholePatch

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.LongChord
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow FaceSet PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
open B15.Bridge.Classification.FifteenBridgeCore B15.Bridge.Classification.FifteenBridgeExterior
open scoped BigOperators Classical
noncomputable section
variable {n k:ℕ} [NeZero k] {r:ℝ} {d:Fin n→Point} {m:Fin n→Rim} {D:PhysicalDiagram d m r} {Q:Finset (Fin n)}
variable {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}

theorem long (P:ShellPatch (positiveOwners d) Q D.labels.1) (ten:P.size=10) {α:Lifts P.size}
    (geom:NineGeometry d P.vertices α) (M:CappedMinimum 29 n r d) (win:CountWindow d r)
    (hu:r≤(Root.cap:ℝ)) (hb16:(positiveOwners d).card=16) (i:Fin 10) (s:ℕ) (h:4≤s ∧ s≤6):
    boundary P ten (B18.K9.Classification.Eighteen.Chord.slot i s)∉neighbors D.labels.1 (boundary P ten i):=by
  let : NeZero P.size:=⟨by omega⟩
  have same {b:ℕ} [NeZero b] (h:b=10) (j:Fin 10) (p:ℕ):
      B18.K9.Classification.Eighteen.Chord.slot (finCongr h.symm j) p=finCongr h.symm (B18.K9.Classification.Eighteen.Chord.slot j p):=by
    subst b;rfl
  intro edge
  apply B15.Classification.OwnerAnnulus.Fifteen.LongChords.obstruct (k:=s) (l:=10-s) M win hu (by omega : (positiveOwners d).card≤18)
    (patch_labels P) geom (finCongr ten.symm i) (by omega) h.2 (by omega)
  rw [same ten]
  exact edge

def label {b:ℕ} (h:b=10) (v:Fin 10→Fin n) := fun j:Fin b=>v (finCongr h j)
theorem labels {b:ℕ} (sz:b=10) {v o:Fin 10→Fin n} {F:FaceSet n} {S O:Finset (Fin n)} (L:NineLabels S O F v o):
    NineLabels S O F (label sz v) (label sz o):=by subst b;exact L

def Local (D:PhysicalDiagram d m r) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (sz:k=10):Prop:=
  ∀ i:Fin 10,∀ s:ℕ,4≤s→s≤6→v (W.perm ((finCongr sz).symm (B18.K9.Classification.Eighteen.Chord.slot i s)))∉
    neighbors D.labels.1 (v (W.perm ((finCongr sz).symm i)))

theorem physical (P:ShellPatch (positiveOwners d) Q D.labels.1) (ten:P.size=10) (A:Autonomous d m r D.labels Q)
    (M:CappedMinimum 29 n r d) (win:CountWindow d r) (hu:r≤(Root.cap:ℝ)) (attach:n<(positiveOwners d).card+Q.card+4)
    (R:Full D Q v o) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (sz:k=10):Local D W sz:=by
  obtain ⟨P1,t,pin⟩:=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.measured_patch P ten A R W sz
  obtain ⟨P2,h,sz2,turn⟩:=Sole.Classification.SixteenSole.RimCounts.ordered_of_size A hu attach (P.size_eq.symm.trans ten)
  let b:=boundary P1 t
  let o:=fun j:Fin 10=>P1.supporter (finCongr t.symm j)
  have lab : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 b o:=by
    have eqrot {a:ℕ} (q:a=10) (j:Fin 10):finRotate a (finCongr q.symm j)=finCongr q.symm (finRotate 10 j):=by subst a;rfl
    refine ⟨b.injective,shellImage P1 t,fun j=>P1.genuine_owner _,fun j=>?_⟩
    change {P1.vertices (finCongr t.symm j),P1.vertices (finCongr t.symm (finRotate 10 j)),
      P1.supporter (finCongr t.symm j)}∈D.labels.1
    rw [←eqrot t]
    exact P1.outside (finCongr t.symm j)
  obtain ⟨f,a,agree⟩:=align A P2 sz2 (labels sz2 lab)
  have transform (j:Fin 10): b j=boundary P2 sz2 (B15.Bridge.Classification.FifteenBridgePort.spin f a j):=by
    have eq := (agree j).1
    change b (finCongr sz2 ((finCongr sz2).symm j))=_ at eq
    rwa [Equiv.apply_symm_apply] at eq
  intro i s lo hi ed
  rw [←pin,←pin] at ed
  change b (B18.K9.Classification.Eighteen.Chord.slot i s)∈neighbors D.labels.1 (b i) at ed
  rw [transform,transform] at ed
  have table:∀ f:Bool,∀ a i j:Fin 10,4≤j.val→j.val≤6→
      B15.Bridge.Classification.FifteenBridgePort.spin f a (B18.K9.Classification.Eighteen.Chord.slot i j.val)=
       B18.K9.Classification.Eighteen.Chord.slot (B15.Bridge.Classification.FifteenBridgePort.spin f a i) (if f then 10-j.val else j.val):=by native_decide
  let j:Fin 10:=⟨s,by omega⟩
  have hx:=table f a i j lo hi
  change B15.Bridge.Classification.FifteenBridgePort.spin f a (B18.K9.Classification.Eighteen.Chord.slot i s)=_ at hx
  rw [hx] at ed
  apply long P2 sz2 turn M win hu hb _ _ _ ed
  change 4≤(if f then 10-s else s) ∧ (if f then 10-s else s)≤6
  cases f <;> simp <;> omega
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.LongChord
