module

public import DiskCovering.N29.Lower.B16.Ring334Turns
public import DiskCovering.N29.Lower.B16.ThreeTourPlacement

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High
open DiskCovering.N29.Lower.Classification (Autonomous FaceSet PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
open SixteenSingleEar.Ten.Census.Supply.PricedCore Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
open scoped BigOperators Classical
noncomputable section
variable {n k:ℕ} [NeZero k] {r:ℝ} {d:Fin n→Point} {m:Fin n→Rim} {D:PhysicalDiagram d m r} {Q:Finset (Fin n)}
variable {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}
def sourceSet : Option (Fin 4)→FaceSet 13
  | some i=>DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.shapeSet i
  | none=>Finset.univ.image coreSet

def Pinned (D:PhysicalDiagram d m r) (Q:Finset (Fin n)) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hk:k=10) :=
  ∃ h:Option (Fin 4),∃ (f:Bool) (a:Fin 10) (L:Fin 13↪Fin n),
    (∀ j,L (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.coreShell j)=v (W.perm ((finCongr hk).symm (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell f a j)))) ∧
    (sourceSet h).image (fun t=>t.image L)=onBlock D.labels.1 Q

/-- On the original measured annulus every minimum-six-deep central disk is one of the four
regular-degree sources or the 3,3,4 source. The word and all fourteen original faces use one labeling. -/
theorem five (P:ShellPatch (positiveOwners d) Q D.labels.1) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (H:Three D Q)
    (A:Autonomous d m r D.labels Q) (ten:P.size=10) (q:Q.card=13) (R:Full D Q v o)
    (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hk:k=10) (high:∀ z∈deep D Q,6≤(neighbors D.labels.1 z).card) :
    Pinned D Q W hk:=by
  by_cases all:∀ z∈deep D Q,(neighbors D.labels.1 z).card=6
  · obtain ⟨i,f,a,L,ids,faces⟩:=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.templates_of_deep_six P A B ten q H R W hk all
    exact ⟨some i,f,a,L,ids,faces⟩
  obtain ⟨tri,empty,degree⟩ : edges D.labels.1 H.a H.b H.c=3 ∧ (pure D Q).card=0 ∧
      (neighbors D.labels.1 H.a).card+(neighbors D.labels.1 H.b).card+(neighbors D.labels.1 H.c).card=19:=by
    rcases H.highShapes high with p|⟨t,conditions⟩
    · exact (all p.2.2).elim
    · rcases conditions with ⟨_,s⟩|other
      · exact (all s).elim
      · exact ⟨t,other⟩
  obtain ⟨C⟩:=three_cycle H high tri empty
  obtain ⟨P',sz,pinned⟩:=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.measured_patch P ten A R W hk
  let B':DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P':=⟨B.size,by simpa only [show P'.size=P.size from sz.trans ten.symm] using B.actual,B.outer,B.star⟩
  let shell:=(slotAt sz).toEmbedding.trans P'.vertices
  obtain ⟨K⟩:=tour P' sz B' A C
  obtain ⟨data⟩:=matched_of_tour shell C.site K.word K.outside K.side K.sizes K.turns
    (fun i=>(Finset.mem_sdiff.mp (C.labels ▸ Finset.mem_image_of_mem C.site (Finset.mem_univ i))).1) C.adjacency C.core
  refine ⟨none,false,-data.shift,data.lab,fun j=>?_,?_⟩
  · change data.lab (sh j)=_
    rw [data.shell]
    change B15.Bridge.Classification.FifteenBridgeCore.boundary P' sz (data.shift+j)=_
    rw [pinned]
    have ident:DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell false (-data.shift) j=data.shift+j:=by simp [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell,add_comm]
    rw [ident]
  · simpa only [sourceSet,Finset.image_image,Function.comp_def] using data.faces
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High
