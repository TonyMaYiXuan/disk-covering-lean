module

public import DiskCovering.N29.Lower.B16.WholePatch
public import DiskCovering.N29.Lower.B16.RingTenTriple

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch cyclicEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
open Leaf.Classification.SixteenLeaf.Trace.RunBook
open B15.Bridge.Classification.FifteenBridgeCore B15.Bridge.Classification.FifteenBridgeCore.Source
open scoped Classical BigOperators
noncomputable section
variable {n k:ℕ} [NeZero k] {d:Fin n→Point} {mark:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d mark r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=16} {v o:Fin k→Fin n}

def shapeSet (i:Fin 4) :=Finset.univ.image fun j:Fin 14=>Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((templates.get i).get j)

theorem templates_of_deep_six (P:ShellPatch (positiveOwners d) Q D.labels.1) (A:Autonomous d mark r D.labels Q)
    (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (ten:P.size=10) (q:Q.card=13) (D3:Three D Q)
    (R:Full D Q v o) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (size:k=10)
    (deg:∀ i∈B15.Classification.FifteenOuter.deep D Q,(neighbors D.labels.1 i).card=6) :
    ∃ (i:Fin 4) (flip:Bool) (shift:Fin 10) (lab:Fin 13↪Fin n),
      (∀ j,lab (coreShell j)=v (W.perm ((finCongr size).symm (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell flip shift j)))) ∧
      (shapeSet i).image (fun t=>t.image lab)=onBlock D.labels.1 Q := by
  obtain ⟨P',sz,pinned⟩:=measured_patch P ten A R W size
  have d3:(B15.Classification.FifteenOuter.deep D Q).card=3:=by
    rw [D3.labels];simp [D3.distinct.1,D3.distinct.2.1,D3.distinct.2.2]
  have incident (i) (mem:i∈B15.Classification.FifteenOuter.deep D Q) :
      (onBlock D.labels.1 Q).filter (fun f=>i∈f)=D.labels.1.filter (fun f=>i∈f) := by
    ext f
    simp only [onBlock,Finset.mem_filter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,B.incident_in A mem h.1 h.2⟩,h.2⟩⟩
  obtain ⟨C⟩:=core_of_stars P' d3 D3.central deg (fun i m=>(B.star i m).2.1.trans (deg i m))
  have pay:=budget_of_stars P' q sz d3 C incident
  obtain ⟨sub,rim⟩:=B15.Bridge.Classification.FifteenBridgeCore.rim P' sz
  obtain ⟨ub,path⟩:=limits P' C d3
  have extra:((shellEdges D Q) \ cyclicEdges P'.vertices).card≤1:=by rw [Finset.card_sdiff_of_subset sub,rim];omega
  have no:({C.a,C.b,C.c}:Finset (Fin n))∉onBlock D.labels.1 Q→shellEdges D Q=cyclicEdges P'.vertices:=by
    intro absent;have upper:=path absent;exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  let drawing:Drawing C P' sz:=⟨labelled C P' sz,extra,no,cliques C P' sz,fun _ m=>completeFaces C P' sz m⟩
  obtain ⟨fr⟩:=original_frame P' sz C drawing
  have degree (j:Deep) : number (edge (innerType C) fr.word (dx j))=6:=by
    have eq:Finset.univ.filter (fun x=>edge (innerType C) fr.word (dx j) x=true)=adjacent D.labels.1 fr.point (dx j):=by
      ext x;simp only [adjacent,Finset.mem_filter,Finset.mem_univ,true_and,fr.edges]
    have h:=fr.in_deep j
    rw [number,eq,degree_of_faces fr.named.1 fr.named.2 (dx j) (incident _ h),C.degrees _ h]
  obtain ⟨valid,closed⟩:=fr.all_counts_of_degrees degree
  obtain ⟨p,cover⟩:=route_full (D:=D) fr.named.1 (innerType C) fr.word fr.edges
    (fun x y z _ _ _=>fr.clique x y z) D3.central (word_length _) valid closed
  let lab:Fin 13↪Fin n:=⟨fr.point∘motion p,fr.named.1.comp (motion_inj p)⟩
  let anchor:=fr.shift+p.2.2.1
  let a:Fin 10:=if p.2.1 then anchor else -anchor
  refine ⟨p.1,p.2.1,a,lab,?_,?_⟩
  · intro j
    have act:motion p (coreShell j)=sx (if p.2.1 then p.2.2.1-j else p.2.2.1+j):=by simp [motion,coreShell,j.isLt]
    change fr.point (motion p (coreShell j))=_
    rw [act,fr.shell,pinned]
    have perm: fr.shift+(if p.2.1 then p.2.2.1-j else p.2.2.1+j)=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell p.2.1 a j:=by
      cases h:p.2.1 <;> simp [a,anchor,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell,h] <;> abel
    rw [perm]
  · rw [shapeSet,Finset.image_image]
    have image (j : Fin 14) : (Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((templates.get p.1).get j)).image lab=namedFace p fr.point j := by
      rw [Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
      rfl
    change Finset.univ.image (fun j => (Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((templates.get p.1).get j)).image lab)=_
    simp only [image]
    exact cover
theorem templates_original (P:ShellPatch (positiveOwners d) Q D.labels.1) (A:Autonomous d mark r D.labels Q)
    (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (ten:P.size=10) (q:Q.card=13) (D3:Three D Q)
    (R:Full D Q v o) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (size:k=10)
    (six:∀ i∈Q,(neighbors D.labels.1 i).card=6) :
    ∃ (i:Fin 4) (flip:Bool) (shift:Fin 10) (lab:Fin 13↪Fin n),
      (∀ j,lab (coreShell j)=v (W.perm ((finCongr size).symm (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell flip shift j)))) ∧
      (shapeSet i).image (fun t=>t.image lab)=onBlock D.labels.1 Q :=
  templates_of_deep_six P A B ten q D3 R W size (fun i m=>six i (Finset.mem_sdiff.mp m).1)
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole
