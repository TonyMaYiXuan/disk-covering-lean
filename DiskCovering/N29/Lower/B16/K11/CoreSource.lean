module

public import DiskCovering.N29.Lower.B16.K11.Align
public import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
import DiskCovering.N29.Lower.B16.K11.PortInput
import DiskCovering.N29.Lower.B16.K11.Checks.Group00
import DiskCovering.N29.Lower.B16.K11.Checks.Group01
import DiskCovering.N29.Lower.B16.K11.Checks.Group02
import DiskCovering.N29.Lower.B16.K11.Checks.Group03
meta import DiskCovering.N29.Lower.B16.K11.Align
meta import DiskCovering.N29.Lower.B16.K11.AnchorWindowKernel
meta import DiskCovering.N29.Lower.B16.K11.Checks.Group00
meta import DiskCovering.N29.Lower.B16.K11.Checks.Group01
meta import DiskCovering.N29.Lower.B16.K11.Checks.Group02
meta import DiskCovering.N29.Lower.B16.K11.Checks.Group03

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (Two)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Basic (sqNorm)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment
open scoped BigOperators

theorem compose_rim : ∀ (p : Catalog.Pose) (back : Bool) (s : Fin 11),
    ∃ (b : Bool) (t : Fin 11),∀ i : Fin 11,
      Catalog.permute p (shellSite (spin b t i))=shellSite (spin back s i) :=by native_decide

theorem complete : Disk.search ∅ 13=true:=by
  apply Disk.whole_of_rootCases
  intro i
  fin_cases i
  · exact Checks.Classification.SixteenRingCore.Eleven.Disk.rootChecked000
  · exact Checks.Classification.SixteenRingCore.Eleven.Disk.rootChecked001
  · exact Checks.Classification.SixteenRingCore.Eleven.Disk.rootChecked002
  · exact Checks.Classification.SixteenRingCore.Eleven.Disk.rootChecked003
  · exact Checks.Classification.SixteenRingCore.Eleven.Disk.rootChecked004
  · exact Checks.Classification.SixteenRingCore.Eleven.Disk.rootChecked005
  · exact Checks.Classification.SixteenRingCore.Eleven.Disk.rootChecked006
  · exact Checks.Classification.SixteenRingCore.Eleven.Disk.rootChecked007

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {k : ℕ} [NeZero k]
/-- A single embedding names the 13 original sites in source order.
    The measured outer word is tied to the embedded shell by the same cyclic pose. -/
structure Attached (D : PhysicalDiagram d m r) (Q : Finset (Fin n)) (v : Fin k→Fin n) (h : k=11) where
  index : Fin 2574
  label : Fin 13↪Fin n
  backwards : Bool
  start : Fin 11
  shell : ∀ j : Fin 11,v ((finCongr h).symm j)=label (shellSite (spin backwards start j))
  faces : (Disk.template index.val).image (fun f=>f.map label)=onBlock D.labels.1 Q
  deep : ∀ j : Fin 13, 11≤j.val → label j∈B15.Classification.FifteenOuter.deep D Q
  radius : ∀ j k : Fin 13,11≤j.val → 11≤k.val → j≠k → label k∈neighbors D.labels.1 (label j) → sqNorm (d (label j))≤(coreRadius:ℝ)^2
  angles : ∀ j : Fin 13, 11≤j.val →
    (∑ f∈(onBlock D.labels.1 Q).filter (fun f => label j∈f),DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (label j))=2*Real.pi
  starLoss : ∀ j : Fin 13, 11≤j.val → DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four.Loss D (onBlock D.labels.1 Q) (ObservedStar.amount index j:ℝ)
  witnesses : ∀ f∈Disk.template index.val,∃ w,inUnitDisk w ∧
    (∀ j∈f,sqDist (d (label j)) w≤r^2) ∧
    ∀ j∈f,∀ t∈f,sqDist w (d (label j))=sqDist w (d (label t))

theorem physical (D : PhysicalDiagram d m r) (A : Autonomous d m r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=16) (hn : n=29)
    (hs : P.size=11) (q : Q.card=13) (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (core : Two D Q)
    {v o : Fin k→Fin n} (U : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Full D Q v o) (h : k=11) : Nonempty (Attached D Q v h) :=by
  subst k
  obtain ⟨G⟩:=original_rules D A M W cap P hb hn hs q B core
  obtain ⟨i,p,hit⟩:=Disk.all_original G.rules complete
  let e:=(Catalog.embedding p).trans G.names.core
  obtain ⟨back,s,align⟩:=Alignment.align A G.patch G.eleven U.labels
  obtain ⟨b,t,order⟩:=compose_rim p back s
  have shell (j : Fin 11) : v j=e (shellSite (spin b t j)):=by
    change v j=G.names.core (Catalog.permute p (shellSite (spin b t j)))
    rw [order]
    exact (align j).1.trans (G.names.shell_at ((finCongr G.eleven).symm (spin back s j))).symm
  have all : (Disk.template i.val).image (fun f=>f.map e)=onBlock D.labels.1 Q:=by
    rw [←G.names.real.1,←hit]
    simp only [Catalog.moved,Disk.template,Finset.image_image,Function.comp_def,Finset.map_map,e]
  have deep (j : Fin 13) (hi : 11≤j.val) : e j∈B15.Classification.FifteenOuter.deep D Q := by
    apply G.names.rest_at (Catalog.permute p j)
    rw [G.eleven]
    exact (by decide : ∀ (q : Catalog.Pose) (l : Fin 13), 11≤l.val → 11≤(Catalog.permute q l).val) p j hi
  refine ⟨⟨i,e,b,t,shell,all,deep,(fun j k hj hk ne edge => deepRadius M cap core (deep j hj) (deep k hk) (e.injective.ne ne) edge),(fun j hj => (core.stars _ (deep j hj)).2.2),
    (fun j hj => ObservedStar.physical P hs B M A U i e all j (deep j hj)),?_⟩⟩
  intro f inF
  have mapped:=Finset.mem_image_of_mem (fun f : Finset (Fin 13)=>f.map e) inF
  rw [all] at mapped
  obtain ⟨w,circ,h⟩:=D.face_rods M.covering (Finset.mem_filter.mp mapped).1
  have leg (a) (m : a∈f):=h _ (Finset.mem_map.mpr ⟨a,m,rfl⟩)
  exact ⟨w,circ,fun j m=>(leg j m).1,fun j nj t nt=>le_antisymm ((leg j nj).2 _) ((leg t nt).2 _)⟩
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven
