module

public import DiskCovering.N29.Lower.B15.K11.CensusGate
public import DiskCovering.N29.Lower.B15.K11.CensusPhysical
public import DiskCovering.N29.Lower.B15.K11.CorePortPhysical
meta import DiskCovering.N29.Lower.B15.K11.CensusGate
meta import DiskCovering.N29.Lower.B15.K11.CensusPhysical
meta import DiskCovering.N29.Lower.B15.K11.CorePortPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (original)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}

structure Placement (D : PhysicalDiagram d mark r) (Q : Finset (Fin n))
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size=11) where
  index : Id
  pose : Pose
  label : Site ↪ Fin n
  shell : ∀ j,label (shellSite j)=P.vertices (finCongr size.symm (shellMove pose j))
  sites : Finset.univ.image label=Q
  faces : (source index).image (fun f=>f.map label)=onBlock D.labels.1 Q
  deep : ∀ j : Site,11≤j.val → label j ∈ Q \ DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1

theorem classified (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15) (hq : Q.card=14) (size : P.size=11)
    (oriented : Oriented P) (central : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Central P) : Nonempty (Placement D Q P size) := by
  obtain ⟨L⟩:=labels D P hq
  obtain ⟨i,p,located⟩:=from_branches complete (required_original P L A M W cap hn hb hq size oriented central)
  let lab:Site↪Fin n:=(embedding p).trans L.core
  refine ⟨⟨i,p,lab,?_,?_,?_,?_⟩⟩
  · intro j
    have same:embedding p (shellSite j)=shellSite (shellMove p j):=by
      change move p (shellSite j)=shellSite (shellMove p j)
      unfold move
      have lt : (shellSite j).val<11 := j.isLt
      rw [dite_eq_left lt]
      rfl
    change L.core (embedding p (shellSite j))=_
    rw [same]
    exact L.shell_at (finCongr size.symm (shellMove p j))
  · have span:Finset.univ.image (embedding p)=Finset.univ:=by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injective _ (embedding p).injective]
    change Finset.univ.image ((⇑L.core) ∘ (⇑(embedding p)))=Q
    rw [←Finset.image_image,span,L.core_set]
  · have actual:=L.real.1
    rw [←located] at actual
    rw [positioned,Finset.image_image] at actual
    simpa only [Function.comp_def,Finset.map_map,lab] using actual
  · intro j large
    have remains : ∀ q:Pose,∀ j:Site,11≤j.val→11≤(embedding q j).val:=by native_decide
    exact L.rest_at (embedding p j) (by have:=remains p j large;omega)

def cornerId (i : Id) (j : Fin 15) (a : Fin 3) : Site := Fin.ofNat _ (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.token i j / 14^a.val)
def triangle (i : Id) (j : Fin 15) : Face := Finset.univ.image (cornerId i j)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem triangles : ∀ i : Id,Finset.univ.image (triangle i)=source i := by native_decide
theorem port_faces {size : P.size=11} (B : Placement D Q P size) {g : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Group} {k : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Key}
    (found : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.rowAt g B.index=some k) (j : Fin 15) :
    ∃ f∈D.labels.1,∀ e : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Rod,e.val/3=j.val → B.label (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.labelAt k e)∈f := by
  have src : triangle B.index j∈source B.index := triangles B.index ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have orig : (triangle B.index j).map B.label ∈ onBlock D.labels.1 Q := by
    rw [←B.faces]
    exact Finset.mem_image_of_mem (fun f : Face=>f.map B.label) src
  refine ⟨_,(Finset.mem_filter.mp orig).1,?_⟩
  intro e h
  have eq : (⟨e.val/3,by omega⟩:Fin 15)=j := Fin.ext h
  apply Finset.mem_map.mpr
  refine ⟨_,Finset.mem_image_of_mem (cornerId B.index j) (Finset.mem_univ (⟨e.val%3,by omega⟩:Fin 3)),?_⟩
  simp only [DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.labelAt,(DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.addressed found).1,eq,cornerId]

theorem pay_port {size : P.size=11} (B : Placement D Q P size) {g : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Group} {k : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Key}
    (found : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.rowAt g B.index=some k) (M : CappedMinimum 29 n r d) (u : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.S→Point)
    (τ : Point → Point) (isom : ∀ x y,sqDist (τ x) (τ y)=sqDist x y)
    (agree : ∀ i,u i=τ (d (B.label (i.castAdd 3)))) :
    DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.original k=B.index ∧ (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.band k).val=(DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.groupBand g).toNat ∧
    DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.raw (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.band k) u ≤ (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.den (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.band k):ℝ)*r^2 :=
  DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.from_address found M B.label u τ isom agree (port_faces B found)
end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
