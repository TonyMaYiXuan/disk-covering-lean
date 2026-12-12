module

public import DiskCovering.N29.Lower.B16.ThreeTourPlacement

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore (Inner coreSet dd matched_of_tour sh)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

structure Placement (H : Observed D Q hb P i R) where
  rim : Fin 10≃Fin P.size
  next : ∀ j,finRotate P.size (rim j)=rim (j+1)
  perm : Fin 3↪Fin 3
  lab : Inner↪Fin n
  shell : ∀ j,lab (sh j)=P.vertices (rim j)
  deep : ∀ j,lab (dd j)=H.site (perm j)
  faces : Finset.univ.image (fun f=>(coreSet f).image lab)=onBlock D.labels.1 Q

theorem matched (ten : P.size=10) (H : Observed D Q hb P i R) (O : Ordered H)
    (row : originalRow H O=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.lastRow) (closed : adj H O.right O.left) : Nonempty (Placement H) := by
  obtain ⟨walk⟩:=traveled ten H O row closed
  let v:=(slotAt ten).toEmbedding.trans P.vertices
  let sites:Fin 3↪Fin n:=⟨H.site,H.injective⟩
  obtain ⟨g⟩:=matched_of_tour v sites walk.word (fun j t=>(disjoint_sites H t (slotAt ten j)).symm)
    (fun j=>(walk.shellFace j) ▸ P.inside_mem _) walk.sizes walk.turns
    (fun c=>(Finset.mem_sdiff.mp (H.labels ▸ Finset.mem_image_of_mem H.site (Finset.mem_univ c))).1)
    (pair_all H (DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.full_link H O closed)) H.core
  let e:=(Equiv.addLeft g.shift).trans (slotAt ten)
  have step (j : Fin 10) : finRotate P.size (e j)=e (j+1):=by simpa [e,add_assoc] using rotate_at ten (g.shift+j)
  exact ⟨⟨e,step,g.perm,g.lab,g.shell,g.deep,g.faces⟩⟩
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
