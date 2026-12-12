module

public import DiskCovering.N29.Lower.B17.Central.Frame

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}

structure Eleven (T : Original D Q) (L : Labels D Q P hb) where
  locate : Fin 11 ↪ Fin 12
  shell : ∀ i,L.core (locate i)=T.v i
  excludes_deep : ∀ i,locate i≠11
  deep : L.core 11=T.x
  marks : T.marked.image locate=Finset.univ.filter (fun i=>L.core i∈neighbors D.labels.1 (L.core 11))
  paired : ∀ i∈T.marked,finRotate 11 i∈T.marked→({11,locate i,locate (finRotate 11 i)}:Finset (Fin 12))∈L.faces

theorem eleven (T : Original D Q) (L : Labels D Q P hb) (hs : P.size=11) : Nonempty (Eleven T L) := by
  have deep : L.core 11=T.x := by
    have m:=L.rest_at (11:Fin 12) (by simpa only [hs] using (show 11≤(11:Fin 12).val by decide))
    rw [T.deep] at m;exact Finset.mem_singleton.mp m
  have shell (i : Fin 11) : T.v i∈DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 :=
    T.labels.2.1 ▸ Finset.mem_image_of_mem T.v (Finset.mem_univ i)
  have observed (i : Fin 11) : ∃ z : Fin 12,L.core z=T.v i := by
    have inQ : T.v i∈Q := (Finset.mem_filter.mp (shell i)).1
    have observed : T.v i∈Finset.univ.image L.core :=
      Eq.mpr (congrArg (fun S : Finset (Fin n) => T.v i∈S) L.core_set) inQ
    obtain ⟨z,_,eq⟩:=Finset.mem_image.mp observed
    exact ⟨z,eq⟩
  choose ix pick using observed
  let place : Fin 11 ↪ Fin 12 := ⟨ix,fun {i j} h=>T.labels.1 ((pick i).symm.trans ((congrArg L.core h).trans (pick j)))⟩
  have real (i) : L.core (place i)=T.v i := pick i
  have sep (i) : place i≠11 := by
    intro eq
    have edge:=shell i
    rw [←real i,eq] at edge
    exact (Finset.mem_sdiff.mp (L.rest_at (11:Fin 12) (by omega))).2 edge
  refine ⟨⟨place,real,sep,deep,?_,?_⟩⟩
  · ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,deep]
    constructor
    · intro m;obtain ⟨i,mem,rfl⟩:=Finset.mem_image.mp m
      rw [real,←T.image];exact Finset.mem_image_of_mem _ mem
    · intro m;rw [←T.image] at m
      obtain ⟨i,mem,eq⟩:=Finset.mem_image.mp m
      exact Finset.mem_image.mpr ⟨i,mem,L.core.injective ((real i).trans eq)⟩
  · intro i marked next
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simpa only [Finset.map_insert,Finset.map_singleton,deep,real] using T.doubleFace i marked next
def MarkedFrontier (T : Original D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=17) : Prop :=
  ∃ L : Labels D Q P hb,∃ E : Eleven T L,L.faces.card=11 ∧ L.edges.card=22 ∧
    T.marked.image E.locate=Finset.univ.filter (fun i=>L.core i∈neighbors D.labels.1 (L.core 11)) ∧
    5≤(Finset.univ.filter (fun i=>L.core i∈neighbors D.labels.1 (L.core 11))).card

theorem marked_original (T : Original D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) (hn : n=29) (hs : P.size=11) (q : Q.card=12) (full : Q=Finset.univ \ positiveOwners d) :
    MarkedFrontier T P hb := by
  obtain ⟨L,_,_,_,f,e,_⟩:=frame D cover P hb hn q full
  obtain ⟨E⟩:=eleven T L hs
  refine ⟨L,E,by omega,by omega,E.marks,?_⟩
  rw [←E.marks,Finset.card_image_of_injective _ E.locate.injective]
  exact DiskCovering.N29.Lower.B17.Classification.SeventeenDeepDegree.eleven T

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral
