module

public import DiskCovering.N29.Lower.B16.Ear.Ten334Word
public import DiskCovering.N29.Lower.B16.WholeShapes
public import DiskCovering.N29.Lower.B16.RingElevenPair

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
open scoped BigOperators Classical
noncomputable section
variable {n:ℕ} {r:ℝ} {d:Fin n→Point} {m:Fin n→Rim} {D:PhysicalDiagram d m r} {Q:Finset (Fin n)}

structure ThreeCycle (D:PhysicalDiagram d m r) (Q:Finset (Fin n)) where
  site : Fin 3 ↪ Fin n
  labels : Finset.univ.image site=deep D Q
  core : (onBlock D.labels.1 Q).card=14
  empty : (pure D Q).card=0
  triangle : (Finset.univ.image site)∈onBlock D.labels.1 Q
  adjacency : ∀ i j,i≠j→site j∈neighbors D.labels.1 (site i)
  high : ∀ i,6≤(neighbors D.labels.1 (site i)).card

theorem three_cycle (H:Three D Q) (high:∀ z∈deep D Q,6≤(neighbors D.labels.1 z).card)
    (triangle:edges D.labels.1 H.a H.b H.c=3) (empty:(pure D Q).card=0) : Nonempty (ThreeCycle D Q):=by
  let s:Fin 3→Fin n:=![H.a,H.b,H.c]
  have si:Function.Injective s:=by
    intro i j h;fin_cases i <;> fin_cases j <;> simp_all [s,H.distinct.1,H.distinct.2.1,H.distinct.2.2,
      H.distinct.1.symm,H.distinct.2.1.symm,H.distinct.2.2.symm]
  let f:Fin 3↪Fin n:=⟨s,si⟩
  have image:Finset.univ.image f={H.a,H.b,H.c}:=by
    ext z;simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨j,rfl⟩;fin_cases j <;> simp [f,s]
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  have cert:Finset.univ.image f∈onBlock D.labels.1 Q:=image.symm ▸ H.centralTriangle.mpr triangle
  have mem (j:Fin 3):f j∈Finset.univ.image f:=Finset.mem_image_of_mem f (Finset.mem_univ j)
  have labels:=image.trans H.labels.symm
  exact ⟨⟨f,labels,H.central,empty,cert,fun i j ne=>adjacent_of_face (Finset.mem_filter.mp cert).1 (f.injective.ne ne)
    (mem i) (mem j),fun i=>high _ (labels ▸ mem i)⟩⟩

structure Colored (D:PhysicalDiagram d m r) (Q:Finset (Fin n)) (C:ThreeCycle D Q) (v:Fin 10↪Fin n) where
  word : Word
  side : ∀ j,({v j,v (j+1),C.site (word j)}:Finset (Fin n))∈onBlock D.labels.1 Q
  outside : ∀ i j,v i≠C.site j
  sizes : fits word
  turns : separate word

theorem rim_assignment (P:ShellPatch (positiveOwners d) Q D.labels.1) (ten:P.size=10) (C:ThreeCycle D Q) :
    ∃ w:Word,∀ j,P.inside (slotAt ten j)=
      {P.vertices (slotAt ten j),P.vertices (slotAt ten (j+1)),C.site (w j)} := by
  let v:=fun j:Fin 10=>P.vertices (slotAt ten j)
  have vi:Function.Injective v:=P.vertices.injective.comp (slotAt ten).injective
  have outside (i j):v i≠C.site j:=by
    have sh:=P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ (slotAt ten i))
    have dp:=C.labels ▸ Finset.mem_image_of_mem C.site (Finset.mem_univ j)
    exact fun eq=>(Finset.mem_sdiff.mp dp).2 (eq ▸ sh)
  have deep_at (j:Fin 10):∃ c:Fin 3,C.site c∈P.inside (slotAt ten j):=by
    let f:=P.inside (slotAt ten j)
    have valid:f∈onBlock D.labels.1 Q:=P.inside_mem _
    by_contra! h
    have all:f⊆shell Q (positiveOwners d) D.labels.1:=(no_deep_iff valid).mpr (by
      intro x mx;obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp (C.labels.symm ▸ mx);exact h c)
    have positive:=Finset.card_pos.mpr (⟨f,Finset.mem_filter.mpr ⟨valid,all⟩⟩:(pure D Q).Nonempty)
    have none:=C.empty;omega
  choose w known using deep_at
  refine ⟨w,fun j=>?_⟩
  have ends:=P.inside_edge (slotAt ten j)
  rw [rotate_at ten j] at ends
  exact (pos_three (Finset.mem_filter.mp (P.inside_mem _)).1 ends.1 ends.2 (known j)
    (vi.ne ((by decide:∀ t:Fin 10,t≠t+1) j)) (outside j _) (outside (j+1) _)).symm
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High
