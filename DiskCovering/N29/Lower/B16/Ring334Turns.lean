module

public import DiskCovering.N29.Lower.B16.Ring334Counts

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
open scoped BigOperators Classical
noncomputable section
variable {n:ℕ} {r:ℝ} {d:Fin n→Point} {m:Fin n→Rim} {D:PhysicalDiagram d m r} {Q:Finset (Fin n)}

theorem turns_of_faces (P:ShellPatch (positiveOwners d) Q D.labels.1) (C:ThreeCycle D Q) (v:Fin 10↪Fin n) (w:Word)
    (side:∀ j,cell v C.site w j∈onBlock D.labels.1 Q) (dis:∀ i j,v i≠C.site j) : separate w:=by
  intro j k dj dk same
  by_contra ne
  let a:=w (j-1);let b:=w j
  let S:=DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces (onBlock D.labels.1 Q) (C.site a) (C.site b)
  let U:=Finset.univ.image C.site
  have deep (i:Fin 3):C.site i∈U:=Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have dp (i:Fin 3):C.site i∈B15.Classification.FifteenOuter.deep D Q:=C.labels ▸ deep i
  have count:S.card=2:=by
    dsimp only [S]
    rw [SixteenSingleEar.Ten.deep_pair P (dp _) (dp _) (C.site.injective.ne dj)]
    exact ite_eq_left (C.adjacency _ _ dj)
  let hit:=fun z:Fin 10=>({C.site a,C.site b,v z}:Finset (Fin n))
  have near (t:Fin 10) (c:Fin 3) (mem:c∈key w t):C.site c∈neighbors D.labels.1 (v t):=by
    rcases Finset.mem_insert.mp mem with e|e
    · have seen:=(Finset.mem_filter.mp (side (t-1))).1
      simp only [cell,sub_add_cancel] at seen
      exact adjacent_of_face seen (dis t c) (by simp) (by simp [e])
    · exact adjacent_of_face (Finset.mem_filter.mp (side t)).1 (dis t c) (by simp [cell])
        (by simp [cell,Finset.mem_singleton.mp e])
  have real (t:Fin 10) (keyEq:key w j=key w t):hit t∈S:=by
    have ma:a∈key w t:=keyEq ▸ Finset.mem_insert_self _ _
    have mb:b∈key w t:=keyEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have seen:=original_three D (C.adjacency a b dj) (neighbor_symm (near t b mb)) (near t a ma)
    have shellQ:v t∈Q:=(Finset.mem_filter.mp (side t)).2 (by simp [cell])
    have sub : hit t⊆Q := by
      simp only [hit,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨(Finset.mem_sdiff.mp (dp a)).1,(Finset.mem_sdiff.mp (dp b)).1,shellQ⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨seen,sub⟩,by simp [hit],by simp [hit]⟩
  have out (t:Fin 10):v t∉U:=by intro h;obtain ⟨c,_,e⟩:=Finset.mem_image.mp h;exact dis t c e.symm
  have du (t:Fin 10):U≠hit t:=fun eq=>out t (eq.symm ▸ (by simp [hit]:v t∈hit t))
  have diff:hit j≠hit k:=by
    intro eq;have m:v j∈hit k:=eq ▸ (by simp [hit]:v j∈hit j)
    simp [hit,dis,v.injective.ne ne] at m
  have ss:({U,hit j,hit k}:Finset (Finset (Fin n)))⊆S:=by
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨C.triangle,deep _,deep _⟩,?_⟩
    exact Finset.insert_subset_iff.mpr ⟨real j rfl,Finset.singleton_subset_iff.mpr (real k same)⟩
  have card:=Finset.card_le_card ss
  simp [du,diff,count] at card

theorem tour (P:ShellPatch (positiveOwners d) Q D.labels.1) (ten:P.size=10) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (A:Autonomous d m r D.labels Q) (C:ThreeCycle D Q) :
    Nonempty (Colored D Q C ((slotAt ten).toEmbedding.trans P.vertices)):=by
  let v:=(slotAt ten).toEmbedding.trans P.vertices
  have dis (i j):v i≠C.site j:=by
    have sh:=P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ (slotAt ten i))
    have dp:=C.labels ▸ Finset.mem_image_of_mem C.site (Finset.mem_univ j)
    exact fun e=>(Finset.mem_sdiff.mp dp).2 (e ▸ sh)
  obtain ⟨w,formula⟩:=rim_assignment P ten C
  have rows (j:Fin 10):cell v C.site w j∈onBlock D.labels.1 Q := by
    have mem := P.inside_mem (slotAt ten j)
    rw [formula j] at mem
    exact mem
  exact ⟨⟨w,rows,dis,counts_of_faces P B A C v w rows dis,turns_of_faces P C v w rows dis⟩⟩
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High
