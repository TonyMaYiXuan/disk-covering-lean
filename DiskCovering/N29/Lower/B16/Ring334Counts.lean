module

public import DiskCovering.N29.Lower.B16.Ring334Tour

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
open scoped BigOperators Classical
noncomputable section
variable {n:ℕ} {r:ℝ} {d:Fin n→Point} {m:Fin n→Rim} {D:PhysicalDiagram d m r} {Q:Finset (Fin n)}

def cell (v:Fin 10↪Fin n) (s:Fin 3↪Fin n) (w:Word) (j:Fin 10):Finset (Fin n):={v j,v (j+1),s (w j)}

theorem counts_of_faces (P:ShellPatch (positiveOwners d) Q D.labels.1) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (_A:Autonomous d m r D.labels Q) (C:ThreeCycle D Q) (v:Fin 10↪Fin n) (w:Word)
    (side:∀ j,cell v C.site w j∈onBlock D.labels.1 Q) (dis:∀ i j,v i≠C.site j) : fits w:=by
  let F:=onBlock D.labels.1 Q
  let U:=Finset.univ.image (cell v C.site w)
  have one (j:Fin 10) (c:Fin 3):C.site c∈cell v C.site w j ↔ c=w j:=by
    simp [cell,(dis j c).symm,(dis (j+1) c).symm,C.site.injective.eq_iff]
  have ino:Function.Injective (cell v C.site w):=by
    intro i j h
    let shell:=Finset.univ.image v
    have fin (a:Fin 10):v a∈shell:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have fout (a:Fin 3):C.site a∉shell:=by intro m;obtain ⟨z,_,e⟩:=Finset.mem_image.mp m;exact dis z a e
    have filt (a:Fin 10):(cell v C.site w a).filter (·∈shell)=({a,a+1}:Finset (Fin 10)).image v:=by
      simp [cell,Finset.filter_insert,Finset.filter_singleton,fin,fout]
    have old:=congrArg (fun f:Finset (Fin n)=>f.filter (·∈shell)) h
    have pair:({i,i+1}:Finset (Fin 10))={j,j+1}:=Finset.image_injective v.injective (by simpa only [filt] using old)
    exact ((by decide:∀ i j:Fin 10,({i,i+1}:Finset (Fin 10))={j,j+1}→i=j) i j) pair
  have Uin:U⊆F:=by intro f m;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp m;exact side j
  have us:U.card=10:=by simp [U,Finset.card_image_of_injective _ ino]
  have leftover:(F\U).card=4:=by rw [Finset.card_sdiff_of_subset Uin,C.core,us]
  have high (c:Fin 3):3≤counts w c:=by
    let a:=c+1;let b:=c+2
    have different:∀ c:Fin 3,c≠c+1 ∧ c≠c+2 ∧ c+1≠c+2:=by decide
    have ab:a≠b:=(different c).2.2
    have mdeep (t:Fin 3):C.site t∈deep D Q:=C.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let shared:=DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces F (C.site a) (C.site b)
    have card:shared.card=2:=by
      dsimp only [shared,F]
      rw [SixteenSingleEar.Ten.deep_pair P (mdeep a) (mdeep b) (C.site.injective.ne ab)]
      exact ite_eq_left (C.adjacency _ _ ab)
    let core:=Finset.univ.image C.site
    have each (j:Fin 3):C.site j∈core:=Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have tri:core∈shared:=Finset.mem_filter.mpr ⟨C.triangle,each a,each b⟩
    have pos:0<(shared.erase core).card:=by rw [Finset.card_erase_of_mem tri,card];decide
    obtain ⟨f,m⟩:=Finset.card_pos.mp pos
    obtain ⟨nottri,sub⟩:=Finset.mem_erase.mp m
    obtain ⟨fF,fa,fb⟩:=Finset.mem_filter.mp sub
    have fc:C.site c∉f:=by
      intro m
      have incl : core⊆f := by
        intro z hit
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hit
        rcases (show ∀ c j : Fin 3, j=c ∨ j=c+1 ∨ j=c+2 by decide) c j with h | h | h
        · exact h.symm ▸ m
        · exact h.symm ▸ fa
        · exact h.symm ▸ fb
      exact nottri (Finset.eq_of_subset_of_card_le incl (by
        rw [(D.incidences.faces _ (Finset.mem_filter.mp fF).1).1];simp [core,Finset.card_image_of_injective _ C.site.injective])).symm
    have fU:f∉U:=by
      intro member;obtain ⟨j,_,eq⟩:=Finset.mem_image.mp member
      exact ab (((one j a).mp (eq.symm ▸ fa)).trans ((one j b).mp (eq.symm ▸ fb)).symm)
    let rows:=Finset.univ.filter (fun j=>w j=c)
    let others:=(F\U).erase f
    have size : others.card=3 := by
      dsimp only [others]
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨fF,fU⟩),leftover]
    have ub:F.filter (fun h=>C.site c∈h)⊆rows.image (cell v C.site w) ∪ others:=by
      intro h hh;obtain ⟨real,visit⟩:=Finset.mem_filter.mp hh
      by_cases hU:h∈U
      · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hU
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,((one j c).mp visit).symm⟩))
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun eq=>fc (eq ▸ visit),Finset.mem_sdiff.mpr ⟨real,hU⟩⟩)
    have bound:=(Finset.card_le_card ub).trans (Finset.card_union_le _ _)
    rw [size,Finset.card_image_of_injective _ ino,(B.star _ (mdeep c)).2.1] at bound
    have x:=C.high c;change (neighbors D.labels.1 (C.site c)).card≤counts w c+3 at bound;omega
  have total:(∑ c:Fin 3,counts w c)=10:=by
    have grouped := Finset.card_eq_sum_card_fiberwise
      (f:=w) (s:=Finset.univ) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)
    simpa only [counts,Finset.card_univ,Fintype.card_fin] using grouped.symm
  rw [Fin.sum_univ_three] at total
  intro c
  have h0:=high 0;have h1:=high 1;have h2:=high 2
  rcases (show ∀ c : Fin 3, c=0 ∨ c=1 ∨ c=2 by decide) c with rfl | rfl | rfl <;> omega
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High
