module

public import DiskCovering.N30.Lower.Classification.B17Profile.Six.Word

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile
open Marked.SeventeenProfile (nine_six_only)
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (core_card layer)
open SevenArc.SeventeenProfile (nine_ear_free)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.Classification.TwoFanTours
open scoped BigOperators Classical
noncomputable section

def boundaryIndex (j : Fin 3) : Fin 9 := ⟨(3*(j.val+1))%9,Nat.mod_lt _ (by decide)⟩

private def slot (j : Fin 3) : Fin 9 := ⟨3*j.val+2,by omega⟩

private theorem run_slot : ∀ j : Fin 3, run (slot j)=j := by decide

private theorem rot_slot : ∀ j : Fin 3, finRotate 9 (slot j)=boundaryIndex j := by decide

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (size : P.size=9)

structure Regular where
  base : Fin P.size
  site : Fin 3→Fin M.diagram.m
  injective : Function.Injective site
  rim : ∀ i : Fin 9,(P.insideFace (index size base i)).val=
    {vertex P size base i,vertex P size base (finRotate 9 i),site (run i)}
  junction : ∀ j : Fin 3,∃ f : M.diagram.Face,
    f.val={site j,site (finRotate 3 j),vertex P size base (boundaryIndex j)}
  central : ∃ f : M.diagram.Face,f.val={site 0,site 1,site 2} ∧ f.val=deepSites M.diagram.center

theorem canonical_of_colored {f : M.diagram.Face} (H : Colored M P f)
    (fd : f.val=deepSites M.diagram.center)
    (cap : ∀ v∈f.val,(Finset.univ.filter fun i=>H.apex i=v).card≤3) : Nonempty (Regular M P size) := by
  let D:=M.diagram
  obtain ⟨b,switched⟩:=change_exists H size cap
  let x:=H.apex b
  let z:=H.apex ((finRotate P.size).symm b)
  have xz : x≠z:=switched
  have notTwo : ¬f.val⊆{x,z}:=by
    intro sub
    have h:=Finset.card_le_card sub
    rw [f.card,Finset.card_pair xz] at h
    omega
  obtain ⟨y,fy,out⟩:=Finset.not_subset.mp notTwo
  have yx : y≠x:=fun e=>out (e.symm ▸ Finset.mem_insert_self x {z})
  have yz : y≠z:=fun e=>out (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
  have fx:=H.deep b
  have fz:=H.deep ((finRotate P.size).symm b)
  have labels:=face_vertices_of_three D.normalizedCover f yx.symm xz yz fx fy fz
  let lab:=fun j : Fin 3=>if j=0 then x else if j=1 then y else z
  have inj : Function.Injective lab:=by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [lab,xz,xz.symm,yx,yx.symm,yz,yz.symm]
  let val:=fun i : Fin 9=>H.apex (index size b i)
  let w:=fun i : Fin 9=>if val i=x then (0:Fin 3) else if val i=y then 1 else 2
  have id (i : Fin 9) : lab (w i)=val i:=by
    have h:=H.deep (index size b i)
    rw [labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at h
    change val i=x ∨ val i=y ∨ val i=z at h
    rcases h with e|e|e <;> simp [lab,w,e,yx,yz.symm,xz.symm]
  have lim : Limited w:=by
    intro k
    have labelmem : lab k∈f.val:=by fin_cases k <;> simp [lab,labels]
    let A:=Finset.univ.filter (fun i=>w i=k)
    have sub : A.image (index size b)⊆Finset.univ.filter (fun p=>H.apex p=lab k):=by
      intro p hp; obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(id i).symm.trans (congrArg lab (Finset.mem_filter.mp hi).2)⟩
    have c:=(Finset.card_le_card sub).trans (cap _ labelmem)
    rwa [Finset.card_image_of_injective _ (index_injective size b)] at c
  have transitions : Separate w:=by
    intro i j diff e
    have v : ({val i,val (finRotate 9 i)}:Finset _)={val j,val (finRotate 9 j)}:=by
      simpa only [Finset.image_insert,Finset.image_singleton,id] using congrArg (Finset.image lab) e
    have ne : val i≠val (finRotate 9 i):=fun h=>diff (inj ((id i).trans (h.trans (id _).symm)))
    simp only [val,index_next] at v ne
    exact index_injective size b (unique_transition H fd ne v)
  have zero : index size b 0=b:=by simp [index]
  have eight : index size b 8=(finRotate P.size).symm b:=by
    apply (finRotate P.size).injective
    rw [←index_next,Equiv.apply_symm_apply]
    exact zero
  have h0 : w 0=0:=by simp [w,val,zero,x]
  have h8 : w 8=2:=by
    have hnx : val 8≠x:=by dsimp only [val,x]; rw [eight]; exact switched.symm
    have hny : val 8≠y:=by dsimp only [val]; rw [eight]; exact yz.symm
    dsimp only [w]; rw [ite_eq_right hnx,ite_eq_right hny]
  have word:=rigid h0 h8 lim transitions
  have apex (i : Fin 9) : H.apex (index size b i)=lab (run i):=(id i).symm.trans (congrArg lab (word i))
  refine ⟨⟨b,lab,inj,?_,?_,⟨f,?_,fd⟩⟩⟩
  · intro i
    rw [H.labels,apex]
    simp only [vertex,index_next]
  · intro j
    let k : Fin 9:=slot j
    have k0 : run k=j:=run_slot j
    have k1 : finRotate 9 k=boundaryIndex j:=rot_slot j
    have k2 : run (boundaryIndex j)=finRotate 3 j:=by fin_cases j <;> decide
    have hx:=port_affinity H fd (index size b k)
    have hy:=port_affinity H fd (index size b (boundaryIndex j))
    have d0:=H.deep (index size b k)
    have d1:=H.deep (index size b (boundaryIndex j))
    rw [apex,k0] at hx d0
    rw [←index_next,k1] at hx
    rw [apex,k2] at hy d1
    have ne : j≠finRotate 3 j:=by fin_cases j <;> decide
    have adj:=DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f (inj.ne ne) d0 d1
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points
      adj hy.1 (DiskCovering.N30.Lower.Classification.TwoDeepEdge.symmetry hx.2)
  · simpa [lab] using labels

theorem canonical (hm : M.diagram.m=29) (hb : M.diagram.B=17) : Nonempty (Regular M P size) := by
  let D:=M.diagram
  obtain ⟨f,fd,six⟩:=nine_six_only M hm hb P size
  obtain ⟨hall,_,T,_,cnt,_,_,_⟩:=DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.physical M hm hb
  have st:=T.size_eq_shell_card.trans P.size_eq_shell_card.symm
  have fc : (layer D (interiorSites D.center) 3).card=13:=by dsimp only [D]; rw [core_card,←hall]; omega
  have free:=nine_ear_free M hm hb P size
  let thirdVertex:=fun i=>Path.SeventeenProfile.third M P hall free i
  let H : Colored M P f:=
    ⟨fun i=>(thirdVertex i).choose,fun i=>(thirdVertex i).choose_spec.2,fun i=>fd.symm ▸ (thirdVertex i).choose_spec.1⟩
  have cap:=quota H fd hall free fc size six
  exact canonical_of_colored M P size H fd cap

end
end DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile
