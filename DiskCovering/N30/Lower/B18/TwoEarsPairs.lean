module

public import DiskCovering.N30.Lower.B18.TwoEarsTen
public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Matching

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def directEdges : Finset (Fin P.size) :=
  Finset.univ.filter (fun i=>P.insideFace i∉shellTriangles M.diagram)

private theorem three_starts (k : ℕ) (hk : k=10) :
    ∀ i j t : Fin k,i≠j → i≠t → j≠t →
    4≤({i,j,t,finRotate k i,finRotate k j,finRotate k t} : Finset (Fin k)).card:=by
  subst k
  intro i j t ij it jt
  let u:=j-i
  let v:=t-i
  have ju : i+u=j:=by dsimp only [u];abel
  have tv : i+v=t:=by dsimp only [v];abel
  have z : u≠0:=fun h=>ij (by simpa only [h,add_zero] using ju)
  have z' : v≠0:=fun h=>it (by simpa only [h,add_zero] using tv)
  have diff : u≠v:=fun h=>jt (ju.symm.trans ((congrArg (fun w=>i+w) h).trans tv))
  have canonical : ∀ a b : Fin 10,a≠0 → b≠0 → a≠b →
      4≤({0,a,b,1,a+1,b+1} : Finset (Fin 10)).card:=by decide +kernel
  let S : Finset (Fin 10):={0,u,v,1,u+1,v+1}
  have bound : 4≤S.card:=canonical u v z z' diff
  have inj : Function.Injective (fun w : Fin 10=>i+w):=fun _ _ eq=>add_left_cancel eq
  rw [←Finset.card_image_of_injective S inj] at bound
  simpa only [S,Finset.image_insert,Finset.image_singleton,add_zero,←add_assoc,ju,tv,
    finRotate_apply] using bound

theorem at_most_two_edges (hk : P.size=10) (f : M.diagram.Face) :
    (Finset.univ.filter (fun i=>P.insideFace i=f)).card≤2:=by
  by_contra! more
  obtain ⟨i,j,t,hi,hj,ht,ij,it,jt⟩:=Finset.two_lt_card_iff.mp more
  let S : Finset (Fin P.size):={i,j,t,finRotate P.size i,finRotate P.size j,finRotate P.size t}
  have labels (u : Fin P.size) (e : u∈Finset.univ.filter (fun s=>P.insideFace s=f)) :
      P.vertex u∈f.val ∧ P.vertex (finRotate P.size u)∈f.val:=
    (Finset.mem_filter.mp e).2 ▸ Classification.B16Profile.SixteenProfile.Shell.rim_inside M P u
  have incl : S.image P.vertex⊆f.val:=by
    intro a ha
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp ha
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with h|h|h|h|h|h
    · rw [h]; exact (labels i hi).1
    · rw [h]; exact (labels j hj).1
    · rw [h]; exact (labels t ht).1
    · rw [h]; exact (labels i hi).2
    · rw [h]; exact (labels j hj).2
    · rw [h]; exact (labels t ht).2
  have count:=Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ P.vertex.injective,f.card] at count
  exact (by omega : ¬4≤S.card) (three_starts P.size hk i j t ij it jt)

theorem direct_count (size : P.size=10) :
    10≤(directEdges M P).card+2*(shellTriangles M.diagram).card:=by
  let S:=shellTriangles M.diagram
  let all:=(Finset.univ : Finset (Fin P.size))
  have cost:=Finset.sum_le_sum (s:=S) (fun f _=>at_most_two_edges M P size f)
  rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at cost
  have complementary:=Finset.card_filter_add_card_filter_not (s:=all) (fun i=>P.insideFace i∈S)
  change (all.filter (fun i=>P.insideFace i∈S)).card+(directEdges M P).card=all.card at complementary
  rw [show all.card=10 by dsimp only [all]; rw [Finset.card_univ, Fintype.card_fin, size]] at complementary
  dsimp only [S] at cost
  have key : (Finset.univ.filter (fun i : Fin P.size=>P.insideFace i∈shellTriangles M.diagram)).card+(directEdges M P).card=10 := complementary
  have cap : (Finset.univ.filter (fun i : Fin P.size=>P.insideFace i∈shellTriangles M.diagram)).card≤2*(shellTriangles M.diagram).card := by
    linarith only [cost]
  omega

theorem direct_inj (whole : originalBlock M.root=Q M.diagram) : Set.InjOn P.insideFace (directEdges M P) :=by
  intro i hi j hj eq
  have pi:=(Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole (Finset.mem_filter.mp hi).2).2
  have pj:=(Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole (Finset.mem_filter.mp hj).2).2
  rw [eq,pj] at pi
  have a : P.vertex i∈({P.vertex j,P.vertex (finRotate P.size j)} : Finset _):=by rw [pi];simp
  have b : P.vertex (finRotate P.size i)∈({P.vertex j,P.vertex (finRotate P.size j)} : Finset _):=by rw [pi];simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at a b
  rcases a with l|l
  · exact P.vertex.injective l
  rcases b with r|r
  · have side:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P i
    rw [l,r] at side
    exact False.elim (rim_no_reverse (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P j) side)
  · exact (finRotate P.size).injective (P.vertex.injective r)

end
end DiskCovering.N30.Lower.B18.TwoEars
