module

public import DiskCovering.N30.Lower.B15.PositiveCells.FourRim
meta import DiskCovering.N30.Lower.B15.PositiveCells.FourRim

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.FourCensus
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

def triple : Fin 4→Fin 4×Fin 4×Fin 4 := ![(1,2,3),(0,2,3),(0,1,3),(0,1,2)]
def tripleAt (b : Fin 4→Bool) (k : Fin 4) := b (triple k).1 && b (triple k).2.1 && b (triple k).2.2
def graphAt (g : Fin 6→Bool) (a b : Fin 4) := (List.finRange 6).any fun k=>
  g k && decide (pair k=(a,b) ∨ pair k=(b,a))
def closedAt (g : Fin 6→Bool) (k : Fin 4) :=
  let t:=triple k
  graphAt g t.1 t.2.1 && graphAt g t.2.1 t.2.2 && graphAt g t.2.2 t.1
def edgeNumber (g : Fin 6→Bool) : ℕ := ∑ j,if g j then 1 else 0
def triangleNumber (g : Fin 6→Bool) : ℕ := ∑ j,if closedAt g j then 1 else 0

/-- The paw uses the three-cycle 012 and the tail 03. The diamond adds
23 and has the two faces 012 and 023 on the same diagonal. -/
def mother (diamond : Bool) (i j : Fin 4) :=
  graphAt (fun k=>if diamond then decide (k≠4) else decide (k.val≤3)) i j

private theorem triangle_row : ∀ b : Fin 4→Bool,(∃ i,b i=false) →
    (if multiplicity b=3 then 1 else 0 : ℕ)=∑ i,if tripleAt b i then 1 else 0 := by decide +kernel

private theorem triples_distinct : ∀ j,let t:=triple j
    t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2 := by decide +kernel

private theorem pair_list : ∀ a b : Fin 4,a≠b→∃ k,pair k=(a,b) ∨ pair k=(b,a) := by decide +kernel

set_option maxRecDepth 12000 in
private theorem graph_shapes : ∀ g : Fin 6→Bool,4≤edgeNumber g → edgeNumber g≤5 → 0<triangleNumber g →
    triangleNumber g=(if edgeNumber g=4 then 1 else 2) ∧
    ∃ rename : Fin 4→Fin 4,Function.Bijective rename ∧
      ∀ i j,graphAt g (rename i) (rename j)=mother (decide (edgeNumber g=5)) i j := by native_decide

noncomputable section
open scoped Classical
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (v : Fin 4 ↪ Fin D.m)

def graph (i : Fin 6) := decide (i∈edges D v)

theorem graph_at (i j : Fin 4) : graphAt (graph D v) i j=true ↔ VoronoiAdjacent D.center (v i) (v j) := by
  simp only [graphAt,List.any_eq_true,Bool.and_eq_true,graph,decide_eq_true_eq]
  constructor
  · rintro ⟨k,_,hk,eqn|eqn⟩
    all_goals
      have edge:=(Finset.mem_filter.mp hk).2
      rw [eqn] at edge
    · exact edge
    · exact Classification.TwoDeepEdge.symmetry edge
  · intro adj
    obtain ⟨k,eqn|eqn⟩:=pair_list i j (fun h=>adj.1 (congrArg v h))
    · exact ⟨k,by simp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [eqn] using adj⟩,Or.inl eqn⟩
    · exact ⟨k,by simp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [eqn] using Classification.TwoDeepEdge.symmetry adj⟩,Or.inr eqn⟩

private theorem triple_sum (deep : ∀ i,v i∈deepSites D.center) (k : Fin 4) :
    (∑ f∈core D,if tripleAt (onFace D v f) k then 1 else 0 : ℕ)=
    if closedAt (graph D v) k then 1 else 0 := by
  let t:=triple k
  let a:=v t.1;let b:=v t.2.1;let c:=v t.2.2
  obtain ⟨ab',ac',bc'⟩:=triples_distinct k
  have ab : a≠b:=v.injective.ne ab'
  have ac : a≠c:=v.injective.ne ac'
  have bc : b≠c:=v.injective.ne bc'
  have ck : closedAt (graph D v) k=true ↔ VoronoiAdjacent D.center a b ∧
      VoronoiAdjacent D.center b c ∧ VoronoiAdjacent D.center c a:=by
    simp only [closedAt,Bool.and_eq_true,graph_at, t,a,b,c,and_assoc]
  let F:=(core D).filter (fun f=>tripleAt (onFace D v f) k)
  have mem (f : D.Face) : f∈F ↔ a∈f.val ∧ b∈f.val ∧ c∈f.val:=by
    simp only [F,Finset.mem_filter,tripleAt,onFace,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
    exact ⟨And.right,fun h=>⟨at_deep D (deep _) h.1,h⟩⟩
  rw [←Finset.card_filter]
  change F.card=_
  by_cases closed : closedAt (graph D v) k=true
  · obtain ⟨abg,bcg,cag⟩:=ck.mp closed
    obtain ⟨f,hf⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
      D.prepared.private_points abg bcg cag
    have single : F={f}:=by
      ext h
      rw [mem,Finset.mem_singleton]
      constructor
      · rintro ⟨ha,hb,hc⟩
        exact Subtype.ext ((h.eq_three_members ab ac bc ha hb hc).trans hf.symm)
      · rintro rfl;rw [hf];simp
    simp [single,closed]
  · have vacant : F=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f h
      obtain ⟨ha,hb,hc⟩:=(mem f).mp h
      exact closed (ck.mpr ⟨Classification.NineShellEars.face_adjacent D f ab ha hb,Classification.NineShellEars.face_adjacent D f bc hb hc,
        Classification.NineShellEars.face_adjacent D f ac.symm hc ha⟩)
    simp [vacant,closed]

theorem triangle_count (deep : ∀ i,v i∈deepSites D.center) :
    triangleNumber (graph D v)=count D v 3 := by
  have r:=Finset.sum_congr (s₁:=core D) rfl
    (fun f _=>triangle_row (onFace D v f) (not_all D v f))
  rw [Finset.sum_comm] at r
  simp_rw [triple_sum D v deep] at r
  simpa only [count,Finset.card_filter,triangleNumber] using r.symm

/-- Counts and an original naming of each of the three allowed four-deep
cores, before transport by the cyclic shell labels. -/
structure MotherProfile extends Profile D v where
  rename : Fin 4 ≃ Fin 4
  graph_eq : ∀ i j,VoronoiAdjacent D.center (v (rename i)) (v (rename j)) ↔
    mother (decide ((edges D v).card=5)) i j=true
  options : ((edges D v).card=4 ∧ count D v 3=1 ∧ count D v 0=0 ∧ (∑ i,(neighbors D.center (v i)).card)=24) ∨
    ((edges D v).card=5 ∧ count D v 3=2 ∧ count D v 0=0 ∧ (∑ i,(neighbors D.center (v i)).card)=25) ∨
    ((edges D v).card=5 ∧ count D v 3=2 ∧ count D v 0=1 ∧ (∑ i,(neighbors D.center (v i)).card)=24)

theorem mothers {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15) (hN : M.count=30)
    (P : Data M.diagram.center (originalBlock M.root)) (size : P.size=11) :
    ∃ v : Fin 4 ↪ Fin M.diagram.m,Nonempty (MotherProfile M.diagram v) := by
  obtain ⟨v,A⟩:=physical M hB hN P size
  have deep (i : Fin 4) : v i∈deepSites M.diagram.center:=A.whole ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have edges_eq : edgeNumber (graph M.diagram v)=(edges M.diagram v).card:=by
    simp only [edgeNumber,graph,decide_eq_true_eq,←Finset.card_filter];simp
  have ht:=triangle_count M.diagram v deep
  have pos:=has_triangle M P v A size
  have shape:=graph_shapes (graph M.diagram v)
  rw [edges_eq,ht] at shape
  obtain ⟨kind,rename,hperm,net⟩:=shape A.edge_count.1 A.edge_count.2 pos
  let e:=Equiv.ofBijective rename hperm
  have high : 24≤∑ i,(neighbors M.diagram.center (v i)).card:=by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>A.high i)
  refine ⟨v,⟨⟨A,e,fun i j=>((graph_at M.diagram v _ _).symm.trans (by change graphAt (graph M.diagram v) (rename i) (rename j) = true ↔ _; rw [net i j])),?_⟩⟩⟩
  have inc:=A.incidence;obtain ⟨lo,hi⟩:=A.edge_count
  split_ifs at kind <;> omega

end
end DiskCovering.N30.Lower.B15.PositiveCells.FourCensus
