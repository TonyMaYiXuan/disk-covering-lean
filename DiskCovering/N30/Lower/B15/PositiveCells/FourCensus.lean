module

public import DiskCovering.N30.Lower.B15.PositiveCells.ResidualRows
public import DiskCovering.N30.Lower.Classification.B17Profile.InnerEdge
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.FourCensus
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry
open scoped BigOperators

def pair : Fin 6→Fin 4×Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def multiplicity (b : Fin 4→Bool) : ℕ := ∑ i,if b i then 1 else 0
def intersections (b : Fin 4→Bool) : ℕ := ∑ j : Fin 6,if b (pair j).1 && b (pair j).2 then 1 else 0

private theorem rules : (∀ j,(pair j).1≠(pair j).2) ∧
    (∀ i j : Fin 4,i≠j → ∃ k,pair k=(i,j) ∨ pair k=(j,i)) ∧
    (∀ b : Fin 4→Bool,(∃ i,b i=false) →
      multiplicity b+(if multiplicity b=0 then 1 else 0)+(if multiplicity b=3 then 1 else 0)=1+intersections b) := by
  decide +kernel

private theorem balance_row : ∀ b : Fin 4→Bool,(∃ i,b i=false) →
    1+2*(if multiplicity b=3 then 1 else 0)=(if multiplicity b=0 then 1 else 0)+
      (if multiplicity b=1 then 1 else 0)+intersections b := by
  decide +kernel

noncomputable section
open scoped Classical
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (v : Fin 4 ↪ Fin D.m)

def core := layer D (interiorSites D.center) 3
def onFace (f : D.Face) (i : Fin 4) := decide (v i∈f.val)
def edges : Finset (Fin 6) := Finset.univ.filter fun k=>VoronoiAdjacent D.center (v (pair k).1) (v (pair k).2)
def count (a : ℕ) := ((core D).filter (fun f=>multiplicity (onFace D v f)=a)).card

theorem not_all (f : D.Face) : ∃ i,onFace D v f i=false := by
  by_contra! H
  have sub : Finset.univ.image v⊆f.val:=by
    intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    simpa [onFace] using H i
  have len:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ v.injective,Finset.card_univ,Fintype.card_fin,D.face_card] at len
  omega

private theorem paid_pair (deep : ∀ i,v i∈deepSites D.center) (k : Fin 6) :
    (∑ f∈core D,if onFace D v f (pair k).1 && onFace D v f (pair k).2 then 1 else 0 : ℕ)=
      if k∈edges D v then 2 else 0 := by
  let a:=v (pair k).1
  let b:=v (pair k).2
  have ne : a≠b:=v.injective.ne (rules.1 k)
  let F:=Finset.univ.filter (fun f : D.Face=>a∈f.val ∧ b∈f.val)
  have same : (core D).filter (fun f=>onFace D v f (pair k).1 && onFace D v f (pair k).2)=F:=by
    ext f
    simp only [Finset.mem_filter,F,Finset.mem_univ,true_and,Bool.and_eq_true,onFace,decide_eq_true_eq]
    exact ⟨And.right,fun h=>⟨at_deep D (deep (pair k).1) h.1,h⟩⟩
  rw [←Finset.card_filter,same]
  by_cases adj : VoronoiAdjacent D.center a b
  · have ok : k∈edges D v:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩
    rw [ite_eq_left ok]
    exact interior_pair_faces_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp (deep _)).1) adj
  · have no : k∉edges D v:=fun hk=>adj (Finset.mem_filter.mp hk).2
    rw [ite_eq_right no]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have h:=(Finset.mem_filter.mp hf).2
    exact adj (Classification.NineShellEars.face_adjacent D f ne h.1 h.2)

private theorem paid_star (deep : ∀ i,v i∈deepSites D.center) (i : Fin 4) :
    (∑ f∈core D,if onFace D v f i then 1 else 0 : ℕ)=(neighbors D.center (v i)).card := by
  rw [←Finset.card_filter,←star_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp (deep i)).1)]
  apply congrArg Finset.card
  ext f
  simp only [onFace,Finset.mem_filter,mem_star,decide_eq_true_eq]
  exact ⟨And.right,fun h=>⟨at_deep D (deep i) h,h⟩⟩

private theorem all_pairs (deep : ∀ i,v i∈deepSites D.center) :
    (∑ f∈core D,intersections (onFace D v f))=2*(edges D v).card:=by
  unfold intersections
  rw [Finset.sum_comm]
  simp_rw [paid_pair D v deep]
  calc
    _ = ∑ i : Fin 6,if i∈edges D v then 2*(1:ℕ) else 2*0 := by simp
    _ = 2*(edges D v).card := by simp only [←mul_ite,←Finset.mul_sum,←Finset.card_filter];simp

/-- Count each actual triangular face once, its deep vertices once, and
each deep pair on it once. Interior deep edges have exactly two faces. -/
theorem ledger (deep : ∀ i,v i∈deepSites D.center) :
    (∑ i,(neighbors D.center (v i)).card)+count D v 0+count D v 3=
      (core D).card+2*(edges D v).card := by
  have row:=Finset.sum_congr (s₁:=core D) rfl (fun f _=>rules.2.2 (onFace D v f) (not_all D v f))
  simp only [Finset.sum_add_distrib] at row
  have verts : (∑ f∈core D,multiplicity (onFace D v f))=∑ i,(neighbors D.center (v i)).card:=by
    unfold multiplicity
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=>paid_star D v deep i)
  rw [verts,all_pairs D v deep] at row
  simp only [count,Finset.card_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at row ⊢
  exact row

theorem balance (deep : ∀ i,v i∈deepSites D.center) :
    (core D).card+2*count D v 3=count D v 0+count D v 1+2*(edges D v).card := by
  have row:=Finset.sum_congr (s₁:=core D) rfl
    (fun f _=>balance_row (onFace D v f) (not_all D v f))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,all_pairs D v deep,Finset.sum_const,smul_eq_mul,mul_one] at row
  simpa only [count,Finset.card_filter] using row

theorem at_most_five : (edges D v).card≤5 := by
  by_contra! h
  have card : (edges D v).card=Fintype.card (Fin 6):=le_antisymm (edges D v).card_le_univ (by simp; omega)
  have all:=(edges D v).card_eq_iff_eq_univ.mp card
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.no_four_clique D.normalizedCover D.prepared.private_points v
  intro i j ne
  obtain ⟨k,hk|hk⟩:=rules.2.1 i j ne
  all_goals
    have m : k∈edges D v:=by rw [all];exact Finset.mem_univ _
    have adj:=(Finset.mem_filter.mp m).2
    rw [hk] at adj
  · exact adj
  · exact Classification.TwoDeepEdge.symmetry adj

structure Profile (v : Fin 4 ↪ Fin D.m) : Prop where
  whole : Finset.univ.image v=deepSites D.center
  size : (core D).card=17
  high : ∀ i,6≤(neighbors D.center (v i)).card
  edge_count : 4≤(edges D v).card ∧ (edges D v).card≤5
  face_balance : 17+2*count D v 3=count D v 0+count D v 1+2*(edges D v).card
  incidence : (∑ i,(neighbors D.center (v i)).card)+count D v 0+count D v 3=17+2*(edges D v).card

/-- The four deep vertices keep their actual names and neighbor sets.
An acyclic graph on them cannot pay their total degree. -/
theorem physical {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15) (hN : M.count=30)
    (P : Data M.diagram.center (originalBlock M.root)) (size : P.size=11) :
    ∃ v : Fin 4 ↪ Fin M.diagram.m, Profile M.diagram v := by
  have hm:=M.same_count
  have full : originalBlock M.root=interiorSites M.diagram.center:=Classification.ShortCaps.fifteen_block M hB (by omega)
  have own:=owner_partition M.diagram
  have eq : (originalBlock M.root).card=15:=by rw [full];have := M.same_count;omega
  have deep : deepSites M.diagram.center⊆originalBlock M.root:=by rw [full];exact Finset.sdiff_subset
  have dep:=Classification.TwoFanAttachments.internal_deep_count M.diagram M.root deep P
  have four : (deepSites M.diagram.center).card=4:=by omega
  let v:=(deepSites M.diagram.center).orderEmbOfFin four
  let inj:=v.toEmbedding
  have sites (i : Fin 4) : inj i∈deepSites M.diagram.center:=(deepSites M.diagram.center).orderEmbOfFin_mem four i
  have high0 : ∀ z∈deepSites (Classification.MinimumStress.original M).val.center,
      6≤(neighbors (Classification.MinimumStress.original M).val.center z).card:=
    fun _ hz=>DiskCovering.N30.Lower.B15.PositiveCells.ResidualRows.high_deep M P full hB (by omega) size hz
  rw [M.trace_initial] at high0
  have high (i : Fin 4) := high0 _ (sites i)
  have faces:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count M.diagram.normalizedCover M.root M.deep deep (by omega) P
  have total : (core M.diagram).card=17:=by
    rw [core,core_card,←full]
    omega
  have sum:=ledger M.diagram inj sites
  rw [total] at sum
  have lo : 24≤∑ i,(neighbors M.diagram.center (inj i)).card:=by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>high i)
  exact ⟨inj,⟨(deepSites M.diagram.center).image_orderEmbOfFin_univ four,total,high,⟨by omega,at_most_five M.diagram inj⟩,total ▸ balance M.diagram inj sites,sum⟩⟩

end
end DiskCovering.N30.Lower.B15.PositiveCells.FourCensus
