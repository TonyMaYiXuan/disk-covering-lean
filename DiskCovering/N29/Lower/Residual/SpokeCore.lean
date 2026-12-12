module

public import DiskCovering.N29.Lower.Residual.SpokeCollar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
meta import DiskCovering.N29.Lower.Residual.SpokeCollar

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
open DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators

def deepLinks : Finset (Finset Site) :=
  (Finset.univ.image (fun k : Fin 3 => ({deep k.val,deep (k.val+1)}:Finset Site))) ∪
    Finset.univ.biUnion (fun j : Fin 9 => ({{deep (j.val/3),shell j},
      {deep (j.val/3),shell (j+1)}} : Finset (Finset Site)))
def shellLinks : Finset (Finset Site) := Finset.univ.image
  (fun j : Fin 9 => ({shell j,shell (j+1)} : Finset Site))
def fixedCore : Finset (Finset Site) :=
  insert centralTriangle (Finset.univ.image portTriangle ∪ Finset.univ.image fanTriangle)

theorem deep_link_count : deepLinks.card=15 := by native_decide
theorem from_links : ∀ f : ↥fixedCore,∃ a b c : Site,f.val={a,b,c} ∧
    ({a,b}:Finset Site)∈deepLinks∪shellLinks ∧ ({b,c}:Finset Site)∈deepLinks∪shellLinks ∧
    ({c,a}:Finset Site)∈deepLinks∪shellLinks := by native_decide
theorem core_eq : ∀ m,core m=fixedCore∪Finset.univ.image (supportTriangle (assigned m)) := by native_decide
theorem shell_distinct : ∀ j : Fin 9,shell j≠shell (j+1) := by native_decide

noncomputable section
open scoped Classical

theorem owner_labels {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (l : Site ≃ Fin n) (rim : D.labels.2=mappedRim l) :
    Finset.univ.image (fun t : I => l (ownerSlot t))=positiveOwners d := by
  calc
    _ = (mappedRim l).image Prod.fst := by simp [mappedRim,Finset.image_image,Function.comp_def]
    _ = (PairLabels D.owner).image Prod.fst := by rw [←rim,D.listed.2.2]
    _ = _ := by simpa [PairLabels,Finset.image_image,Function.comp_def] using D.listed.2.1

/-- Irredundancy at one actual approximant makes every surviving
three-clique a face of the same labelled diagram. -/
theorem clique_face {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {a b c : Fin n}
    (ab : ({a,b}:Finset (Fin n))∈diskEdges D.labels.1)
    (bc : ({b,c}:Finset (Fin n))∈diskEdges D.labels.1)
    (ca : ({c,a}:Finset (Fin n))∈diskEdges D.labels.1) : ({a,b,c}:Finset (Fin n))∈D.labels.1 := by
  obtain ⟨_,_,_,e,C,ha,small,hF,_⟩ := D.incidences.recurs 1 zero_lt_one
  rw [←hF,normalized_edges C ha.normalized small] at ab bc ca
  rw [←hF]
  exact Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces ha.normalized ha.privatePoints
    ((pair_mem_voronoiEdges_iff _ _ _).mp ab) ((pair_mem_voronoiEdges_iff _ _ _).mp bc)
    ((pair_mem_voronoiEdges_iff _ _ _).mp ca)

theorem physical_of_links {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (m : Mark) (l : Site ≃ Fin n) (rim : D.labels.2=mappedRim l)
    (noOOO : ∀ f∈D.labels.1,¬ f⊆positiveOwners d)
    (deepEdges : ∀ edge∈deepLinks,edge.image l∈diskEdges D.labels.1)
    (outside : ∀ j,(supportTriangle (assigned m) j).image l∈D.labels.1) :
    Nonempty (PhysicalCollar D.labels l.toEmbedding) := by
  have link (edge : Finset Site) (he : edge∈deepLinks∪shellLinks) : edge.image l∈diskEdges D.labels.1 := by
    rcases Finset.mem_union.mp he with hd | hs
    · exact deepEdges edge hd
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
      refine Finset.mem_biUnion.mpr ⟨_,outside j,Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
      · exact Finset.image_subset_image (by simp [supportTriangle,Finset.insert_subset_iff])
      · rw [Finset.card_image_of_injective _ l.injective]
        simp [shell_distinct]
  apply physical_collar D m l rim (owner_labels D l rim) noOOO
  intro f hf
  rw [core_eq] at hf
  rcases Finset.mem_union.mp hf with fixed | out
  · obtain ⟨a,b,c,hf,ab,bc,ca⟩ := from_links (⟨f,fixed⟩ : ↥fixedCore)
    change f = {a,b,c} at hf
    rw [hf]
    have ab' := link _ ab
    have bc' := link _ bc
    have ca' := link _ ca
    simp only [Finset.image_insert,Finset.image_singleton] at ab' bc' ca' ⊢
    exact clique_face D ab' bc' ca'
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp out
    exact outside j

private def cutSpan (c : Fin 10→ℕ) (j : Fin 9) := c j.succ-c j.castSucc

private theorem cut_prefix (c : Fin 10→ℕ) (start : c 0=0)
    (forward : ∀ j : Fin 9,c j.castSucc≤c j.succ) :
    ∀ k (hk : k≤9), (∑ i ∈ Finset.range k,cutSpan c ⟨i%9,Nat.mod_lt _ (by decide)⟩) =
      c ⟨k,by omega⟩ := by
  intro k
  induction k with
  | zero => intro _; simpa using start.symm
  | succ k ih =>
    intro hk
    have hk9 : k<9 := by omega
    let i : Fin 9 := ⟨k,hk9⟩
    have pos := forward i
    rw [Finset.sum_range_succ,ih (by omega)]
    simp only [Nat.mod_eq_of_lt hk9,cutSpan]
    change c i.castSucc+(c i.succ-c i.castSucc)=c i.succ
    omega

/-- The marking is selected by the observed unwrapped supporter positions.
For a nonempty fan at every port and two or more sides at every ordinary
shell site, the sum of the excesses over the minimum is two. -/
theorem physical_of_support_cuts {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (l : Site ≃ Fin n) (rim : D.labels.2=mappedRim l)
    (noOOO : ∀ f∈D.labels.1,¬ f⊆positiveOwners d)
    (deepEdges : ∀ edge∈deepLinks,edge.image l∈diskEdges D.labels.1)
    (c : Fin 10→ℕ) (start : c 0=0) (finish : c 9=17)
    (ordered : ∀ j : Fin 9,c j.castSucc+baseline j≤c j.succ)
    (outside : ∀ j : Fin 9,({shell j,shell (j+1),outer (c j.succ)} : Finset Site).image l∈D.labels.1) :
    Nonempty (PhysicalCollar D.labels l.toEmbedding) := by
  have up (j : Fin 9) : c j.castSucc≤c j.succ := by have := ordered j; omega
  have low (j : Fin 9) : baseline j≤cutSpan c j := by dsimp [cutSpan]; have := ordered j; omega
  have pre := cut_prefix c start up
  have total : (∑ j,cutSpan c j)=17 := by
    calc
      _ = ∑ j : Fin 9,cutSpan c ⟨j.val%9,Nat.mod_lt _ (by decide)⟩ := by
        apply Finset.sum_congr rfl; intro i _; simp [Nat.mod_eq_of_lt i.isLt]
      _ = _ := (Fin.sum_univ_eq_sum_range _ _).trans ((pre 9 le_rfl).trans finish)
  obtain ⟨m,hm⟩ := exists_mark_of_two low total
  have starts (j : Fin 9) : shellStart (assigned m) j=c j.castSucc := by
    have eq : assigned m=cutSpan c := funext (fun i => (hm i).symm)
    rw [eq]
    change (∑ k : Fin 9,if k.val<j.val then cutSpan c k else 0)=_
    calc
      _ = ∑ k : Fin 9,if k.val<j.val then cutSpan c ⟨k.val%9,Nat.mod_lt _ (by decide)⟩ else 0 := by
        apply Finset.sum_congr rfl; intro k _; simp [Nat.mod_eq_of_lt k.isLt]
      _ = ∑ k ∈ Finset.range 9,if k<j.val then cutSpan c ⟨k%9,Nat.mod_lt _ (by decide)⟩ else 0 :=
        Fin.sum_univ_eq_sum_range (fun k => if k < j.val then cutSpan c ⟨k % 9, Nat.mod_lt _ (by decide)⟩ else 0) 9
      _ = ∑ k ∈ Finset.range j.val,cutSpan c ⟨k%9,Nat.mod_lt _ (by decide)⟩ := by
        rw [←Finset.sum_filter]
        congr 1; ext k; simp; omega
      _ = _ := pre _ j.isLt.le
  apply physical_of_links D m l rim noOOO deepEdges
  intro j
  have endEq : shellStart (assigned m) j+assigned m j=c j.succ := by
    rw [starts,←hm j,cutSpan]; have := up j; omega
  simpa only [supportTriangle,endEq] using outside j

end
end DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
