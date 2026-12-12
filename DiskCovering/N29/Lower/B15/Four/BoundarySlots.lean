module

public import DiskCovering.N29.Lower.B15.Four.WitnessRouted
public import DiskCovering.N29.Lower.B15.ClusterPayment

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock positiveOwners)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (inside)
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def boundarySides (G : FaceSet 14) (f : Finset (Fin 14)):=
  (f.powersetCard 2).filter (fun e=>(G.filter (fun g=>e⊆g)).card=1)

/-- Each actual outer slot pulls back to a distinct edge belonging to just
one source face. This uses the original patch incidence, including in the
presence of nonconsecutive shell diagonals. -/
theorem slot_bound (P : ShellPatch (positiveOwners d) Q D.labels.1) (cycle : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame P.size)
    {G : FaceSet 14} (b : Fin 14 ↪ Fin n) (same : G.image (fun f=>f.image b)=central D Q)
    (f : Finset (Fin 14)) : (slots P (f.image b)).card≤(boundarySides G f).card:=by
  let K:=slots P (f.image b)
  let edge:=fun i : Fin P.size=>(ends i).image P.vertices
  let back:=fun i : Fin P.size=>f.filter (fun x=>b x∈edge i)
  have iside (i : Fin P.size) : edge i={P.vertices i,P.vertices (finRotate P.size i)}:=by simp [edge,ends]
  have fore (i) (h : i∈K) : (back i).image b=edge i:=by
    have inside : P.inside i=f.image b:=(Finset.mem_filter.mp h).2
    have sub : edge i⊆f.image b:=inside ▸ edge_sub P i
    ext x
    constructor
    · intro xh;obtain ⟨a,am,rfl⟩:=Finset.mem_image.mp xh;exact (Finset.mem_filter.mp am).2
    · intro xh;obtain ⟨a,am,rfl⟩:=Finset.mem_image.mp (sub xh)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨am,xh⟩)
  have inject : Set.InjOn back K:=by
    intro i im j jm eq
    apply cycle.2.1
    apply Finset.image_injective P.vertices.injective
    change edge i=edge j
    rw [←fore i im,←fore j jm,eq]
  have member (i) (im : i∈K) : back i∈boundarySides G f:=by
    have c : (back i).card=2:=by
      rw [←Finset.card_image_of_injective (back i) b.injective,fore i im,iside]
      exact Finset.card_pair (P.vertices.injective.ne (cycle.1 i).1)
    have eblock : edge i∈onBlock (diskEdges D.labels.1) Q:=by
      have actual:=(Finset.mem_filter.mp (P.inside_mem i))
      have vm:=P.inside_edge i
      rw [iside]
      refine Finset.mem_filter.mpr ⟨mem_neighbors.mp (adjacent_of_face actual.1
        (P.vertices.injective.ne (cycle.1 i).1) vm.1 vm.2),?_⟩
      intro x hm
      rcases Finset.mem_insert.mp hm with hx|hx
      · exact hx.symm ▸ actual.2 vm.1
      · exact (Finset.mem_singleton.mp hx).symm ▸ actual.2 vm.2
    have phys:=P.incidence _ eblock
    have ring : edge i∈cyclicEdges P.vertices:=by
      rw [iside];exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [ite_eq_left ring] at phys
    have mapped : (G.filter (fun g=>back i⊆g)).image (fun g=>g.image b)=
        (central D Q).filter (fun g=>edge i⊆g):=by
      rw [←same,←fore i im]
      ext t
      simp only [Finset.mem_image,Finset.mem_filter]
      constructor
      · rintro ⟨g,⟨gg,inc⟩,rfl⟩
        exact ⟨⟨g,gg,rfl⟩,Finset.image_subset_image inc⟩
      · rintro ⟨⟨g,gg,rfl⟩,inc⟩
        refine ⟨g,⟨gg,?_⟩,rfl⟩
        intro z zm
        obtain ⟨a,ag,eq⟩:=Finset.mem_image.mp (inc (Finset.mem_image_of_mem _ zm))
        exact b.injective eq ▸ ag
    have cnt:=congrArg Finset.card mapped
    rw [Finset.card_image_of_injective _ (Finset.image_injective b.injective),phys] at cnt
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,c⟩,cnt⟩
  have target : K.image back⊆boundarySides G f:=by
    intro e h;obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp h;exact member i im
  have c:=Finset.card_le_card target
  rw [Finset.card_image_of_injOn inject] at c
  exact c

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness
