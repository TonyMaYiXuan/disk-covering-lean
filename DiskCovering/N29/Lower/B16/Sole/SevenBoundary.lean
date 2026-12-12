module

public import DiskCovering.N29.Lower.B16.Sole.OrderedPatch
public import DiskCovering.N29.Lower.B16.Sole.NineFaces
meta import DiskCovering.N29.Lower.B16.Sole.OrderedPatch
meta import DiskCovering.N29.Lower.B16.Sole.NineFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open scoped BigOperators
def hits {m : ℕ} (H : Finset (Fin m)) (z : Fin m) := H.filter (fun i=>z∈ends i)
private theorem path {m : ℕ} (s : m=12) (H : Finset (Fin m)) (six : H.card=6)
    (few : (H.biUnion ends).card≤7) :
    ∃ z, z≠opposite z ∧ (hits H z).card=1 ∧ (hits H (opposite z)).card=1 := by
  subst m
  exact (by native_decide : ∀ S : Finset (Fin 12),S.card=6 → (S.biUnion ends).card≤7 →
    ∃ z,z≠opposite z ∧ (hits S z).card=1 ∧ (hits S (opposite z)).card=1) H six few

noncomputable section
open scoped Classical
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable (P : ShellPatch (positiveOwners d) Q D.labels.1)

theorem seven (sz : P.size=12) (noDiam : ∀ i,P.vertices (opposite i)∉neighbors D.labels.1 (P.vertices i))
    {x : Fin n} (C : Circle D Q x) (degree : (neighbors D.labels.1 x).card=7) :
    cells P (stars D Q x) 1≠6 := by
  let G:=stars D Q x
  let H:=Finset.univ.filter (fun i : Fin P.size=>x∈P.inside i)
  let B:=H.image P.inside
  have gm : G.card=7:=C.star.2.1.trans degree
  have xm : x∈Q\shell Q (positiveOwners d) D.labels.1:=C.sole.symm ▸ Finset.mem_singleton_self x
  have away (i : Fin P.size) : x≠P.vertices i := by
    intro eq
    apply (Finset.mem_sdiff.mp xm).2
    change x∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [eq,←P.vertex_set]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have sm {i : Fin P.size} (h : i∈H) : P.inside i∈G:=Finset.mem_filter.mpr ⟨P.inside_mem i,(Finset.mem_filter.mp h).2⟩
  have unique (i : Fin P.size) (h : i∈H) : (slots P (P.inside i)).card=1:=by
    have lo:=Finset.card_pos.mpr (show (slots P (P.inside i)).Nonempty from ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,rfl⟩⟩)
    have hi:=(counts P sz x (Finset.mem_sdiff.mp xm).2 (P.inside_mem i)).2 (Finset.mem_filter.mp h).2
    change (slots P (P.inside i)).card≤1 at hi
    omega
  have inj : Set.InjOn P.inside H:=by
    intro i im j _ eq
    apply Finset.card_le_one.mp (unique i im).le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,rfl⟩) j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,eq.symm⟩
  have identified : B=G.filter (fun f=>arity P f=1):=by
    ext f
    constructor
    · rintro m
      obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp m
      exact Finset.mem_filter.mpr ⟨sm im,unique i im⟩
    · intro m
      obtain ⟨fg,a⟩:=Finset.mem_filter.mp m
      obtain ⟨i,im⟩:=Finset.card_pos.mp (show 0<(slots P f).card by change 0<arity P f;omega)
      have eq:=(Finset.mem_filter.mp im).2
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,eq.symm ▸ (Finset.mem_filter.mp fg).2⟩,eq⟩
  intro six
  have nb : B.card=6:=by rw [identified];exact six
  have nh : H.card=6:=(Finset.card_image_of_injOn inj).symm.trans nb
  have sub : B⊆G:=identified.symm ▸ Finset.filter_subset _ _
  have rest : (G\B).card=1:=by rw [Finset.card_sdiff_of_subset sub,gm,nb]
  obtain ⟨f,remaining⟩:=Finset.card_eq_one.mp rest
  have fmem : f∈G\B:=remaining.symm ▸ Finset.mem_singleton_self f
  have fg:=Finset.mem_sdiff.mp fmem
  have shellSites (i : Fin P.size) (im : i∈H) :
      {x,P.vertices i,P.vertices (finRotate P.size i)}=P.inside i :=
    pos_three (Finset.mem_filter.mp (P.inside_mem i)).1 (Finset.mem_filter.mp im).2
      (P.inside_edge i).1 (P.inside_edge i).2 (away i) (away _) (P.vertices.injective.ne ((sz.symm ▸ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice.frame12).1 i).1)
  have inside (i z : Fin P.size) (im : i∈H) : P.vertices z∈P.inside i ↔ z∈ends i:=by
    rw [←shellSites i im];simp [ends,(away z).symm]
  let U:=H.biUnion ends
  have nbr : U.image P.vertices⊆neighbors D.labels.1 x:=by
    intro y mem
    obtain ⟨z,zm,rfl⟩:=Finset.mem_image.mp mem
    obtain ⟨i,im,zm⟩:=Finset.mem_biUnion.mp zm
    exact adjacent_of_face (Finset.mem_filter.mp (P.inside_mem i)).1 (away z) (Finset.mem_filter.mp im).2
      ((inside i z im).mpr zm)
  have uc:=Finset.card_le_card nbr
  rw [Finset.card_image_of_injective _ P.vertices.injective,degree] at uc
  obtain ⟨z,ne,first,last⟩:=path sz H nh uc
  have endpoint (v : Fin P.size) (one : (hits H v).card=1) : P.vertices v∈f:=by
    obtain ⟨u,um⟩:=Finset.card_pos.mp (show 0<(hits H v).card by omega)
    obtain ⟨uH,slot⟩:=Finset.mem_filter.mp um
    let e : Finset (Fin n):={x,P.vertices v}
    have vU : v∈U:=Finset.mem_biUnion.mpr ⟨u,uH,slot⟩
    have vQ : P.vertices v∈Q:=(Finset.mem_filter.mp (P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v))).1
    have side : e∈onBlock (diskEdges D.labels.1) Q:=Finset.mem_filter.mpr
      ⟨mem_neighbors.mp (nbr (Finset.mem_image_of_mem P.vertices vU)),Finset.insert_subset_iff.mpr
        ⟨(Finset.mem_sdiff.mp xm).1,Finset.singleton_subset_iff.mpr vQ⟩⟩
    have off : e∉cyclicEdges P.vertices:=by
      rintro m
      obtain ⟨i,_,eq⟩:=Finset.mem_image.mp m
      have m' : x∈e:=Finset.mem_insert_self x {P.vertices v}
      rw [←eq] at m'
      simp only [Finset.mem_insert,Finset.mem_singleton,away,or_self] at m'
    have two:=P.incidence e side
    rw [ite_eq_right off] at two
    by_contra absent
    have bound : (F D Q).filter (fun t=>e⊆t)⊆(hits H v).image P.inside := by
      intro t tm
      obtain ⟨tm,es⟩:=Finset.mem_filter.mp tm
      have tg : t∈G:=Finset.mem_filter.mpr ⟨tm,es (Finset.mem_insert_self _ _)⟩
      have vt:=es (Finset.mem_insert_of_mem (b := x) (Finset.mem_singleton_self (P.vertices v)))
      have tb : t∈B:=by
        by_contra no
        have tf : t=f:=Finset.mem_singleton.mp (remaining ▸ Finset.mem_sdiff.mpr ⟨tg,no⟩)
        exact absent (tf ▸ vt)
      obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp tb
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨im,(inside i v im).mp vt⟩,rfl⟩
    have atMost:=(Finset.card_le_card bound).trans Finset.card_image_le
    change ((F D Q).filter (fun t=>e⊆t)).card=2 at two
    omega
  exact noDiam z (adjacent_of_face (Finset.mem_filter.mp (Finset.mem_filter.mp fg.1).1).1
    (P.vertices.injective.ne ne) (endpoint z first) (endpoint _ last))
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts
