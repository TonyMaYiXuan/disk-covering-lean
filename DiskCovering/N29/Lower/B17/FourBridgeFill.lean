module

public import DiskCovering.N29.Lower.B17.FourBridgePatch
public import DiskCovering.N29.Lower.B17.ChordFilling

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim diskEdges rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K10.Classification.SeventeenTen.BridgeChain
open SeventeenEleven.Ear.Compound.Quadrilateral
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

def path (lab : V↪Fin n) : Fin 6↪Fin n := (⟨cycle,lookup.1⟩ : Fin 6↪V).trans lab
theorem path_side (lab : V↪Fin n) (j : Fin 6) : side (path lab) j=(cutSide j).image lab := by
  rw [side_eq]
  change ({lab (cycle j),lab (cycle (j+1))}:Finset (Fin n))=(cutSide j).image lab
  simp [cutSide]

/-- A named true triangle touching an original rim side of the cycle
belongs to the mod-two filling, since there is just one incident original face. -/
private theorem rim_forces (D : PhysicalDiagram d mark r) (p : Fin 6↪Fin n) {U : Finset ↥D.labels.1}
    (odd : Parity p U) {e f : Finset (Fin n)} (fok : f∈D.labels.1) (sub : e⊆f) (sz : e.card=2)
    (rim : e∈rimEdges D.labels.2) (hit : ∃ j,side p j=e) : (⟨f,fok⟩:↥D.labels.1)∈U := by
  have ee : e∈diskEdges D.labels.1 := Finset.mem_biUnion.mpr ⟨f,fok,Finset.mem_powersetCard.mpr ⟨sub,sz⟩⟩
  have h := odd ⟨e,ee⟩
  rw [ite_eq_left hit] at h
  have nz : 0<(U.filter (fun t => e⊆t.val)).card := by
    by_contra! low
    rw [show (U.filter (fun t => e⊆t.val)).card=0 by omega] at h
    norm_num at h
  obtain ⟨t,ht⟩ := Finset.card_pos.mp nz
  have edge := D.incidences.recurs.edge_incidence fok sub sz
  change (D.labels.1.filter (fun f => e⊆f)).card=(if e∈rimEdges D.labels.2 then 1 else 2) at edge
  rw [ite_eq_left rim] at edge
  have eq := Finset.card_le_one.mp edge.le t.val
    (Finset.mem_filter.mpr ⟨t.property,(Finset.mem_filter.mp ht).2⟩) f (Finset.mem_filter.mpr ⟨fok,sub⟩)
  exact (Subtype.ext eq : t=⟨f,fok⟩) ▸ (Finset.mem_filter.mp ht).1

/-- Across a nonboundary side, the second actual face must be present
once its first actual incident triangle was selected. -/
private theorem cross_forces (D : PhysicalDiagram d mark r) (p : Fin 6↪Fin n) {U : Finset ↥D.labels.1}
    (odd : Parity p U) {e : Finset (Fin n)} (sz : e.card=2) (inside : ¬∃ j,side p j=e)
    {f h : ↥D.labels.1} (_ne : f≠h) (sf : e⊆f.val) (sh : e⊆h.val) (yes : f∈U) : h∈U := by
  have ee : e∈diskEdges D.labels.1 := Finset.mem_biUnion.mpr ⟨f.val,f.property,Finset.mem_powersetCard.mpr ⟨sf,sz⟩⟩
  let S := U.filter (fun t => e⊆t.val)
  let all := D.labels.1.filter (fun t => e⊆t)
  have count := D.incidences.recurs.edge_incidence f.property sf sz
  change all.card=(if e∈rimEdges D.labels.2 then 1 else 2) at count
  have hi : all.card≤2 := by rw [count];split_ifs <;> decide
  have havef : 0<S.card := Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨yes,sf⟩⟩
  have ck := odd ⟨e,ee⟩
  rw [ite_eq_right inside] at ck
  change ((S.card:ℕ):ZMod 2)=0 at ck
  by_contra no
  have hno : h.val∉S.image Subtype.val := by
    intro m;obtain ⟨g,hg,eq⟩ := Finset.mem_image.mp m
    exact no ((Subtype.ext eq : g=h) ▸ (Finset.mem_filter.mp hg).1)
  have inall : S.image Subtype.val⊆all := by
    intro t ht;obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨g.property,(Finset.mem_filter.mp hg).2⟩
  have cap := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨h.property,sh⟩,inall⟩ :
    insert h.val (S.image Subtype.val)⊆all)
  rw [Finset.card_insert_of_notMem hno,Finset.card_image_of_injective _ Subtype.val_injective] at cap
  have one : S.card=1 := by omega
  rw [one] at ck
  norm_num at ck

theorem six (D : PhysicalDiagram d mark r) {c : Finset I} (valid : allowed c) (lab : V↪Fin n)
    (real : ∀ f∈faces c,f.image lab∈D.labels.1)
    (border : ∀ e∈rimSides,e.image lab∈rimEdges D.labels.2)
    (U : Finset ↥D.labels.1) (odd : Parity (path lab) U) : 6≤U.card := by
  obtain ⟨num,done,tri,common⟩ := bank c valid
  have enter : ∀ k,∀ f∈grow c k,f∈faces c ∧ ∃ h : f.image lab∈D.labels.1,(⟨_,h⟩:↥D.labels.1)∈U := by
    intro k
    induction k with
    | zero =>
      intro f hf
      obtain ⟨good,e,em,ef⟩ := Finset.mem_filter.mp hf
      obtain ⟨cut,_,_,shape⟩ := lookup.2.2.1 _ em
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp cut
      have size : e.card=2 := by
        rw [←eq,cutSide];simp [lookup.1.ne ((by decide : ∀ j : Fin 6,j≠j+1) j)]
      have active := rim_forces D (path lab) odd (real f good) (Finset.image_subset_image ef)
        (by simpa only [Finset.card_image_of_injective _ lab.injective] using size)
        (border _ em) ⟨j,by rw [path_side,eq]⟩
      exact ⟨good,real f good,active⟩
    | succ k ih =>
      intro f hf
      rcases Finset.mem_union.mp hf with old|new
      · exact ih f old
      obtain ⟨gf,q,prev,neq,lower,out⟩ := Finset.mem_filter.mp new
      obtain ⟨gq,actual,member⟩ := ih q prev
      let e := q∩f
      have two : e.card=2 := le_antisymm (common q gq f gf neq) lower
      have separated : ¬∃ j,side (path lab) j=e.image lab := by
        rintro ⟨j,eq⟩
        rw [path_side] at eq
        have same : cutSide j=q∩f := Finset.image_injective lab.injective eq
        exact out (same ▸ lookup.2.1 j)
      have distinct : (⟨q.image lab,actual⟩:↥D.labels.1)≠⟨f.image lab,real f gf⟩ :=
        fun e => neq (Finset.image_injective lab.injective (congrArg Subtype.val e))
      exact ⟨gf,real f gf,cross_forces D (path lab) odd
        (e:=e.image lab) (by simpa only [Finset.card_image_of_injective _ lab.injective] using two)
        separated distinct (Finset.image_subset_image Finset.inter_subset_left)
        (Finset.image_subset_image Finset.inter_subset_right) member⟩
  have sub : (faces c).image (fun f => f.image lab)⊆U.image Subtype.val := by
    intro f h;obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨_,actual,member⟩ := enter 6 v (done.symm ▸ hv)
    exact Finset.mem_image_of_mem Subtype.val member
  have g := Finset.card_le_card sub
  simpa only [Finset.card_image_of_injective _ (Finset.image_injective lab.injective),
    Finset.card_image_of_injective _ Subtype.val_injective,num] using g

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Patch
