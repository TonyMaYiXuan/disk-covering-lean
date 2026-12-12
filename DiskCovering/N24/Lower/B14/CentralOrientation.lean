module

public import DiskCovering.N24.Lower.B14.CentralIncidence

@[expose] public section

namespace DiskCovering.N24.Lower.B14.CentralOrientation
open DiskCovering.Geometry.Basic (cross)

open B13.CoreExtension
open scoped BigOperators

abbrev V := Fin 10

def flip (t : Face V) := t.image Prod.swap
def flipAll (F : Family V) := F.image flip

theorem has_flip (t : Face V) (e : Edge V) : e∈flip t ↔ e.swap∈t := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    simpa using hp
  · intro h
    exact Finset.mem_image.mpr ⟨e.swap,h,Prod.swap_swap _⟩

@[simp] theorem flip_flip (t : Face V) : flip (flip t)=t := by
  ext e
  simp [has_flip]

theorem flip_inj : Function.Injective flip := fun _ _ e => by simpa using congrArg flip e

theorem family_card (F : Family V) : (flipAll F).card=F.card := Finset.card_image_of_injective _ flip_inj

theorem edges_flip (F : Family V) (e : Edge V) : e∈edges (flipAll F) ↔ e.swap∈edges F := by
  constructor
  · intro h
    obtain ⟨t,mt,me⟩ := Finset.mem_biUnion.mp h
    obtain ⟨f,m,rfl⟩ := Finset.mem_image.mp mt
    exact Finset.mem_biUnion.mpr ⟨f,m,(has_flip f e).mp me⟩
  · intro h
    obtain ⟨f,m,me⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨flip f,Finset.mem_image_of_mem _ m,(has_flip f e).mpr me⟩

theorem rim_flip (F : Family V) : rim (flipAll F)=flip (rim F) := by
  ext e
  rw [has_flip]
  change (e∈(edges (flipAll F)).filter (fun p=>p.swap∉edges (flipAll F))) ↔
    e.swap∈(edges F).filter (fun p=>p.swap∉edges F)
  rw [Finset.mem_filter,Finset.mem_filter,edges_flip,edges_flip,Prod.swap_swap]

theorem same_vertices {F : Family V} (H : Realization (List.finRange 10) F) (f : Face V) (mem : f∈F) :
    (flip f).image Prod.fst=f.image Prod.fst := by
  by_cases emp : f.Nonempty
  · obtain ⟨e,he⟩ := emp
    obtain ⟨c,_,_,_,_,shape⟩ := H.cyclic f mem e he
    rw [shape]
    simp [flip, triangle]
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · simp [Finset.not_nonempty_iff_eq_empty.mp emp,flip]

theorem incidence_flip {F : Family V} (H : Realization (List.finRange 10) F) (v : V) :
    (DiskCovering.N24.Lower.B14.CentralIncidence.incident (flipAll F) v).card=(DiskCovering.N24.Lower.B14.CentralIncidence.incident F v).card := by
  have E : DiskCovering.N24.Lower.B14.CentralIncidence.incident (flipAll F) v=(DiskCovering.N24.Lower.B14.CentralIncidence.incident F v).image flip := by
    ext t
    constructor
    · intro h
      obtain ⟨mem,inc⟩ := Finset.mem_filter.mp h
      obtain ⟨f,m,rfl⟩ := Finset.mem_image.mp mem
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨m,(same_vertices H f m) ▸ inc⟩,rfl⟩
    · intro h
      obtain ⟨f,mem,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨m,inc⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ m,(same_vertices H f m).symm ▸ inc⟩
  rw [E,Finset.card_image_of_injective _ flip_inj]

noncomputable def reflected {F : Family V} (H : Realization (List.finRange 10) F) :
    Realization (List.finRange 10) (flipAll F) where
  point i := DiskCovering.N24.Lower.B14.PlacedStress.view true (H.point i)
  positive := by
    intro t mem
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp mem
    rw [flip,Finset.sum_image (by
      intro x _ y _ eq
      simpa using congrArg Prod.swap eq)]
    have h (e : Edge V) : cross (DiskCovering.N24.Lower.B14.PlacedStress.view true (H.point e.swap.1))
        (DiskCovering.N24.Lower.B14.PlacedStress.view true (H.point e.swap.2))=cross (H.point e.1) (H.point e.2) := by
      simp [DiskCovering.N24.Lower.B14.PlacedStress.view,cross]; ring
    simpa only [h] using H.positive f hf
  unique := by
    rintro t mt u mu e ht hu
    obtain ⟨f,mf,rfl⟩ := Finset.mem_image.mp mt
    obtain ⟨g,mg,rfl⟩ := Finset.mem_image.mp mu
    exact congrArg flip (H.unique f mf g mg e.swap ((has_flip _ _).mp ht) ((has_flip _ _).mp hu))
  vertices := fun _ _ e _ => ⟨List.mem_finRange _,List.mem_finRange _⟩
  cyclic := by
    intro t mt e he
    obtain ⟨f,mf,rfl⟩ := Finset.mem_image.mp mt
    obtain ⟨v,vm,ab,ac,bc,h⟩ := H.cyclic f mf e.swap ((has_flip _ _).mp he)
    refine ⟨v, vm, ab.symm, bc, ac, ?_⟩
    rw [h]
    simp [flip, triangle]
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

def orient (reversed : Bool) (F : Family V) := if reversed then flipAll F else F

noncomputable def positive {F : Family V} (H : Realization (List.finRange 10) F) (b : Bool) :
    Realization (List.finRange 10) (orient b F) := by
  cases b
  · exact H
  · exact reflected H

theorem card {F : Family V} (b : Bool) : (orient b F).card=F.card := by
  cases b
  · rfl
  · exact family_card F

theorem degree {F : Family V} (H : Realization (List.finRange 10) F) (b : Bool) (v : V) :
    (DiskCovering.N24.Lower.B14.CentralIncidence.incident (orient b F) v).card=(DiskCovering.N24.Lower.B14.CentralIncidence.incident F v).card := by
  cases b
  · rfl
  · exact incidence_flip H v

theorem vertices {F : Family V} (H : Realization (List.finRange 10) F) (b : Bool)
    {t : Face V} (mem : t∈orient b F) : ∃ f∈F,f.image Prod.fst=t.image Prod.fst := by
  cases b
  · exact ⟨_,mem,rfl⟩
  · obtain ⟨f,h,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨f,h,(same_vertices H f h).symm⟩

end DiskCovering.N24.Lower.B14.CentralOrientation
