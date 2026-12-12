module

public import DiskCovering.N29.Lower.B15.Four.GraphPlacement
meta import DiskCovering.N29.Lower.B15.Four.GraphPlacement

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim cyclicEdges diskEdges onBlock positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical
noncomputable section

abbrev Corner (k : Fin 4) := Fin (sourceWalk.get k).length
def atCorner (k : Fin 4) (i : Corner k) := (sourceWalk.get k).get i
def walkEdge (k : Fin 4) (i : Corner k) : Finset (Fin 4) := {atCorner k i,atCorner k (finRotate _ i)}
def crossings (k : Fin 4) (e : Finset (Fin 4)) := Finset.univ.filter (fun i : Corner k=>walkEdge k i=e)
def sourceInside (k : Fin 4) (e : Finset (Fin 4)) := (sourceTriangles.get k).filter (fun f=>e⊆f)

theorem walk_quota : ∀ k (e : Finset (Fin 4)),e∈sourceSides.get k →
    (crossings k e).card+(sourceInside k e).card=2 := by native_decide

theorem walk_sides : ∀ k i,walkEdge k i∈sourceSides.get k := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin 10→Fin n}

private theorem inner_fiber {k : Fin 4} {w : Fin 4 ↪ Fin n} {F : FaceSet n} {H : Finset (Fin n)}
    (faces : (sourceTriangles.get k).image (fun f=>f.image w)=F.filter (fun f=>f⊆H))
    (e : Finset (Fin 4)) :
    (sourceInside k e).image (fun f=>f.image w)=(F.filter (fun f=>e.image w⊆f)).filter (fun f=>f⊆H) := by
  ext g
  constructor
  · intro h
    obtain ⟨f,m,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨fm,sub⟩:=Finset.mem_filter.mp m
    have mem:=Finset.mem_filter.mp (faces ▸ Finset.mem_image_of_mem (fun s : Finset (Fin 4)=>s.image w) fm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem.1,Finset.image_subset_image sub⟩,mem.2⟩
  · intro h
    obtain ⟨m,sub⟩:=Finset.mem_filter.mp h
    obtain ⟨fm,hit⟩:=Finset.mem_filter.mp m
    obtain ⟨f,inside,rfl⟩:=Finset.mem_image.mp (faces.symm ▸ Finset.mem_filter.mpr ⟨fm,sub⟩)
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨inside,(Finset.image_subset_image_iff w.injective).mp hit⟩,rfl⟩

def shellChoices (F : FaceSet n) (v : Fin 10→Fin n) (w : Fin 4 ↪ Fin n) (e : Finset (Fin 4)) :=
  Finset.univ.filter (fun j=>insert (v j) (e.image w)∈F)

/-- The DD side on the deep walk meets the exact number of original SDD
faces required by that occurrence count, and every chosen shell label is real. -/
theorem outer_fiber {k : Fin 4} {w : Fin 4 ↪ Fin n} {S H : Finset (Fin n)}
    (_ss : S=shell Q (positiveOwners d) D.labels.1) (hh : H=Q\S)
    (sv : Finset.univ.image v=S) (vi : Function.Injective v) (dv : Finset.univ.image w=H)
    (sides : (sourceSides.get k).image (fun e=>e.image w)=innerEdges (onBlock (diskEdges D.labels.1) Q) H)
    (faces : (sourceTriangles.get k).image (fun f=>f.image w)=(onBlock D.labels.1 Q).filter (fun f=>f⊆H))
    (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v) {e} (em : e∈sourceSides.get k)
    : (shellChoices (onBlock D.labels.1 Q) v w e).card=(crossings k e).card := by
  let F:=onBlock D.labels.1 Q
  let E:=e.image w
  let U:=F.filter (fun f=>E⊆f)
  let X:=shellChoices F v w e
  let sdd (j : Fin 10):=insert (v j) E
  have own (i : Fin 10) : v i∈S:=sv ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)
  have inside (x) (xe : x∈E) : x∈H := by
    obtain ⟨z,_,rfl⟩:=Finset.mem_image.mp xe
    exact dv ▸ Finset.mem_image_of_mem w (Finset.mem_univ _)
  have apart (i : Fin 10) : v i∉H:=fun bad=>(Finset.mem_sdiff.mp (hh ▸ bad)).2 (own i)
  have edge:=Finset.mem_filter.mp (sides ▸ Finset.mem_image_of_mem (fun f : Finset (Fin 4)=>f.image w) em)
  have internal : E∉cyclicEdges v := by
    intro m
    obtain ⟨i,_,eq⟩:=Finset.mem_image.mp m
    exact apart i (inside _ (eq ▸ Finset.mem_insert_self _ _))
  have quota : U.card=2:=by simpa only [ite_eq_right internal] using inc E edge.1
  have esize : E.card=2 := by
    obtain ⟨f,_,pair⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp edge.1).1
    exact (Finset.mem_powersetCard.mp pair).2
  have erase : X.image sdd=U.filter (fun f=>¬f⊆H) := by
    ext f
    constructor
    · intro m
      obtain ⟨j,jm,rfl⟩:=Finset.mem_image.mp m
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp jm).2,Finset.subset_insert _ _⟩,
        fun sub=>apart j (sub (Finset.mem_insert_self _ _))⟩
    · intro m
      obtain ⟨m,bad⟩:=Finset.mem_filter.mp m
      obtain ⟨fm,hit⟩:=Finset.mem_filter.mp m
      obtain ⟨z,zf,zh⟩:=Finset.not_subset.mp bad
      have zq:=(Finset.mem_filter.mp fm).2 zf
      have zs : z∈S:=by by_contra out;exact zh (hh.symm ▸ Finset.mem_sdiff.mpr ⟨zq,out⟩)
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (sv.symm ▸ zs)
      have same : sdd j=f:=Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨zf,hit⟩) (by
        rw [(D.incidences.faces f (Finset.mem_filter.mp fm).1).1]
        change 3≤(insert (v j) E).card
        rw [Finset.card_insert_of_notMem (fun h=>zh (inside _ h)),esize])
      have hm : sdd j ∈ F := by rw [same]; exact fm
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,same⟩
  have iffSD : Function.Injective sdd := by
    intro i j e
    have a : v i∈sdd j := by
      rw [←e]
      exact Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp a).elim (fun h=>vi h) (fun inE=>(apart i (inside _ inE)).elim)
  have shells:=congrArg Finset.card erase
  rw [Finset.card_image_of_injective _ iffSD] at shells
  have middle:=congrArg Finset.card (inner_fiber faces e)
  rw [Finset.card_image_of_injective _ (Finset.image_injective w.injective)] at middle
  have both:=U.card_filter_add_card_filter_not (fun f=>f⊆H)
  have count:=walk_quota k e em
  change (sourceInside k e).card=(U.filter (fun f=>f⊆H)).card at middle
  change X.card=(crossings k e).card
  omega

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
