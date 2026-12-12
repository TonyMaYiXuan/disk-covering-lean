module

public import DiskCovering.N29.Lower.B15.K12.PairPlacement
meta import DiskCovering.N29.Lower.B15.K12.PairPlacement

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock positiveOwners)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (total)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def cuts (F : FaceSet n) (v : S→Fin n) : Chords:=shortEdges.filter (fun e=>e.image v∈diskEdges F)
theorem separated : Disjoint shellRim shortEdges:=by native_decide
theorem rim_size : shellRim.card=12:=by decide +kernel

theorem rim_image {v : S→Fin n} (inj : Function.Injective v) (i j : S) :
    ({v i,v j}:Finset (Fin n))∈cyclicEdges v ↔ ({i,j}:Finset S)∈shellRim:=by
  constructor
  · intro m;obtain ⟨k,_,eq⟩:=Finset.mem_image.mp m
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,Finset.image_injective inj (by simpa using eq :
      (({k,finRotate 12 k}:Finset S).image v)=({i,j}:Finset S).image v)⟩
  · intro m;obtain ⟨k,_,eq⟩:=Finset.mem_image.mp m
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,by simpa using congrArg (fun e : Finset S=>e.image v) eq⟩

theorem side_iff {v o : S→Fin n} (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (limit : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.LongChords.Locality (F D) v) (i j : S) :
    adjacent (cuts (F D) v) i j ↔ v j∈neighbors (F D) (v i) := by
  constructor
  · intro member
    rcases Finset.mem_union.mp member with rim|cut
    · obtain ⟨k,_,id'⟩:=Finset.mem_image.mp ((rim_image L.1 i j).mpr rim)
      rw [mem_neighbors]
      rw [←id']
      exact mem_neighbors.mp (adjacent_of_face (L.2.2.2 k)
        (L.1.ne ((Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by decide : 2≤12) k).symm)) (by simp) (by simp))
    · exact mem_neighbors.mpr (by simpa using (Finset.mem_filter.mp cut).2)
  · intro m
    obtain ⟨k,positive,short⟩:=limit.2 rfl i j m
    have kinds : ∀ i j : S,∀ k : Fin 5,0<k.val →
        (j=B18.K9.Classification.Eighteen.Chord.slot i k.val ∨ i=B18.K9.Classification.Eighteen.Chord.slot j k.val) →
        ({i,j}:Finset S)∈shellRim ∨ ({i,j}:Finset S)∈shortEdges:=by native_decide
    rcases kinds i j k positive short with rim|c
    · exact Finset.mem_union_left _ rim
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨c,by simpa using mem_neighbors.mp m⟩)

theorem edge_budget {v : S→Fin n} (P : ShellPatch (positiveOwners d) Q D.labels.1) (sz : P.size=12) (hq : Q.card=14)
    (vin : ∀ i,v i∈Q) (inj : Function.Injective v) {x y : Fin n} (xy : x≠y)
    (xq : x∈Q) (yq : y∈Q) (away : ∀ i,v i≠x ∧ v i≠y) {K : Chords} (small : K⊆shortEdges)
    (real : ∀ i j,adjacent K i j ↔ v j∈neighbors (F D) (v i)) :
    K.card+(members (F D) v x).card+(members (F D) v y).card≤15:=by
  let U:=members (F D) v x
  let V:=members (F D) v y
  let G:=(sides K).image (fun e=>e.image v)
  let X:=U.image (fun i=>({x,v i}:Finset (Fin n)))
  let Y:=V.image (fun i=>({y,v i}:Finset (Fin n)))
  let E:=onBlock (diskEdges (F D)) Q
  have ends : ∀ t∈shellRim∪shortEdges,t.card=2:=by native_decide
  have two (t) (m : t∈sides K) : t.card=2:=by
    rcases Finset.mem_union.mp m with a|b
    · exact ends _ (Finset.mem_union_left _ a)
    · exact ends _ (Finset.mem_union_right _ (small b))
  have g (e) (em : e∈G) : e⊆Finset.univ.image v ∧ e∈E:=by
    obtain ⟨t,tm,rfl⟩:=Finset.mem_image.mp em
    obtain ⟨i,j,ij,eq⟩:=Finset.card_eq_two.mp (two _ tm)
    rw [eq] at tm ⊢
    exact ⟨Finset.image_subset_image (Finset.subset_univ _),by
      simp only [Finset.image_insert,Finset.image_singleton]
      exact Finset.mem_filter.mpr ⟨mem_neighbors.mp ((real i j).mp tm),Finset.insert_subset_iff.mpr ⟨vin i,Finset.singleton_subset_iff.mpr (vin j)⟩⟩⟩
  have notSh (z) (diff : ∀ i,v i≠z) : z∉Finset.univ.image v:=by
    intro h;obtain ⟨j,_,eq⟩:=Finset.mem_image.mp h;exact diff j eq
  have disjointX : Disjoint G X:=Finset.disjoint_left.mpr (by
    intro e eg ex;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ex
    exact notSh x (fun i=>(away i).1) ((g _ eg).1 (Finset.mem_insert_self _ _)))
  have disjointY : Disjoint (G∪X) Y:=Finset.disjoint_left.mpr (by
    intro e member ey;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp ey
    rcases Finset.mem_union.mp member with gg|xx
    · exact notSh y (fun i=>(away i).2) ((g _ gg).1 (Finset.mem_insert_self _ _))
    · obtain ⟨i,_,id'⟩:=Finset.mem_image.mp xx
      have hit : y∈({x,v i}:Finset (Fin n)):=id'.symm ▸ Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp hit).elim xy.symm (fun e=>(away i).2 (Finset.mem_singleton.mp e).symm))
  have side (a) (aq : a∈Q) (i : S) (im : i∈members (F D) v a) : ({a,v i}:Finset (Fin n))∈E:=
    Finset.mem_filter.mpr ⟨mem_neighbors.mp (Finset.mem_filter.mp im).2,Finset.insert_subset_iff.mpr ⟨aq,Finset.singleton_subset_iff.mpr (vin i)⟩⟩
  have subset : (G∪X)∪Y⊆E:=by
    intro e m
    rcases Finset.mem_union.mp m with gx|yy
    · rcases Finset.mem_union.mp gx with gg|xx
      · exact (g _ gg).2
      · obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp xx;exact side x xq i im
    · obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp yy;exact side y yq i im
  have unique (a : Fin n) (off : ∀ j,v j≠a) : Function.Injective (fun i : S=>({a,v i}:Finset (Fin n))):=by
    intro i j eq
    change ({a,v i}:Finset (Fin n))={a,v j} at eq
    have hit : v i∈({a,v j}:Finset (Fin n)):=eq ▸ Finset.mem_insert_of_mem (b := a) (Finset.mem_singleton_self _)
    exact inj (by simpa [off] using hit)
  have szG : G.card=12+K.card:=by
    change ((sides K).image _).card=_
    rw [Finset.card_image_of_injective _ (Finset.image_injective inj),sides,Finset.card_union_of_disjoint (separated.mono_right small),rim_size]
  have szX : X.card=U.card:=Finset.card_image_of_injective _ (unique x (fun i=>(away i).1))
  have szY : Y.card=V.card:=Finset.card_image_of_injective _ (unique y (fun i=>(away i).2))
  have total:=P.edge_count
  change E.card+P.size+3=3*Q.card at total
  have cnt:=Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjointY,Finset.card_union_of_disjoint disjointX,szG,szX,szY] at cnt
  change K.card+U.card+V.card≤15;omega

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
