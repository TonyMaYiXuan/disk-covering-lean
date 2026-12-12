module

public import DiskCovering.N29.Lower.B17.K10.TwoStars

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen

def separated38 : Finset (Finset (Fin 12)) := {{0,1,2},{0,2,3},{0,3,10},{0,7,10},{0,7,11},{0,9,11},{3,4,5},{3,5,10},{5,6,10},{6,7,10},{7,8,11},{8,9,11}}

theorem separated38_check : separated38.card=12 ∧
    ∀ f∈separated38,¬((10:Fin 12)∈f ∧ (11:Fin 12)∈f) := by
  constructor
  · decide
  · intro f hf
    simp only [separated38,Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- Ten actual consecutive shell vertices, followed by the near and far
deep sites. No source representative is asserted for an arbitrary diagram. -/
theorem number_core (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size=10)
    {x y : Fin n} (ne : x≠y) (pair : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) :
    ∃ z : Fin 12 ↪ Fin n,z 10=x ∧ z 11=y ∧
      (∀ i : Fin 10,z (i.castAdd 2)=P.vertices (Fin.cast size.symm i)) ∧
      Finset.univ.image z=Q := by
  let S := shell Q (positiveOwners d) D.labels.1
  let g : Fin 12→Fin n := fun i => if h : i.val<10 then P.vertices ⟨i.val,by omega⟩ else if i=10 then x else y
  have low (i : Fin 12) (h : i.val<10) : g i=P.vertices ⟨i.val,by omega⟩ := dite_eq_left h
  have first : g 10=x := by simp [g]
  have last : g 11=y := by simp [g]
  have shell_eq : Finset.univ.image P.vertices=S := P.vertex_set
  have shellAt (j : Fin P.size) : P.vertices j∈S := by
    rw [←shell_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have high (i : Fin 12) (h : ¬i.val<10) : i=10 ∨ i=11 := by omega
  have xm : x∈Q\S := pair.symm ▸ (by simp)
  have ym : y∈Q\S := pair.symm ▸ (by simp)
  have misses (i : Fin 12) (h : ¬i.val<10) : g i∉S := by
    rcases high i h with rfl|rfl
    · rw [first];exact (Finset.mem_sdiff.mp xm).2
    · rw [last];exact (Finset.mem_sdiff.mp ym).2
  have inj : Function.Injective g := by
    intro i j eq
    by_cases u : i.val<10
    · by_cases v : j.val<10
      · rw [low i u,low j v] at eq
        exact Fin.ext (congrArg (fun t : Fin P.size => t.val) (P.vertices.injective eq))
      · exact (misses j v (eq ▸ (low i u).symm ▸ shellAt _)).elim
    · by_cases v : j.val<10
      · exact (misses i u (eq.symm ▸ (low j v).symm ▸ shellAt _)).elim
      · rcases high i u with rfl|rfl <;> rcases high j v with rfl|rfl <;> simp_all
  let z : Fin 12 ↪ Fin n := ⟨g,inj⟩
  have vals (i : Fin 10) : z (i.castAdd 2)=P.vertices (Fin.cast size.symm i) := low _ i.isLt
  refine ⟨z,first,last,vals,?_⟩
  ext j
  constructor
  · intro m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    by_cases h : i.val<10
    · exact (Finset.mem_filter.mp ((low i h).symm ▸ shellAt _)).1
    · rcases high i h with rfl|rfl
      · change g 10∈Q
        rw [first]
        exact (Finset.mem_sdiff.mp xm).1
      · change g 11∈Q
        rw [last]
        exact (Finset.mem_sdiff.mp ym).1
  · intro jq
    by_cases hs : j∈S
    · obtain ⟨i,_,id⟩ := Finset.mem_image.mp (shell_eq.symm ▸ hs)
      refine Finset.mem_image.mpr ⟨(Fin.cast size i).castAdd 2,Finset.mem_univ _,?_⟩
      calc
        _=P.vertices (Fin.cast size.symm (Fin.cast size i)) := vals _
        _=P.vertices i := congrArg P.vertices (Fin.ext rfl)
        _=j := id
    have m : j∈({x,y}:Finset (Fin n)) := pair ▸ Finset.mem_sdiff.mpr ⟨jq,hs⟩
    rcases Finset.mem_insert.mp m with rfl|tail
    · exact Finset.mem_image.mpr ⟨10,Finset.mem_univ _,first⟩
    · rcases Finset.mem_singleton.mp tail with rfl;exact Finset.mem_image.mpr ⟨11,Finset.mem_univ _,last⟩

theorem no_separated_core {x y : Fin n} (stars : DeepStars D Q x y)
    (z : Fin 12 ↪ Fin n) (xid : z 10=x) (yid : z 11=y)
    (faces : Finset (Finset (Fin 12))) (split : ∀ f∈faces,¬(10∈f ∧ 11∈f)) :
    faces.image (fun f => f.image z)≠onBlock D.labels.1 Q := by
  rintro entire
  obtain ⟨i,_,k,_,_,one,_⟩ := stars.2.2.1
  obtain ⟨f,mem,eq⟩ := Finset.mem_image.mp (entire.symm ▸ one)
  have get (j : Fin 12) (h : z j∈({x,y,i}:Finset (Fin n))) : j∈f := by
    obtain ⟨w,hw,id⟩ := Finset.mem_image.mp (eq.symm ▸ h)
    exact z.injective id ▸ hw
  exact split f mem ⟨get 10 (by simp [xid]),get 11 (by simp [yid])⟩

def CoreAddresses (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (size : P.size=10) (x y : Fin n) : Prop :=
  ∃ z : Fin 12 ↪ Fin n,z 10=x ∧ z 11=y ∧ (∀ i : Fin 10,z (i.castAdd 2)=P.vertices (Fin.cast size.symm i)) ∧
    Finset.univ.image z=Q ∧ separated38.image (fun f => f.image z)≠onBlock D.labels.1 Q ∧
    ∀ faces : Finset (Finset (Fin 12)),(∀ f∈faces,¬(10∈f ∧ 11∈f)) →
      faces.image (fun f => f.image z)≠onBlock D.labels.1 Q

theorem original_core_addresses (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size=10)
    {x y : Fin n} (ne : x≠y) (pair : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) (stars : DeepStars D Q x y) :
    CoreAddresses D Q P size x y := by
  obtain ⟨z,xid,yid,sites,onto⟩ := number_core P size ne pair
  have eliminated := no_separated_core stars z xid yid
  exact ⟨z,xid,yid,sites,onto,eliminated separated38 separated38_check.2,eliminated⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
