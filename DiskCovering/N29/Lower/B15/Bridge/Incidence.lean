module

public import DiskCovering.N29.Lower.B15.Bridge.Faces

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
open DiskCovering.N29.Lower.Classification (Autonomous FaceSet PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {u : Vertex→Fin n}

def adjacent (F : FaceSet n) (u : Vertex→Fin n) (i : Vertex) : Finset Vertex :=
  Finset.univ.filter (fun j => Edge u F i j)

def common (F : FaceSet n) (u : Vertex→Fin n) (i j : Vertex) : Finset Vertex :=
  adjacent F u i ∩ adjacent F u j

theorem inCommon (F : FaceSet n) (u : Vertex→Fin n) (i j z : Vertex) :
    z∈common F u i j ↔ Edge u F i z ∧ Edge u F j z := by simp [common,adjacent]

/-- The third vertex identifies the full set of common neighbors with the true
block faces at this edge, including edges lying on the boundary. -/
theorem original_incidence (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (inj : Function.Injective u) (onto : Finset.univ.image u=Q)
    {x y : Vertex} (xy : Edge u D.labels.1 x y) :
    (common D.labels.1 u x y).card=if ({u x,u y}:Finset (Fin n))∈cyclicEdges P.vertices then 1 else 2 := by
  let e : Finset (Fin n) := {u x,u y}
  let Z := common D.labels.1 u x y
  let F := onBlock D.labels.1 Q
  let W := F.filter (fun f => e⊆f)
  have site (i : Vertex) : u i∈Q := onto ▸ Finset.mem_image_of_mem u (Finset.mem_univ i)
  have ne : u x≠u y := by
    intro eq
    change u y∈neighbors D.labels.1 (u x) at xy
    rw [←eq] at xy
    exact not_self _ _ xy
  have edgeQ : e∈onBlock (diskEdges D.labels.1) Q := Finset.mem_filter.mpr ⟨mem_neighbors.mp xy, by exact Finset.insert_subset_iff.mpr ⟨site x, Finset.singleton_subset_iff.mpr (site y)⟩⟩
  have nz (t : Vertex) (inside : t∈Z) : u t≠u x ∧ u t≠u y := by
    obtain ⟨a,b⟩ := (inCommon _ _ _ _ _).mp inside
    change u t ∈ neighbors D.labels.1 (u x) at a
    change u t ∈ neighbors D.labels.1 (u y) at b
    exact ⟨fun eq => not_self _ _ (eq ▸ a),fun eq => not_self _ _ (eq ▸ b)⟩
  have count : Z.card=W.card := by
    apply Finset.card_bij (fun z _ => ({u x,u y,u z}:Finset (Fin n)))
    · intro z hz
      obtain ⟨a,b⟩ := (inCommon _ _ _ _ _).mp hz
      have hit := original_three D xy b (neighbor_symm a)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hit, by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨site x, site y, site z⟩⟩,by simp [e]⟩
    · intro a ha b hb eq
      have member : u a∈({u x,u y,u b}:Finset (Fin n)) := eq ▸ (by simp : u a∈({u x,u y,u a}:Finset (Fin n)))
      exact inj (by simpa [(nz a ha).1,(nz a ha).2] using member)
    · intro f hf
      obtain ⟨fm,sub⟩ := Finset.mem_filter.mp hf
      obtain ⟨real,within⟩ := Finset.mem_filter.mp fm
      have count : (f \ e).card=1 := by rw [Finset.card_sdiff_of_subset sub,(D.incidences.faces f real).1];simp [e,ne]
      obtain ⟨z,one⟩ := Finset.card_eq_one.mp count
      have mem : z∈f \ e := by rw [one];simp
      have zm := Finset.mem_sdiff.mp mem
      have reached := within zm.1
      rw [←onto] at reached
      obtain ⟨t,_,ut⟩ := Finset.mem_image.mp reached
      have neq : u x≠z ∧ u y≠z :=
        ⟨fun h => zm.2 (by rw [←h];simp [e]),fun h => zm.2 (by rw [←h];simp [e])⟩
      have xf : u x∈f := sub (Finset.mem_insert_self _ _)
      have yf : u y∈f := sub (by simp [e])
      have belongs : t∈Z := (inCommon _ _ _ _ _).mpr ⟨by
        change u t∈neighbors D.labels.1 (u x);rw [ut];exact adjacent_of_face real neq.1 xf zm.1,by
        change u t∈neighbors D.labels.1 (u y);rw [ut];exact adjacent_of_face real neq.2 yf zm.1⟩
      refine ⟨t,belongs,?_⟩
      have union := Finset.union_sdiff_of_subset sub
      rw [one] at union
      rw [ut]
      simpa only [e,Finset.insert_union,Finset.singleton_union] using union
  exact count.trans (P.incidence e edgeQ)

/-- A deep vertex has all of its original neighbors represented; a clipped
degree in a proper subgraph would be insufficient here. -/
theorem degree_of_faces (inj : Function.Injective u) (onto : Finset.univ.image u=Q)
    (i : Vertex) (inside : (onBlock D.labels.1 Q).filter (fun f=>u i∈f)=D.labels.1.filter (fun f=>u i∈f)) :
    (adjacent D.labels.1 u i).card=(neighbors D.labels.1 (u i)).card := by
  have eq : (adjacent D.labels.1 u i).image u=neighbors D.labels.1 (u i) := by
    ext z;constructor
    · intro m;obtain ⟨j,mem,rfl⟩ := Finset.mem_image.mp m;exact (Finset.mem_filter.mp mem).2
    · intro m
      obtain ⟨f,fm,sub⟩ := Finset.mem_biUnion.mp (mem_neighbors.mp m)
      have pair := (Finset.mem_powersetCard.mp sub).1
      have central : f∈(onBlock D.labels.1 Q).filter (fun g => u i∈g) := by
        rw [inside];exact Finset.mem_filter.mpr ⟨fm,pair (by simp)⟩
      have zq := (Finset.mem_filter.mp (Finset.mem_filter.mp central).1).2 (pair (by simp : z∈({u i,z}:Finset (Fin n))))
      rw [←onto] at zq
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp zq
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩,rfl⟩
  rw [←eq,Finset.card_image_of_injective _ inj]

theorem original_degree (A : Autonomous d mark r D.labels Q) (outer : Outside D Q)
    (inj : Function.Injective u) (onto : Finset.univ.image u=Q)
    (i : Vertex) (hi : u i∈deep D Q) :
    (adjacent D.labels.1 u i).card=(neighbors D.labels.1 (u i)).card :=
  degree_of_faces inj onto i (deep_faces A outer hi)

structure Counts (D : PhysicalDiagram d mark r) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (u : Vertex→Fin n) : Prop where
  incidence : ∀ x y,Edge u D.labels.1 x y →
    (common D.labels.1 u x y).card=(if ({u x,u y}:Finset (Fin n))∈cyclicEdges P.vertices then 1 else 2)
  degree : ∀ i,u i∈deep D Q → (adjacent D.labels.1 u i).card=6

theorem counts (A : Autonomous d mark r D.labels Q) (outer : Outside D Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) (C : Core D Q) :
    Counts D P (label C P hk) := by
  obtain ⟨inj,onto⟩ := labelled C P hk
  exact ⟨fun _ _ h => original_incidence P inj onto h,
    fun i hi => (original_degree A outer inj onto i hi).trans (C.degrees _ hi)⟩

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
