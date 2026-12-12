module

public import DiskCovering.N29.Lower.B15.K12.PairGraph
public import DiskCovering.N29.Lower.B15.MarkedStarBudget
public import DiskCovering.N29.Lower.B15.SevenCut
public import DiskCovering.N29.Lower.B18.Marked

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}


/-- The sampled cyclic order carries its original interior side on each edge,
reconstructing a full patch even when some limiting signed turns vanish. -/
def patch (P : ShellPatch (positiveOwners d) Q D.labels.1) (sz : P.size=12)
    {v o : S→Fin n} (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v) : ShellPatch (positiveOwners d) Q D.labels.1 := by
  have qv (i : S) : v i∈Q := (Finset.mem_filter.mp (L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))).1
  have inner (i : S) : ∃ f∈onBlock D.labels.1 Q,v i∈f ∧ v (finRotate 12 i)∈f := by
    let e : Finset (Fin n):={v i,v (finRotate 12 i)}
    have ne : v i≠v (finRotate 12 i):=L.1.ne ((Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by decide : 2≤12) i).symm)
    have edge : e∈diskEdges D.labels.1:=mem_neighbors.mp (adjacent_of_face (L.2.2.2 i) ne (by simp) (by simp))
    have sub : e⊆Q :=
      Finset.insert_subset_iff.mpr ⟨qv i,Finset.singleton_subset_iff.mpr (qv (finRotate 12 i))⟩
    have side:=inc e (Finset.mem_filter.mpr ⟨edge,sub⟩)
    have rim : e∈cyclicEdges v:=Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [ite_eq_left rim] at side
    obtain ⟨f,fm⟩:=Finset.card_pos.mp (show 0<((onBlock D.labels.1 Q).filter (fun f=>e⊆f)).card by omega)
    obtain ⟨m,sub⟩:=Finset.mem_filter.mp fm
    exact ⟨f,m,sub (by simp [e]),sub (by simp [e])⟩
  exact ⟨12,by decide,⟨v,L.1⟩,L.2.1,fun i=>Classical.choose (inner i),fun i=>(Classical.choose_spec (inner i)).1,
    fun i=>(Classical.choose_spec (inner i)).2,o,L.2.2.1,L.2.2.2,inc,sz ▸ P.face_count,sz ▸ P.edge_count⟩

theorem exposed_iff (P : ShellPatch (positiveOwners d) Q D.labels.1) {x : Fin n}
    (deep : x∈Q\shell Q (positiveOwners d) D.labels.1) (i : Fin P.size) :
    x∈P.inside i ↔ P.vertices i∈neighbors D.labels.1 x ∧ P.vertices (finRotate P.size i)∈neighbors D.labels.1 x := by
  let a:=P.vertices i
  let b:=P.vertices (finRotate P.size i)
  let e : Finset (Fin n):={a,b}
  have ab : a≠b:=P.vertices.injective.ne ((Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have:=P.size_ge;omega) i).symm)
  have sh (j) : P.vertices j∈shell Q (positiveOwners d) D.labels.1 := by
    change P.vertices j∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [←P.vertex_set]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have different (j) : x≠P.vertices j:=fun h=>(Finset.mem_sdiff.mp deep).2 (h.symm ▸ sh j)
  obtain ⟨am,bm⟩:=P.inside_edge i
  have inside:=(Finset.mem_filter.mp (P.inside_mem i)).1
  have side:=adjacent_of_face inside ab am bm
  constructor
  · intro xm
    exact ⟨adjacent_of_face inside (different _) xm am,adjacent_of_face inside (different _) xm bm⟩
  · rintro ⟨left,right⟩
    have triangle:=original_three D left side (neighbor_symm right)
    let J:=(onBlock D.labels.1 Q).filter (fun f=>e⊆f)
    have qv (j) : P.vertices j∈Q:=(Finset.mem_filter.mp (sh j)).1
    have endpoints : e⊆Q :=
      Finset.insert_subset_iff.mpr ⟨qv i,Finset.singleton_subset_iff.mpr (qv (finRotate P.size i))⟩
    have cover : e∈onBlock (diskEdges D.labels.1) Q := Finset.mem_filter.mpr ⟨mem_neighbors.mp side,endpoints⟩
    have rim : e∈cyclicEdges P.vertices:=Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have one : J.card=1:=by simpa only [J,ite_eq_left rim] using P.incidence e cover
    have inner : e⊆P.inside i :=
      Finset.insert_subset_iff.mpr ⟨am,Finset.singleton_subset_iff.mpr bm⟩
    have m₁ : P.inside i∈J := Finset.mem_filter.mpr ⟨P.inside_mem i,inner⟩
    have inQ : ({x,a,b}:Finset (Fin n))⊆Q :=
      Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp deep).1,endpoints⟩
    have m₂ : ({x,a,b}:Finset (Fin n))∈J := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨triangle,inQ⟩,fun _ h=>Finset.mem_insert_of_mem h⟩
    have eq:=Finset.card_le_one.mp one.le _ m₂ _ m₁
    exact eq ▸ (Finset.mem_insert_self x {a,b})

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
