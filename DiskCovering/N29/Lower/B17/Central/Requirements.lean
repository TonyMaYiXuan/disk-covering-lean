module

public import DiskCovering.N29.Lower.B17.Central.Disk

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Marked
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}

theorem rim_present (L : Labels D Q P hb) (sz : P.size=10) : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.boundary⊆L.edges := by
  intro e m
  have raw:=(rim_iff L sz e).mpr m
  obtain ⟨j,_,bound⟩:=Finset.mem_image.mp raw
  have diff : P.vertices j≠P.vertices (finRotate P.size j) := by
    apply P.vertices.injective.ne
    have z {b : ℕ} (s : b=10) (i : Fin b) : i≠finRotate b i := by subst b;fin_cases i <;> decide
    exact z sz j
  have source:=adjacent_of_face (P.outside j) diff (by simp) (by simp)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [←bound];exact mem_neighbors.mp source⟩

theorem original_required (L : Labels D Q P hb) (sz : P.size=10) (deep : K10.Classification.SeventeenTen.Inner D Q)
    (faces : L.faces.card=12) (edges : L.edges.card=23) (short : L.faces⊆admissible)
    (four : noQuadrilateral L.edges=true) : required L.faces := by
  have low (i : Fin 12) (id : 10≤ i.val) : 4≤atVertex L.faces i := by
    obtain ⟨a,b,_,Qdeep,_,_,_,_,_,degree⟩:=deep
    have member := L.rest_at i (by omega)
    rw [Qdeep] at member
    obtain ⟨lo,eq⟩:=degree (L.core i) member
    have map := edge_count L ({i}:Face)
    have same : atVertex L.faces i=((onBlock D.labels.1 Q).filter (fun f=>L.core i∈f)).card := by
      simpa [atVertex,atEdge] using map
    exact lo.trans (le_of_eq (eq.symm.trans same.symm))
  rw [required,true_skeleton L sz]
  exact ⟨faces,short,edges,rim_present L sz,fun _ h=>original_incidence L sz h,actual_flag L,
    low 10 (by decide),low 11 (by decide),four⟩

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
