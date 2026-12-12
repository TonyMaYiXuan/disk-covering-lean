module

public import DiskCovering.N29.Lower.B15.K11.Payments
public import DiskCovering.N29.Lower.Classification.LabelIncidence

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners)
open Geometry.Basic (cross)
open DiskCovering.N29.Lower.Classification.Eighteen
open scoped Classical
noncomputable section
variable {V : Type} {m k n : ℕ}
private def glueValue (a : Fin m ↪ V) (b : Fin k ↪ V) (i : Fin (m+k)) :=
  if h : i.val<m then a ⟨i.val,h⟩ else b ⟨i.val-m,by omega⟩
private def glue (a : Fin m ↪ V) (b : Fin k ↪ V) (cross : ∀ i j,a i≠b j) : Fin (m+k) ↪ V where
  toFun := glueValue a b
  inj' := by
    intro u v h
    unfold glueValue at h
    split at h <;> split at h
    · apply Fin.ext;exact congrArg (fun i : Fin m => i.val) (a.injective h)
    · exact (cross _ _ h).elim
    · exact (cross _ _ h.symm).elim
    · have eq:=congrArg (fun i : Fin k => i.val) (b.injective h)
      dsimp only at eq
      apply Fin.ext;omega


structure Labels {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} (D : PhysicalDiagram d mark r)
    (Q : Finset (Fin n)) (P : ShellPatch (positiveOwners d) Q D.labels.1) where
  core : Fin 14↪Fin n
  shell_size : P.size≤14
  shell_at : ∀ i : Fin P.size,core ⟨i.val,by omega⟩=P.vertices i
  rest_at : ∀ i : Fin 14,P.size ≤ i.val→core i∈Q \ shell Q (positiveOwners d) D.labels.1
  core_set : Finset.univ.image core=Q
variable {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}
theorem labels (D : PhysicalDiagram d mark r) 
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (q : Q.card=14) :
    Nonempty (Labels D Q P) := by
  let S:=shell Q (positiveOwners d) D.labels.1
  let R:=Q \ S
  have ss : S⊆Q := Finset.filter_subset _ _
  have sz : P.size=S.card := P.size_eq
  have decomp : P.size+R.card=14 := by have cnt:=Finset.card_sdiff_add_card_eq_card ss;dsimp [R];omega
  have size : P.size≤14 := by omega
  let right : Fin R.card ↪ Fin n := ⟨R.orderEmbOfFin rfl,(R.orderEmbOfFin rfl).injective⟩
  have belongs (i : Fin R.card) : right i∈R := R.orderEmbOfFin_mem rfl i
  have shellIn (i : Fin P.size) : P.vertices i ∈ S := by
    change P.vertices i ∈ ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [← P.vertex_set]
    exact Finset.mem_image_of_mem P.vertices (Finset.mem_univ i)
  have disjoint (i : Fin P.size) (j : Fin R.card) : P.vertices i≠right j := by
    intro eq;exact (Finset.mem_sdiff.mp (belongs j)).2 (eq ▸ shellIn i)
  let e : Fin 14 ↪ Fin n := (finCongr decomp.symm).toEmbedding.trans (glue P.vertices right disjoint)
  have small (i : Fin 14) (h : i.val<P.size) : e i=P.vertices ⟨i.val,h⟩ := by
    change (if hl : i.val < P.size then P.vertices ⟨i.val, hl⟩
      else right ⟨i.val - P.size, by have := i.isLt; omega⟩) = _
    rw [dite_eq_left h]
  have large (i : Fin 14) (h : P.size ≤ i.val) : e i∈R := by
    change (if hl : i.val<P.size then P.vertices ⟨i.val,hl⟩ else right ⟨i.val-P.size,by have := i.isLt; omega⟩)∈R
    rw [dite_eq_right (not_lt.mpr h)]
    exact belongs _
  have inQ (i : Fin 14) : e i∈Q := by
    by_cases h : i.val<P.size
    · rw [small i h];exact ss (shellIn _)
    · exact (Finset.mem_sdiff.mp (large i (by omega))).1
  have image : Finset.univ.image e=Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz;exact inQ i
    · rw [Finset.card_image_of_injective _ e.injective,q];simp
  exact ⟨⟨e,size,fun i=>small _ i.isLt,large,image⟩⟩

def Labels.faces (L : Labels D Q P):=DiskCovering.N29.Lower.Classification.LabelIncidence.pull L.core D.labels.1
def Labels.edges (L : Labels D Q P):=DiskCovering.N29.Lower.Classification.LabelIncidence.pull L.core (diskEdges D.labels.1)
theorem Labels.real (L : Labels D Q P) :
    L.faces.image (fun f=>f.map L.core)=onBlock D.labels.1 Q ∧
    L.edges.image (fun e=>e.map L.core)=onBlock (diskEdges D.labels.1) Q := by
  constructor <;> simpa only [faces,edges,L.core_set] using DiskCovering.N29.Lower.Classification.LabelIncidence.push L.core _
theorem Labels.counts (L : Labels D Q P) (k : P.size=11) (q : Q.card=14) :
    L.faces.card=15 ∧ L.edges.card=28:=by
  obtain ⟨f,e⟩:=L.real
  have a:=congrArg Finset.card f;have b:=congrArg Finset.card e
  rw [Finset.card_image_of_injective _ (Finset.map_injective L.core)] at a b
  have ff:=P.face_count;have ee:=P.edge_count;omega
end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
