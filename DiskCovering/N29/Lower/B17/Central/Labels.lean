module

public import DiskCovering.N29.Lower.B17.K10.Original
public import DiskCovering.N29.Lower.B17.K11.Physical

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch diskEdges ownerShell positiveOwners)
open Geometry.Basic (cross)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf Geometry.Rod.TwoLayerBoundaryCount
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
    (Q : Finset (Fin n)) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=17) where
  core : Fin 12 ↪ Fin n
  centers : Fin 29 ↪ Fin n
  shell_size : P.size≤12
  shell_at : ∀ i : Fin P.size, core ⟨i.val,by omega⟩=P.vertices i
  rest_at : ∀ i : Fin 12,P.size≤ i.val→core i∈Q \ shell Q (positiveOwners d) D.labels.1
  core_set : Finset.univ.image core=Q
  owner_at : ∀ i : Fin 17,centers (Fin.castAdd 12 i)=ownerAt D hb i
  inner_at : ∀ i : Fin 12,centers (Fin.natAdd 17 i)=core i

variable {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
theorem labels (D : PhysicalDiagram d mark r) {hb : (positiveOwners d).card=17}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (q : Q.card=12) (full : Q=Finset.univ \ positiveOwners d) :
    Nonempty (Labels D Q P hb) := by
  let S:=shell Q (positiveOwners d) D.labels.1
  let R:=Q \ S
  have ss : S⊆Q := Finset.filter_subset _ _
  have sz : P.size=S.card := P.size_eq
  have decomp : P.size+R.card=12 := by have cnt:=Finset.card_sdiff_add_card_eq_card ss;dsimp [R];omega
  have size : P.size≤12 := by omega
  let right : Fin R.card ↪ Fin n := ⟨R.orderEmbOfFin rfl,(R.orderEmbOfFin rfl).injective⟩
  have belongs (i : Fin R.card) : right i∈R := R.orderEmbOfFin_mem rfl i
  have shellIn (i : Fin P.size) : P.vertices i∈S := by
    change P.vertices i∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [←P.vertex_set]
    exact Finset.mem_image_of_mem P.vertices (Finset.mem_univ i)
  have disjoint (i : Fin P.size) (j : Fin R.card) : P.vertices i≠right j := by
    intro eq;exact (Finset.mem_sdiff.mp (belongs j)).2 (eq ▸ shellIn i)
  let e : Fin 12 ↪ Fin n := (finCongr decomp.symm).toEmbedding.trans (glue P.vertices right disjoint)
  have small (i : Fin 12) (h : i.val<P.size) : e i=P.vertices ⟨i.val,h⟩ := by
    change (if hl : i.val<P.size then P.vertices ⟨i.val,hl⟩ else right ⟨i.val-P.size,by omega⟩)=_
    rw [dite_eq_left h]
  have large (i : Fin 12) (h : P.size≤ i.val) : e i∈R := by
    change (if hl : i.val<P.size then P.vertices ⟨i.val,hl⟩ else right ⟨i.val-P.size,by omega⟩)∈R
    rw [dite_eq_right (not_lt.mpr h)]
    exact belongs _
  have inQ (i : Fin 12) : e i∈Q := by
    by_cases h : i.val<P.size
    · rw [small i h];exact ss (shellIn _)
    · exact (Finset.mem_sdiff.mp (large i (by omega))).1
  have image : Finset.univ.image e=Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz;exact inQ i
    · rw [Finset.card_image_of_injective _ e.injective,q];simp
  let rim : Fin 17 ↪ Fin n := ⟨ownerAt D hb,(rim17 D hb).1⟩
  have separate (i : Fin 17) (j : Fin 12) : rim i≠e j := by
    intro eq
    have own : rim i∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have non:=inQ j;rw [full] at non
    exact (Finset.mem_sdiff.mp non).2 (eq ▸ own)
  refine ⟨⟨e,glue rim e separate,size,fun i=>small _ i.isLt,large,image,?_,?_⟩⟩
  · intro i
    change (if h : i.val<17 then rim ⟨i.val,h⟩ else e ⟨i.val-17,by omega⟩)=_
    simpa only [dite_eq_left i.isLt] using (show rim i=ownerAt D hb i from rfl)
  · intro i
    change (if h : 17+i.val<17 then rim ⟨17+i.val,h⟩ else e ⟨17+i.val-17,by omega⟩)=_
    rw [dite_eq_right (by omega : ¬17+i.val<17)]
    congr 1
    apply Fin.ext
    change 17+i.val-17=i.val
    omega
end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral
