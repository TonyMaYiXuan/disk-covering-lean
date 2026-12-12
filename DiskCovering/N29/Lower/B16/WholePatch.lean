module

public import DiskCovering.N29.Lower.B16.Whole
public import DiskCovering.N29.Lower.B15.Bridge.Original
meta import DiskCovering.N29.Lower.B16.Whole

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
open scoped Classical BigOperators
noncomputable section
variable {n k:ℕ} [NeZero k] {d:Fin n→Point} {mark:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d mark r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=16} {v o:Fin k→Fin n}

private theorem perimeter {u b:Fin 10→Fin n} (L:NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 u b)
    (A:Autonomous d mark r D.labels Q) (i:Fin 10) :
    ((onBlock D.labels.1 Q).filter (fun f=>({u i,u (finRotate 10 i)}:Finset (Fin n))⊆f)).card≤1 := by
  let j:=finRotate 10 i
  let G:=D.labels.1.filter (fun f=>u i∈f ∧ u j∈f)
  let T:Finset (Fin n):={u i,u j,b i}
  have inc:T∈G:=Finset.mem_filter.mpr ⟨L.2.2.2 i,by simp [T]⟩
  have sub : (onBlock D.labels.1 Q).filter (fun f=>({u i,u j}:Finset (Fin n))⊆f)⊆G.erase T:=by
    intro f mf
    obtain ⟨mf,h⟩:=Finset.mem_filter.mp mf
    obtain ⟨mem,q⟩:=Finset.mem_filter.mp mf
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_filter.mpr ⟨mem,h (by simp),h (by simp)⟩⟩
    rintro rfl;exact Finset.disjoint_left.mp A.nonowners (q (by simp [T])) (L.2.2.1 i)
  have ne : ∀ i:Fin 10,i≠finRotate 10 i:=by native_decide
  have bound:G.card≤2:=pair_at_most_two D (L.1.ne (ne i))
  have small:=Finset.card_le_card sub
  rw [Finset.card_erase_of_mem inc] at small;change ((onBlock D.labels.1 Q).filter (fun f=>({u i,u j}:Finset (Fin n))⊆f)).card≤1;omega

/-- A true exterior face freezes the boundary pair of the central complex.  The patch
is reindexed by the measured shell, retaining all of its initial faces and counts. -/
theorem reindex (P:ShellPatch (positiveOwners d) Q D.labels.1) (ten:P.size=10) (A:Autonomous d mark r D.labels Q)
    {u b:Fin 10→Fin n} (L:NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 u b) :
    ∃ P':ShellPatch (positiveOwners d) Q D.labels.1,∃ size:P'.size=10,∀ j, B15.Bridge.Classification.FifteenBridgeCore.boundary P' size j=u j := by
  let I:Fin 10↪Fin n:=⟨u,L.1⟩
  have pairs (j:Fin 10) : ({u j,u (finRotate 10 j)}:Finset (Fin n))∈cyclicEdges P.vertices:=by
    let e:Finset (Fin n):={u j,u (finRotate 10 j)}
    have iq (j): u j∈Q:=(Finset.mem_filter.mp (L.2.1 ▸ Finset.mem_image_of_mem u (Finset.mem_univ j))).1
    have ne:u j≠u (finRotate 10 j):=L.1.ne ((by native_decide:∀ t:Fin 10,t≠finRotate 10 t) j)
    have edge:e∈onBlock (diskEdges D.labels.1) Q :=Finset.mem_filter.mpr
      ⟨mem_neighbors.mp (adjacent_of_face (L.2.2.2 j) ne (by simp) (by simp)),Finset.insert_subset_iff.mpr ⟨iq _,Finset.singleton_subset_iff.mpr (iq _)⟩⟩
    have count:=P.incidence _ edge
    have upper:=perimeter L A j
    by_contra miss;change e∉cyclicEdges P.vertices at miss
    rw [ite_eq_right miss] at count
    change ((onBlock D.labels.1 Q).filter (fun f=>e⊆f)).card≤1 at upper;omega
  have sub:cyclicEdges I⊆cyclicEdges P.vertices:=by
    intro e he;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp he;exact pairs j
  have unique : Function.Injective (fun j:Fin 10=>({I j,I (finRotate 10 j)}:Finset (Fin n))):=by
    intro j s h
    apply (by native_decide:Function.Injective (fun i:Fin 10=>({i,finRotate 10 i}:Finset (Fin 10))))
    apply Finset.image_injective I.injective;simpa using h
  have eq:cyclicEdges I=cyclicEdges P.vertices:=Finset.eq_of_subset_of_card_le sub (by
    rw [(B15.Bridge.Classification.FifteenBridgeCore.rim P ten).2]
    change 10≤(Finset.univ.image (fun j:Fin 10=>({I j,I (finRotate 10 j)}:Finset (Fin n)))).card
    rw [Finset.card_image_of_injective _ unique]
    simp)
  have inner (j:Fin 10) : ∃ f∈onBlock D.labels.1 Q,u j∈f ∧ u (finRotate 10 j)∈f:=by
    obtain ⟨i,_,ee⟩:=Finset.mem_image.mp (pairs j)
    have containing : ({u j,u (finRotate 10 j)}:Finset (Fin n))⊆P.inside i:=by
      rw [←ee]
      exact Finset.insert_subset_iff.mpr ⟨(P.inside_edge i).1,Finset.singleton_subset_iff.mpr (P.inside_edge i).2⟩
    exact ⟨_,P.inside_mem i,containing (by simp),containing (by simp)⟩
  choose T real belongs using inner
  let P':ShellPatch (positiveOwners d) Q D.labels.1:=
    {size:=10,size_ge:=by decide,vertices:=I,vertex_set:=L.2.1,inside:=T,inside_mem:=real,inside_edge:=belongs,
     supporter:=b,genuine_owner:=L.2.2.1,outside:=L.2.2.2,incidence:=fun e he=>by rw [eq];exact P.incidence e he,
     face_count:=by simpa only [ten] using P.face_count,edge_count:=by simpa only [ten] using P.edge_count}
  exact ⟨P',rfl,fun _=>rfl⟩

theorem measured_patch (P:ShellPatch (positiveOwners d) Q D.labels.1) (ten:P.size=10) (A:Autonomous d mark r D.labels Q)
    (R:Full D Q v o) (W:OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (size:k=10) :
    ∃ P':ShellPatch (positiveOwners d) Q D.labels.1,∃ sz:P'.size=10,∀ j,
      B15.Bridge.Classification.FifteenBridgeCore.boundary P' sz j=v (W.perm ((finCongr size).symm j)) := by
  subst k
  let u:=fun i:Fin 10=>v (W.perm i);let b:=fun i:Fin 10=>o (W.shellPort i)
  apply reindex P ten A (u:=u) (b:=b)
  refine ⟨R.labels.1.comp W.perm.injective,?_,fun i=>R.labels.2.2.1 (W.shellPort i),?_⟩
  · change Finset.univ.image u=ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [←R.labels.2.1];ext x;simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,e⟩=>⟨W.perm i,e⟩,fun ⟨i,e⟩=>⟨W.perm.symm i,by simpa [u] using e⟩⟩
  · intro i
    have eq:=congrArg (fun f:Finset (Fin 10)=>f.image v) (W.endpoints i)
    simp only [Finset.image_insert,Finset.image_singleton] at eq
    have h:=R.labels.2.2.2 (W.shellPort i)
    have identify (x y z:Fin n) : ({x,y,z}:Finset (Fin n))=insert z {x,y}:=by ext;simp;tauto
    rw [identify,finRotate_apply,eq,←identify] at h
    simpa only [u,b,finRotate_apply] using h
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole
