module

public import DiskCovering.N29.Lower.Residual.Twelve.Exterior
public import DiskCovering.N29.Lower.Residual.Bridge.Floyd

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17 rimTriple supportTri)
open DiskCovering.N29.Lower.Classification
open scoped Classical
noncomputable section

structure Frame where
  side : Slot→Fin 9
  support : Fin 9→Slot

abbrev Row := Slot ⊕ Fin 9

def vertices (T : Frame) : Row→Finset Bridge.Receiver.BridgeLeaf.Window.Site
  | .inl i => {Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side i)),Bridge.Receiver.BridgeLeaf.Window.outer i,Bridge.Receiver.BridgeLeaf.Window.outer (nextOwner i)}
  | .inr j => {Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell j),Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (j+1)),Bridge.Receiver.BridgeLeaf.Window.outer (T.support j)}

def rows (T : Frame) : Bridge.Receiver.BridgeLeaf.Window.Rows := Finset.univ.image (vertices T)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}

/-- Project the full original annulus onto its nine shell vertices,
seventeen directed owners and one unused actual deep label. Every SOO
and SSO row is extracted from the original patch, even in repeated
support and low-degree cases. -/
theorem original (X : Exterior D Q hb P) (hs : P.size=9) (full : Q=Finset.univ \ positiveOwners d)
    (hn : n=29) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ T : Frame,∃ Y : Bridge.Receiver.BridgeLeaf.Window.Realization D hb (rows T),
      (∀ j : Fin 9,Y.l (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell j))=P.vertices (finCongr hs.symm j)) ∧
      (∀ j : Fin 9,ownerAt D hb (T.support j)=P.supporter (finCongr hs.symm j)) ∧
      (∀ i,Y.l (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side i)))=X.w i) ∧
      (∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨ ∃ a : Row,(vertices T a).image Y.l=f) ∧
      Bridge.Receiver.BridgeLeaf.Window.Floyd.check (rows T)=true := by
  let e := finCongr hs.symm
  let v := fun j : Fin 9 => P.vertices (e j)
  let o := ownerAt D hb
  have vi : Function.Injective v := P.vertices.injective.comp e.injective
  have mapped : Finset.univ.image v=Finset.univ.image P.vertices := by
    ext x
    constructor
    · intro h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (e j))
    · intro h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨e.symm j,Finset.mem_univ _,congrArg P.vertices (e.apply_symm_apply j)⟩
  have shQ : Finset.univ.image v⊆Q := by
    rw [mapped,P.vertex_set]; exact Finset.filter_subset _ _
  have deep : ¬Q⊆Finset.univ.image v := by
    intro H
    have le := Finset.card_le_card H
    rw [Finset.card_image_of_injective _ vi,Finset.card_univ,Fintype.card_fin] at le
    have counts := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
    rw [←full,hb,Finset.card_univ,Fintype.card_fin] at counts
    omega
  obtain ⟨x,xq,xdeep⟩ := Finset.not_subset.mp deep
  have oQ (k) : o k∉Q := by
    have yes : o k∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
    rw [full]; simp [yes]
  obtain ⟨l,lo,lv,_⟩ := Bridge.Receiver.BridgeLeaf.Trace.embedding v x o vi (rim17 D hb).1
    (fun j eq => xdeep (eq ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)))
    (fun j k eq => oQ k (eq ▸ shQ (Finset.mem_image_of_mem v (Finset.mem_univ j))))
    (fun k eq => oQ k (eq ▸ xq))
  have getS (j : Fin 9) : ∃ k,o k=P.supporter (e j) := by
    have mem : P.supporter (e j) ∈ Finset.univ.image (ownerAt D hb) := by
      rw [(rim17 D hb).2.1]
      exact P.genuine_owner (e j)
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp mem
    exact ⟨k,eq⟩
  choose support supp using getS
  have getW (i : Slot) : ∃ j,v j=X.w i := by
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp (mapped.symm ▸ X.shell i)
    exact ⟨j,eq⟩
  choose side third using getW
  let T : Frame := ⟨side,support⟩
  have S (j : Fin 9) : (vertices T (.inr j)).image l=supportTri P (e j) := by
    have next : finRotate P.size (e j) = e (j+1) := Bridge.Receiver.BridgeLeaf.Trace.rotate_cast hs j
    simp only [vertices,T,Finset.image_insert,Finset.image_singleton,lv,lo,supp,
      supportTri,v,next]
  have W (i : Slot) : (vertices T (.inl i)).image l=rimTriple D hb X.w i := by
    simp only [vertices,T,Finset.image_insert,Finset.image_singleton,lv,lo,third,rimTriple,o]
  let Y : Bridge.Receiver.BridgeLeaf.Window.Realization D hb (rows T) := ⟨l,lo,fun f hf => by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hf
    cases a with
    | inl i => rw [W]; exact X.side i
    | inr j => rw [S]; exact P.outside _⟩
  refine ⟨T,Y,lv,supp,fun i => (lv _).trans (third i),?_,Bridge.Receiver.BridgeLeaf.Window.Floyd.necessary Y hc hu⟩
  intro f
  constructor
  · intro h
    rcases (X.allFaces f).mp h with core|⟨j,rfl⟩|⟨i,rfl⟩
    · exact Or.inl core
    · exact Or.inr ⟨.inr (e.symm j),by simpa only [e.apply_symm_apply] using S (e.symm j)⟩
    · exact Or.inr ⟨.inl i,W i⟩
  · rintro (core|⟨a,rfl⟩)
    · exact (Finset.mem_filter.mp core).1
    · exact Y.faces _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
