module

public import DiskCovering.N29.Lower.Residual.Nine.EarExterior
public import DiskCovering.N29.Lower.Residual.Twelve.OwnerWord
public import DiskCovering.N29.Lower.Residual.Orbit00Geometry

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (Exterior Frame Row exterior vertices)
open Bridge.Receiver.BridgeLeaf (Slot ownerAt prevOwner rim17 supportTri)
open DiskCovering.N29.Lower.Residual.Receiver (deep kept outer)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Residual.Receiver00
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1}

def actualRows (S : Finset Slot) (T : Frame) : Row→Finset Bridge.Receiver.BridgeLeaf.Window.Site
  | .inr j => vertices T (.inr j)
  | .inl i => if i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S then
        insert (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side i))) ((B17.K11.Classification.SeventeenEleven.Ear.Many.ends S i).image Bridge.Receiver.BridgeLeaf.Window.outer)
      else (start (prevOwner i)).image Bridge.Receiver.BridgeLeaf.Window.outer

private theorem prev : ∀ i : Slot,tip (prevOwner i)=i ∧ prevOwner (tip i)=i := by decide

theorem dropped {S : Finset Slot} {i : Slot} : i∉B17.K11.Classification.SeventeenEleven.Ear.Many.kept S ↔ prevOwner i∈S := by
  simp only [B17.K11.Classification.SeventeenEleven.Ear.Many.kept,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not,Finset.mem_image]
  constructor
  · rintro ⟨j,jm,rfl⟩;rwa [(prev j).2]
  · intro m;exact ⟨_,m,(prev i).1⟩

def rowFamily (S : Finset Slot) (T : Frame) : Bridge.Receiver.BridgeLeaf.Window.Rows := Finset.univ.image (actualRows S T)

structure RowGate (F : Bridge.Receiver.BridgeLeaf.Window.Rows) : Prop where
  checked : Bridge.Receiver.BridgeLeaf.Window.Floyd.check F=true

set_option genInjectivity false in
attribute [local irreducible] rowFamily in
/-- A removed tip repeats the shell symbol from the preceding kept slot for the Euler
calculation. Its own geometric row is the real OOO face of the original tip. -/
structure Labeled (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) where
  exterior : Exterior D Q hb P
  frame : Frame
  physical : Bridge.Receiver.BridgeLeaf.Window.Realization D hb (rowFamily (origins D hb) frame)
  shell : ∀ j : Fin 9,physical.l (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell j))=P.vertices (finCongr hs.symm j)
  support : ∀ j : Fin 9,ownerAt D hb (frame.support j)=P.supporter (finCongr hs.symm j)
  side : ∀ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),physical.l (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (frame.side i)))=exterior.actual.w i
  repeated : ∀ i∉B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),frame.side i=frame.side (prevOwner i)
  unique : Function.Injective (actualRows (origins D hb) frame)
  complete : ∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨
    ∃ a : Row,(actualRows (origins D hb) frame a).image physical.l=f
  gate : RowGate (rowFamily (origins D hb) frame)

theorem Labeled.gates {hs : P.size=9} (X : Labeled D Q hb P hs) :
    Bridge.Receiver.BridgeLeaf.Window.Floyd.check (rowFamily (origins D hb) X.frame)=true := X.gate.checked

set_option maxHeartbeats 600000 in
theorem labeled (X : Exterior D Q hb P) (hs : P.size=9) (full : Q=Finset.univ \ positiveOwners d)
    (hn : n=29) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : Nonempty (Labeled D Q hb P hs) := by
  let S := origins D hb
  let E := X.actual
  let e := finCongr hs.symm
  let v := fun j : Fin 9 => P.vertices (e j)
  let o := ownerAt D hb
  have vi : Function.Injective v := P.vertices.injective.comp e.injective
  have mapped : Finset.univ.image v=Finset.univ.image P.vertices := by
    ext x;constructor
    · rintro m;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m;exact Finset.mem_image_of_mem _ (Finset.mem_univ (e j))
    · rintro m;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
      exact Finset.mem_image.mpr ⟨e.symm j,Finset.mem_univ _,congrArg P.vertices (e.apply_symm_apply j)⟩
  have shQ : Finset.univ.image v⊆Q := mapped.symm ▸ P.vertex_set.symm ▸ Finset.filter_subset _ _
  have deep : ¬Q⊆Finset.univ.image v := by
    intro H;have le := Finset.card_le_card H
    rw [Finset.card_image_of_injective _ vi,Finset.card_univ,Fintype.card_fin] at le
    have cnt := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
    rw [←full,hb,Finset.card_univ,Fintype.card_fin] at cnt;omega
  obtain ⟨x,xq,xdeep⟩ := Finset.not_subset.mp deep
  have oQ (k) : o k∉Q := by
    have yes : o k∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
    rw [full];simp [yes]
  obtain ⟨l,lo,lv,_⟩ := Bridge.Receiver.BridgeLeaf.Trace.embedding v x o vi (rim17 D hb).1
    (fun j eq => xdeep (eq ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)))
    (fun j k eq => oQ k (eq ▸ shQ (Finset.mem_image_of_mem v (Finset.mem_univ j))))
    (fun k eq => oQ k (eq ▸ xq))
  have getS (j : Fin 9) : ∃ k,o k=P.supporter (e j) := by
    have found := P.genuine_owner (e j)
    change P.supporter (e j)∈positiveOwners d at found
    have found' : P.supporter (e j)∈Finset.univ.image o := (rim17 D hb).2.1.symm ▸ found
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp found'
    exact ⟨k,eq⟩
  choose support supp using getS
  let look (i : Slot) := if i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S then i else prevOwner i
  have live (i : Slot) : look i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S := by
    by_cases h : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S
    · simp [look,h]
    · simpa [look,h] using B17.K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb (dropped.mp h)
  have getW (i : Slot) : ∃ j,v j=E.w (look i) := by
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp (mapped.symm ▸ X.shell _ (live i));exact ⟨j,eq⟩
  choose side third using getW
  let T : Frame := ⟨side,support⟩
  have suppF (j : Fin 9) : (actualRows S T (.inr j)).image l=supportTri P (e j) := by
    simp only [actualRows,vertices,T,Finset.image_insert,Finset.image_singleton,lv,lo,supp,supportTri,v]
    have next : finRotate P.size (e j)=e (j+1) := Bridge.Receiver.BridgeLeaf.Trace.rotate_cast hs j
    rw [next]
  have wF (i : Slot) (m : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S) : (actualRows S T (.inl i)).image l=B17.K11.Classification.SeventeenEleven.Ear.Many.face E i := by
    simp only [actualRows,ite_eq_left m,Finset.image_insert,Finset.image_image,B17.K11.Classification.SeventeenEleven.Ear.Many.face,T]
    rw [lv,third,show look i=i by simp [look,m]]
    simp only [Function.comp_def,lo]
    rfl
  have eF (i : Slot) (m : i∉B17.K11.Classification.SeventeenEleven.Ear.Many.kept S) : (actualRows S T (.inl i)).image l=triangle D hb (prevOwner i) := by
    simp only [actualRows,ite_eq_right m,triangle,Finset.image_image,Function.comp_def,lo]
    rfl
  let Y : Bridge.Receiver.BridgeLeaf.Window.Realization D hb (Finset.univ.image (actualRows S T)) := ⟨l,lo,fun f m => by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp m
    cases a with
    | inr j => rw [suppF];exact P.outside _
    | inl i =>
      by_cases h : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S
      · rw [wF i h];exact E.actual i h
      · rw [eF i h];exact (Finset.mem_filter.mp (dropped.mp h)).2⟩
  have complete (f) : f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨ ∃ a : Row,(actualRows S T a).image Y.l=f := by
    constructor
    · intro m;rcases (X.complete f).mp m with core|⟨j,rfl⟩|⟨i,im,rfl⟩|⟨i,im,rfl⟩
      · exact Or.inl core
      · exact Or.inr ⟨.inr (e.symm j),by simpa only [e.apply_symm_apply] using suppF (e.symm j)⟩
      · exact Or.inr ⟨.inl i,wF i im⟩
      · have cut : tip i∉B17.K11.Classification.SeventeenEleven.Ear.Many.kept S := dropped.mpr ((prev i).2.symm ▸ im)
        exact Or.inr ⟨.inl (tip i),by simpa only [(prev i).2] using eF _ cut⟩
    · rintro (core|⟨a,rfl⟩)
      · exact (Finset.mem_filter.mp core).1
      · exact Y.faces _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have unique : Function.Injective (actualRows S T) := by
    let J := Finset.univ.image (actualRows S T)
    let c := onBlock D.labels.1 Q
    have cover : D.labels.1⊆c∪J.image (fun f => f.image l) := by
      intro f m
      rcases (complete f).mp m with a|⟨j,rfl⟩
      · exact Finset.mem_union_left _ a
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have k := Finset.card_le_card cover
    have a := Finset.card_union_le c (J.image (fun f => f.image l))
    have b := Finset.card_image_le (s:=J) (f:=fun f : Finset Bridge.Receiver.BridgeLeaf.Window.Site => f.image l)
    have q := X.core
    have sz := D.incidences.face_count
    have w : (Finset.univ : Finset Row).card=26 := by decide
    have upper : J.card≤26 := (Finset.card_image_le).trans_eq w
    change (onBlock D.labels.1 Q).card=13 at q
    change D.labels.1.card+(positiveOwners d).card+2=2*n at sz
    have one : J.card=(Finset.univ : Finset Row).card := by
      change D.labels.1.card≤(c∪J.image (fun f=>f.image l)).card at k
      change c.card=13 at q
      omega
    exact fun i j eq => (Finset.card_image_iff.mp one) (Finset.mem_univ _) (Finset.mem_univ _) eq
  have atSide (i : Slot) (m : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) :
      l (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side i)))=X.actual.w i := by
    change i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S at m
    have li : look i=i := ite_eq_left m
    exact (lv (side i)).trans ((third i).trans (congrArg E.w li))
  refine ⟨⟨X,T,Y,lv,supp,atSide,?_,unique,complete,
    ⟨Bridge.Receiver.BridgeLeaf.Window.Floyd.necessary Y hc hu⟩⟩⟩
  intro i m
  have h : prevOwner i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S := B17.K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb (dropped.mp m)
  change i∉B17.K11.Classification.SeventeenEleven.Ear.Many.kept S at m
  change side i=side (prevOwner i)
  apply vi
  rw [third,third,show look i=prevOwner i from ite_eq_right m,show look (prevOwner i)=prevOwner i from ite_eq_left h]

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
