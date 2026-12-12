module

public import DiskCovering.N29.Lower.Residual.Twelve.OwnerCanonical
meta import DiskCovering.N29.Lower.Residual.Twelve.OwnerCanonical

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
open DiskCovering.N29.Lower.Residual.Receiver (Row deep edges outer shell)
open Bridge.Receiver.BridgeLeaf (Slot ownerAt)
open DiskCovering.N29.Lower.Classification
open scoped BigOperators Classical Fin.NatCast
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9}
variable {Y : Worded A Q hb P hs}

def siteTurn (v : S) (f : Bool) (j : S) := if f then v-j else v+j
def tokenTurn (v : S) (f : Bool) (j : S) := if f then v-j-1 else v+j

def CanonicalAnnulus.w (K : CanonicalAnnulus Y) := multiplicity (relabel K.action Y.frame)
def CanonicalAnnulus.o (K : CanonicalAnnulus Y) (i : Slot) := ownerAt A hb (own K.action i)
def CanonicalAnnulus.s (K : CanonicalAnnulus Y) (j : S) := patchSite P hs (siteTurn K.read.origin K.read.flip j)

private theorem owner_shape : ∀ a j i,
    ({Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell j),Bridge.Receiver.BridgeLeaf.Window.outer (own a i),Bridge.Receiver.BridgeLeaf.Window.outer (own a (i+1))}:Finset Bridge.Receiver.BridgeLeaf.Window.Site)=
      rimSide j (side a i) := by native_decide
private theorem edge_shape : ∀ v f j i,
    ({Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (siteTurn v f j)),Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (siteTurn v f (j+1))),Bridge.Receiver.BridgeLeaf.Window.outer i}:
      Finset Bridge.Receiver.BridgeLeaf.Window.Site)=shellEdge (tokenTurn v f j) i := by native_decide

/-- All 17 SOO and 9 SSO source rows map to actual original disk faces.
Shell, owner and cursor origins are fixed together, even when the
lexicographically first representative reverses the original outer circle. -/
theorem CanonicalAnnulus.faces (K : CanonicalAnnulus Y) :
    (∀ i : Slot,({K.s (cursor K.w (i.val+1):S),K.o i,K.o (i+1)}:Finset (Fin n))∈A.labels.1) ∧
    (∀ i : Slot,∀ j : ℕ,j<K.w i-1 →
      let e : S := ((cursor K.w i.val+j:ℕ):S)
      ({K.s e,K.s (e+1),K.o i}:Finset (Fin n))∈A.labels.1) := by
  let v := K.read.origin
  let f := K.read.flip
  have label (j : S) : Y.geom.l (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (siteTurn v f j)))=K.s j := Y.shell _
  have owner (i : Slot) : Y.geom.l (Bridge.Receiver.BridgeLeaf.Window.outer (own K.action i))=K.o i := Y.geom.rim _
  constructor
  · intro i
    have row := Y.geom.faces _ (Finset.mem_image_of_mem _ (Finset.mem_univ (.inl (side K.action i) : Row)))
    let k : S := (cursor K.w (i.val+1):S)
    have pick : Y.frame.side (side K.action i)=siteTurn v f k := K.read.sides i
    change (rimSide (Y.frame.side (side K.action i)) (side K.action i)).image Y.geom.l∈A.labels.1 at row
    rw [pick,←owner_shape K.action (siteTurn v f k) i] at row
    simpa only [Finset.image_insert,Finset.image_singleton,label,owner] using row
  · intro i j limit
    let k : S := ((cursor K.w i.val+j:ℕ):S)
    have token : Y.frame.support (tokenTurn v f k)=own K.action i := by
      apply (inverse_iff _ _ _).mp
      have h := K.read.edges i j limit
      simpa only [relabel, edgeAt, tokenTurn, v, f, k, CanonicalAnnulus.w] using h
    have row := Y.geom.faces _ (Finset.mem_image_of_mem _ (Finset.mem_univ (.inr (tokenTurn v f k) : Row)))
    change (shellEdge (tokenTurn v f k) (Y.frame.support (tokenTurn v f k))).image Y.geom.l∈A.labels.1 at row
    rw [token,←edge_shape v f k (own K.action i)] at row
    simpa only [Finset.image_insert,Finset.image_singleton,label,owner] using row

private theorem slot_perm : ∀ v f,Function.Bijective (siteTurn v f) := by decide
private theorem mask_perm : ∀ v f,∀ p∈patterns,Finset.univ.filter (fun j => siteTurn v f j∈p)∈patterns := by native_decide
private theorem chord_slot : ∀ v f (i : S),∃ k : S,
    ({k,k+1,k+2}:Finset S).image (siteTurn v f)={i,i+1,i+2} := by native_decide
private theorem edge_slot : ∀ v f (k : S),∃ j : S, ({k,k+1}:Finset S).image (siteTurn v f)={j,j+1} := by decide

/-- The shared deep site, optional submask, and every face-center
equidistance from the 72 alternatives survive the *same* dihedral
change of labels as the canonical annulus. -/
def PatchSlots (P : ShellPatch (positiveOwners d) Q A.labels.1) (V : S→Fin n) : Prop :=
  (∃ i : S,∃ w,CoreRods A Q (({i,i+1,i+2}:Finset S).image V) w ∧
    ∀ j∈({i,i+1,i+2}:Finset S),∀ k∈({i,i+1,i+2}:Finset S),sqDist (d (V j)) (d (V k))≤(2*r)^2) ∨
  (∃ z∈Q \ Finset.univ.image P.vertices,∃ mask∈patterns,∀ m⊆mask,
    (∀ j∈m,sqDist (d z) (d (V j))≤(2*r)^2) ∧
    ∀ j∈m,j+1∈m → ∃ w,CoreRods A Q ({z,V j,V (j+1)}:Finset (Fin n)) w)

def CanonicalAnnulus.HasPatch (K : CanonicalAnnulus Y) : Prop := PatchSlots P K.s

theorem patch_slots (origin : S) (flip : Bool) (geo : PatchGeometry P hs) :
    PatchSlots P (fun k=>patchSite P hs (siteTurn origin flip k)) := by
  let u := siteTurn origin flip
  let V:=fun j=>patchSite P hs (u j)
  have image (m : Finset S) : m.image V=(m.image u).image (patchSite P hs) := by
    rw [Finset.image_image];rfl
  rcases geo with ⟨i,w,rods,jump⟩|⟨F,spec⟩
  · obtain ⟨k,slot⟩ := chord_slot origin flip i
    have ht : ({k,k+1,k+2}:Finset S).image V=chordFace P hs i := by
      rw [image,slot];simp [chordFace]
    refine Or.inl ⟨k,w,ht.symm ▸ rods,fun j hj a ha =>
      jump _ (ht ▸ Finset.mem_image_of_mem _ hj) _ (ht ▸ Finset.mem_image_of_mem _ ha)⟩
  · let mask := Finset.univ.filter (fun j => u j∈F.mask)
    refine Or.inr ⟨F.site,F.deep,mask,mask_perm _ _ _ F.marked,fun m sub => ?_⟩
    have included : m.image u⊆F.mask := by
      intro j hj;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj;exact (Finset.mem_filter.mp (sub hx)).2
    obtain ⟨edges,w,H⟩ := spec (m.image u) included
    refine ⟨fun j hj => edges _ (Finset.mem_image_of_mem _ hj),fun j hj next => ?_⟩
    obtain ⟨k,hk⟩ := edge_slot origin flip j
    have pairSet : ({k,k+1}:Finset S)⊆m.image u := by
      rw [←hk];exact Finset.image_mono u (Finset.insert_subset_iff.mpr ⟨hj,Finset.singleton_subset_iff.mpr next⟩)
    have pairPhysical : ({V j,V (j+1)}:Finset (Fin n))=
        {patchSite P hs k,patchSite P hs (k+1)} := by
      simpa only [Finset.image_insert,Finset.image_singleton] using
        (image ({j,j+1}:Finset S)).trans (congrArg (fun s : Finset S => s.image (patchSite P hs)) hk)
    exact ⟨w k,by rw [pairPhysical];exact H k (pairSet (by simp)) (pairSet (by simp))⟩

theorem CanonicalAnnulus.patch (K : CanonicalAnnulus Y) (geo : PatchGeometry P hs) : K.HasPatch :=
  patch_slots K.read.origin K.read.flip geo

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
