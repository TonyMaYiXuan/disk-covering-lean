module

public import DiskCovering.N29.Lower.B17.K11.Ear
public import DiskCovering.N29.Lower.B17.K10.BridgeEars
meta import DiskCovering.N29.Lower.B17.K11.Ear
meta import DiskCovering.N29.Lower.B17.K10.BridgeEars

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K10.Classification.SeventeenTen.BridgeEars
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def origins (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) :=
  Finset.univ.filter (fun i : Slot => triangle D hb i∈D.labels.1)
def close (a b : Slot) : Bool := decide (steps a b≤2 ∨ steps b a≤2)
theorem triples : ∀ a b c : Slot,a≠b → a≠c → b≠c → close a b → close a c → close b c →
    ∃ i : Slot,start i={a,b,c} := by native_decide
private theorem shifts : ∀ i : Slot,i≠tip i ∧ i≠nextOwner (tip i) ∧ tip i≠nextOwner (tip i) ∧
    nextOwner (nextOwner (tip i))≠i ∧ nextOwner (nextOwner (tip i))≠nextOwner (tip i) ∧
    nextOwner (nextOwner (tip i))≠tip i ∧ steps i (nextOwner (tip i))=2 := by decide

theorem isolated_tip (D : PhysicalDiagram d mark r) {hb : (positiveOwners d).card=17} {i : Slot}
    (m : i∈origins D hb) :
    ∀ u∈neighbors D.labels.1 (ownerAt D hb (tip i)),u=ownerAt D hb i ∨ u=ownerAt D hb (nextOwner (tip i)) := by
  let o := ownerAt D hb
  have face := (Finset.mem_filter.mp m).2
  have idx := shifts i
  have diag : o (nextOwner (tip i))∈neighbors D.labels.1 (o i) :=
    adjacent_of_face face ((rim17 D hb).1.ne idx.2.1) (Finset.mem_image_of_mem _ (by simp [start]))
      (Finset.mem_image_of_mem _ (by simp [start]))
  have key : tip i=i+1 := (show ∀ a : Slot,tip a=a+1 by decide) i
  have all := Residual.Receiver.BridgeLeaf.Cut.ear_tip D hb diag idx.2.2.2.2.2.2
  simpa only [key] using all

/-- On the short-chord branch the finite original OO face table is exactly
the image of the surviving ordinary ear starts. No two actual tips are
neighbors on the rim, and no tip can support an original shell edge. -/
theorem enumerate (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (h : short D hb) :
    owners D=(origins D hb).image (triangle D hb) ∧
    (∀ i∈origins D hb,tip i∉origins D hb ∧ ∀ k,P.supporter k≠ownerAt D hb (tip i)) := by
  let o := ownerAt D hb
  have oi := (rim17 D hb).1
  have O := (rim17 D hb).2.1
  have owns (j : Slot) : o j∈positiveOwners d := O ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  constructor
  · ext f;constructor
    · intro mem
      obtain ⟨hf,sub⟩ := Finset.mem_filter.mp mem
      have k := (D.incidences.faces f hf).1
      obtain ⟨x,y,z,xy,xz,yz,eq⟩ := Finset.card_eq_three.mp k
      have label (x) (hx : x∈f) : ∃ i,o i=x := by
        obtain ⟨i,_,e⟩ := Finset.mem_image.mp (O.symm ▸ sub hx);exact ⟨i,e⟩
      obtain ⟨a,rfl⟩ := label x (by rw [eq];simp)
      obtain ⟨b,rfl⟩ := label y (by rw [eq];simp)
      obtain ⟨c,rfl⟩ := label z (by rw [eq];simp)
      have near (j k : Slot) (ne : o j≠o k) (jf : o j∈f) (kf : o k∈f) : close j k :=
        decide_eq_true (h j k (adjacent_of_face hf ne jf kf))
      have am : o a∈f := by rw [eq];simp
      have bm : o b∈f := by rw [eq];simp
      have cm : o c∈f := by rw [eq];simp
      obtain ⟨i,e⟩ := triples a b c (fun s => xy (congrArg o s)) (fun s => xz (congrArg o s))
        (fun s => yz (congrArg o s)) (near a b xy am bm) (near a c xz am cm) (near b c yz bm cm)
      have fi : triangle D hb i=f := by rw [triangle,e,eq];simp [o]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fi.symm ▸ hf⟩,fi⟩
    · intro m
      obtain ⟨i,ii,rfl⟩ := Finset.mem_image.mp m
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ii).2,?_⟩
      intro v hv;obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv;exact owns k
  · intro i m
    have block := isolated_tip D m
    have sh := shifts i
    constructor
    · intro next
      let j := nextOwner (nextOwner (tip i))
      have nf := (Finset.mem_filter.mp next).2
      have cut : o j∈neighbors D.labels.1 (o (tip i)) :=
        adjacent_of_face nf (oi.ne sh.2.2.2.2.2.1.symm) (Finset.mem_image_of_mem _ (by simp [start]))
          (Finset.mem_image_of_mem _ (by simp [start,j,tip]))
      rcases block _ cut with a|b
      · exact sh.2.2.2.1 (oi a)
      · exact sh.2.2.2.2.1 (oi b)
    · intro k eq
      have face := P.outside k
      have non := Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp (P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))).1)
      have diff : P.supporter k≠P.vertices k := fun e => non (e ▸ P.genuine_owner k)
      have near := adjacent_of_face face diff (by simp) (by simp)
      rw [eq] at near
      rcases block _ near with a|b
      · exact non (a.symm ▸ owns i)
      · exact non (b.symm ▸ owns (nextOwner (tip i)))

def Multiple (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop :=
  owners D=(origins D hb).image (triangle D hb) ∧ 2≤(origins D hb).card ∧
    (∀ i∈origins D hb,tip i∉origins D hb ∧ ∀ k,P.supporter k≠ownerAt D hb (tip i))

theorem multiple (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (h : short D hb) (present : ∃ f∈D.labels.1,f⊆positiveOwners d) (non : ¬∃ i,Single D hb i) :
    Multiple D hb P := by
  obtain ⟨image,free⟩ := enumerate D hb P A h
  refine ⟨image,?_,free⟩
  obtain ⟨f,hf,sub⟩ := present
  have h : f∈(origins D hb).image (triangle D hb) := image ▸ Finset.mem_filter.mpr ⟨hf,sub⟩
  obtain ⟨i,ii,eq⟩ := Finset.mem_image.mp h
  have pos := Finset.card_pos.mpr ⟨i,ii⟩
  by_contra! low
  obtain ⟨j,z⟩ := Finset.card_eq_one.mp (show (origins D hb).card=1 by omega)
  rw [z,Finset.image_singleton] at image
  exact non ⟨j,image⟩

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear
