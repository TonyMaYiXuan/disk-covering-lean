module

public import DiskCovering.N29.Lower.B15.Bridge.Exterior

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch cycleNext positiveOwners rimEdges switchPoint)
open Geometry.Basic (sqNorm)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore Residual.Bridge.Receiver.BridgeLeaf
open scoped Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=15} {P : ShellPatch (positiveOwners d) Q D.labels.1}
variable {hk : P.size=10}

def handover (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) (i : O) := switchPoint D.turns (finCongr hb.symm i)

structure Measurements (Z : Carriers D Q hb P hk) : Prop where
  rods : ∃ w : Row→Point,∀ i,Residual.Receiver.BridgeLeaf.Twelve.Irregular.FaceRods d r (vertices Z i) (w i)
  hand : ∀ i : O,sqNorm (handover D hb i)=1 ∧
    sqDist (handover D hb i) (d (DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb i))=sqDist (handover D hb i) (d (DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (i+1))) ∧
    sqDist (handover D hb i) (d (DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb i))≤r^2
  fan : ∀ i : O,Z.fan.third i=Z.x ↔ i=Z.first ∨ i=Z.first+1
  ends : Finset.univ.image Z.endOwner={DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb Z.first,DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (Z.first+2)}

theorem measured (Z : Carriers D Q hb P hk) (A : Autonomous d mark r D.labels Q) (h : covers n d r)
    (inj : Function.Injective (vertices Z)) : Measurements Z := by
  let o := DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb
  have owns (i : O) : o i∈positiveOwners d := D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have oi : Function.Injective o := D.listed.1.comp (finCongr hb.symm).injective
  have xRest : Z.x∈rest (positiveOwners d) Q := Z.leaf.symm ▸ Finset.mem_singleton_self _
  have xo : Z.x∉positiveOwners d := fun m => (Finset.mem_sdiff.mp xRest).2 (Finset.mem_union_right _ m)
  have yQ : Z.y∈Q := (Finset.mem_filter.mp Z.y_shell).1
  have yo := Finset.disjoint_left.mp A.nonowners yQ
  have d4 : (neighbors D.labels.1 Z.x).card=4 := by
    have split := (parent_faces A Z.leaf Z.parent).2.1
    have all : (sideFaces D.labels.1 (positiveOwners d) Z.x).card=2 := Z.degree_faces
    omega
  let F := D.labels.1
  have non (i : O) : o i≠Z.x := fun e => xo (e ▸ owns i)
  have one (i : O) {f : Finset (Fin n)} (hf : f∈F) (m : o i∈f) (nextMem : o (i+1)∈f) :
      f=DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run D hb Z.fan.third i := by
    let e : Finset (Fin n) := {o i,o (i+1)}
    have real := Z.fan.face i
    have inc : e⊆DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run D hb Z.fan.third i := by simp [e,o,DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run]
    have cnt := D.incidences.recurs.edge_incidence real inc (Finset.card_pair (oi.ne ((by decide : ∀ i : O,i≠i+1) _)))
    have onRim := DiskCovering.N29.Lower.B15.Classification.FifteenOwner.rim D hb i
    change (F.filter (fun f => e⊆f)).card=(if e∈rimEdges D.labels.2 then 1 else 2) at cnt
    rw [ite_eq_left onRim] at cnt
    exact Finset.card_le_one.mp cnt.le f (Finset.mem_filter.mpr ⟨hf,Finset.insert_subset_iff.mpr ⟨m,Finset.singleton_subset_iff.mpr nextMem⟩⟩) _ (Finset.mem_filter.mpr ⟨real,inc⟩)
  have fan (i : O) : Z.fan.third i=Z.x ↔ i=Z.first ∨ i=Z.first+1 := by
    have rule : i∈DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenStrip.marked D hb Z.x ↔ Z.fan.third i=Z.x := by
      rw [DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenStrip.marked,Finset.mem_filter]
      constructor
      · rintro ⟨_,m⟩
        have same := one i m (by simp [DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenStrip.rimFace,o]) (by simp [DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenStrip.rimFace,o])
        have inc : Z.x∈DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run D hb Z.fan.third i := same ▸ (by simp [DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenStrip.rimFace] : Z.x∈DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenStrip.rimFace D hb Z.x i)
        exact (by simpa [DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run,Ne.symm (non i),Ne.symm (non (i+1)),o] using inc : Z.x=Z.fan.third i).symm
      · intro eq
        refine ⟨Finset.mem_univ _,?_⟩
        have raw := Z.fan.face i
        change ({Z.fan.third i,o i,o (i+1)}:Finset (Fin n))∈F at raw
        rw [eq] at raw
        change ({o i,o (i+1),Z.x}:Finset (Fin n))∈F
        convert raw using 1
        ext z; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
    rw [←rule,Z.at_rim];simp
  have distinctSlots : ∀ i : O,({i,i+1,i+2}:Finset O).card=3 := by decide +kernel
  let s := Z.first
  let M : Finset (Fin n) := ({s,s+1,s+2}:Finset O).image o
  let four := insert Z.y M
  have ye : Z.y∉M := by intro hm;obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hm;exact yo (eq ▸ owns j)
  have real (i : O) (hi : i=s ∨ i=s+1) : ({Z.x,o i,o (i+1)}:Finset (Fin n))∈D.labels.1 := by
    simpa only [DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run,(fan i).mpr hi,o] using Z.fan.face i
  have inA := real s (Or.inl rfl)
  have inB := real (s+1) (Or.inr rfl)
  have next : (s+1)+1=s+2 := (by decide : ∀ u : O,(u+1)+1=u+2) s
  rw [next] at inB
  have ya := (Finset.mem_filter.mp (Z.parent.symm ▸ Finset.mem_singleton_self _)).2
  have sub : four⊆neighbors D.labels.1 Z.x := by
    apply Finset.insert_subset_iff.mpr ⟨ya,?_⟩
    intro z hm;obtain ⟨j,atSlot,rfl⟩ := Finset.mem_image.mp hm
    rcases (show j=s ∨ j=s+1 ∨ j=s+2 by simpa using atSlot) with rfl|rfl|rfl
    · exact adjacent_of_face inA (non _).symm (by simp) (by simp)
    · exact adjacent_of_face inA (non _).symm (by simp) (by simp)
    · exact adjacent_of_face inB (non _).symm (by simp) (by simp)
  have eqN := Finset.eq_of_subset_of_card_le sub (by
    rw [d4,show four.card=M.card+1 from Finset.card_insert_of_notMem ye,Finset.card_image_of_injective _ oi,distinctSlots])
  have noMiddle (b : Bool) : Z.endOwner b≠o (s+1) := by
    intro same
    let T := F.filter (fun f => Z.x∈f ∧ o (s+1)∈f)
    let a : Row := .inl s
    let c : Row := .inl (s+1)
    let g : Row := .inr (.inr b)
    have m1 : vertices Z a∈T := Finset.mem_filter.mpr ⟨face Z _,by simp [vertices,a,DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run,(fan s).mpr (Or.inl rfl),o]⟩
    have m2 : vertices Z c∈T := Finset.mem_filter.mpr ⟨face Z _,by simp [vertices,c,DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run,(fan (s+1)).mpr (Or.inr rfl),o]⟩
    have m3 : vertices Z g∈T := Finset.mem_filter.mpr ⟨face Z _,by simp [vertices,g,same]⟩
    have little : ({a,c,g}:Finset Row).image (vertices Z)⊆T := by simpa [Finset.insert_subset_iff] using And.intro m1 (And.intro m2 m3)
    have lim := pair_at_most_two D (non (s+1)).symm
    have count := Finset.card_le_card little
    have three : ({a,c,g}:Finset Row).card=3 := by simp [a,c,g,(by decide : ∀ i : O,i≠i+1) s]
    rw [Finset.card_image_of_injective _ inj,three] at count
    exact (by change T.card≤2 at lim;omega : False)
  have endpoints : Finset.univ.image Z.endOwner=({o s,o (s+2)}:Finset (Fin n)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v mem;obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp mem
      have adj := adjacent_of_face (Z.crossFace b) (show Z.x≠Z.endOwner b from fun e => xo (e.symm ▸ Z.owns b)) (by simp) (by simp)
      rw [←eqN] at adj
      rcases Finset.mem_insert.mp adj with eq|inside
      · exact (yo (eq ▸ Z.owns b)).elim
      · obtain ⟨j,jm,eq⟩ := Finset.mem_image.mp inside
        rcases (show j=s ∨ j=s+1 ∨ j=s+2 by simpa using jm) with rfl|rfl|rfl
        · simp [←eq]
        · exact (noMiddle b eq.symm).elim
        · simp [←eq]
    · rw [Finset.card_image_of_injective _ Z.end_inj,Finset.card_univ];exact Finset.card_le_two
  choose w paid using fun j => Residual.Receiver.BridgeLeaf.Twelve.Irregular.face_data (A:=D) h (face Z j)
  refine ⟨⟨w,paid⟩,?_,fan,endpoints⟩
  intro i
  have next {k : Nat} (e : k=15) (i : O) : cycleNext (finCongr e.symm i)=finCongr e.symm (i+1) := by
    subst k;apply Fin.ext;rfl
  simpa only [handover,DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner,next hb] using D.arcs.closed_arcs.switch_incidence h (finCongr hb.symm i)

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior
