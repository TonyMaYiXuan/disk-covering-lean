module

public import DiskCovering.N29.Lower.B15.Bridge.Trace

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace
open DiskCovering.N29.Lower.Classification (Autonomous PairLabels PhysicalDiagram Rim ShellPatch cycleNext diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open Residual.Bridge.Receiver.BridgeLeaf (site_cases rest)
open DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior (Carriers Measurements)
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=15}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hk : P.size=10}
private theorem rim15_aux {b : ℕ} (o : Fin b→Fin n) (hb : b=15) :
    Finset.univ.image (fun i : Slot => o (finCongr hb.symm i))=Finset.univ.image o ∧
    PairLabels o=Finset.univ.image (fun i : Slot => (o (finCongr hb.symm i),o (finCongr hb.symm (nextOwner i)))) := by
  subst b
  have idR : ∀ i : Slot,cycleNext i=nextOwner i := by decide
  simp [PairLabels,idR]

theorem rim15 (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) :
    Function.Injective (DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb) ∧ Finset.univ.image (DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb)=positiveOwners d ∧
    D.labels.2=Finset.univ.image (fun i => (DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb i,DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (nextOwner i))) := by
  obtain ⟨H,J⟩ := rim15_aux D.owner hb
  exact ⟨D.listed.1.comp (finCongr hb.symm).injective,H.trans D.listed.2.1,D.listed.2.2.symm.trans J⟩


structure Realization (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) (fs : Finset (Finset Site)) where
  l : Site ↪ Fin n
  rim : ∀ k,l (outer k)=DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb k
  faces : ∀ f∈fs,f.image l∈D.labels.1

structure Physical (Z : Carriers D Q hb P hk) (T : Frame) (Y : Realization D hb (rows T)) : Prop where
  first : T.first=Z.first
  parent : Y.l (inner 0)=Z.y
  leaf : Y.l (inner 10)=Z.x
  shellOrder : ∃ a : Fin 10,∀ j,Y.l (inner (shell j))=DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.boundary P hk (a+j) ∧
    DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (T.support j)=DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.support P hk (a+j)
  sides : ∀ i,Y.l (inner (T.side i))=Z.fan.third i
  exactFaces : ∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨ ∃ a : Row,(vertices T a).image Y.l=f
  supportCount : (Finset.univ.image T.support).card=(Finset.univ.image P.supporter).card
  starts : T.side T.first=10
  sideCount : ∀ s,(Finset.univ.filter (fun i => T.side i=s)).card≤2

theorem physical (A : Autonomous d mark r D.labels Q) (Z : Carriers D Q hb P hk) (M : Measurements Z)
    (cover : Finset.univ.image (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.vertices Z)=D.labels.1 \ onBlock D.labels.1 Q) :
    ∃ (T : Frame) (Y : Realization D hb (rows T)),Physical Z T Y := by
  let own := DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb
  let b := DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.boundary P hk
  let sup := DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.support P hk
  have ownM (i : Slot) : own i∈positiveOwners d := (rim15 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have sh (i : Fin 10) : b i∈Q := (Finset.mem_filter.mp
    (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.shellImage P hk ▸ Finset.mem_image_of_mem b (Finset.mem_univ i))).1
  have xr : Z.x∈rest (positiveOwners d) Q := Z.leaf.symm ▸ Finset.mem_singleton_self _
  have xq : Z.x∉Q := fun h => (Finset.mem_sdiff.mp xr).2 (Finset.mem_union_left _ h)
  have xo : Z.x∉positiveOwners d := fun h => (Finset.mem_sdiff.mp xr).2 (Finset.mem_union_right _ h)
  obtain ⟨a,_,az⟩ := Finset.mem_image.mp ((DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.shellImage P hk).symm ▸ Z.y_shell)
  let v := fun j : Fin 10 => b (a+j)
  have zero : v 0=Z.y := by simpa [v,b] using az
  obtain ⟨l,os,ss,xs⟩ := embedding v Z.x own (fun j k eq => add_left_cancel (b.injective eq))
    (rim15 D hb).1 (fun j eq => xq (by rw [←eq]; exact sh (a+j)))
    (fun j k eq => Finset.disjoint_left.mp A.nonowners (sh (a+j)) (by change v j∈positiveOwners d; rw [eq]; exact ownM k))
    (fun k eq => xo (by rw [eq]; exact ownM k))
  have parent : l (inner 0)=Z.y := (ss 0).trans zero
  have chooseOwner (j : Fin 10) : ∃ k : Slot,own k=sup (a+j) := by
    have mem : sup (a+j)∈Finset.univ.image own := by
      dsimp only [own]
      rw [(rim15 D hb).2.1]
      exact P.genuine_owner (finCongr hk.symm (a+j))
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp mem
    exact ⟨k,eq⟩
  choose support supportEq using chooseOwner
  have selectSide (k : Slot) : ∃ u : Small,l (inner u)=Z.fan.third k := by
    rcases site_cases Z.x Z.leaf (Z.fan.third k) with q|owner|leaf
    · have ne : Z.fan.third k≠own k := fun eq => Z.fan.nonowner k (eq.symm ▸ ownM k)
      have adj := adjacent_of_face (Z.fan.face k) ne (by simp [DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run]) (by simp [DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run,own])
      have inside : Z.fan.third k∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) :=
        Finset.mem_filter.mpr ⟨q,own k,ownM k,mem_neighbors.mp adj⟩
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp ((DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.shellImage P hk).symm ▸ inside)
      exact ⟨shell (j-a),(ss _).trans (by change b (a+(j-a))=_;rw [show a+(j-a)=j by abel];exact eq)⟩
    · exact (Z.fan.nonowner k owner).elim
    · exact ⟨10,xs.trans leaf.symm⟩
  choose side sideEq using selectSide
  let T : Frame := ⟨side,support,Z.first⟩
  have rimMap (k : Slot) : (vertices T (.inl k)).image l=DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.vertices Z (.inl k) := by
    simp only [vertices,T,Finset.image_insert,Finset.image_singleton,sideEq,os,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.vertices,DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run,own,nextOwner]
  have shellMap (j : Fin 10) : (vertices T (.inr (.inl j))).image l=DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.vertices Z (.inr (.inl (a+j))) := by
    simp only [vertices,Finset.image_insert,Finset.image_singleton,T,ss,os,supportEq,v,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.vertices,b,sup,add_assoc]
  let endAt := fun f : Bool => own (if f then Z.first+2 else Z.first)
  have ends : Finset.univ.image endAt=Finset.univ.image Z.endOwner := by
    rw [M.ends];ext z;simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨f,rfl⟩;cases f <;> simp [endAt,own]
    · rintro (rfl|rfl)
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
  have crossMap (f : Bool) : (vertices T (.inr (.inr f))).image l={Z.x,Z.y,endAt f} := by
    cases f <;> simp [vertices,T,xs,parent,os,finish,endAt]
  have sets : (rows T).image (fun f => f.image l)=Finset.univ.image (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.vertices Z) := by
    rw [rows,Finset.image_image]
    ext f;simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨k,rfl⟩
      rcases k with i|(j|c)
      · exact ⟨.inl i,(rimMap i).symm⟩
      · exact ⟨.inr (.inl (a+j)),(shellMap j).symm⟩
      · have m := ends ▸ Finset.mem_image_of_mem endAt (Finset.mem_univ c)
        obtain ⟨e,_,eq⟩ := Finset.mem_image.mp m
        exact ⟨.inr (.inr e),by rw [crossMap];simp only [DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.vertices,eq]⟩
    · rintro ⟨k,rfl⟩
      rcases k with i|(j|c)
      · exact ⟨.inl i,rimMap i⟩
      · exact ⟨.inr (.inl (j-a)),by rw [shellMap,show a+(j-a)=j by abel]⟩
      · have m := ends.symm ▸ Finset.mem_image_of_mem Z.endOwner (Finset.mem_univ c)
        obtain ⟨e,_,eq⟩ := Finset.mem_image.mp m
        exact ⟨.inr (.inr e),by rw [crossMap,eq];rfl⟩
  have exterior := sets.trans cover
  let Y : Realization D hb (rows T) := ⟨l,os,fun f m => (Finset.mem_sdiff.mp
    (exterior ▸ Finset.mem_image_of_mem (fun g : Finset Site => g.image l) m)).1⟩
  refine ⟨T,Y,rfl,parent,xs,⟨a,fun j => ⟨ss j,supportEq j⟩⟩,sideEq,?_,?_,?_,?_⟩
  · intro f
    have ex : f∈D.labels.1 \ onBlock D.labels.1 Q ↔ ∃ a : Row,(vertices T a).image l=f := by
      rw [←exterior,rows,Finset.image_image];simp
    rw [←ex];constructor
    · intro m;by_cases q : f∈onBlock D.labels.1 Q
      · exact Or.inl q
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨m,q⟩)
    · rintro (q|m)
      · exact (Finset.mem_filter.mp q).1
      · exact (Finset.mem_sdiff.mp m).1
  · have range : (Finset.univ.image support).image own=Finset.univ.image P.supporter := by
      rw [Finset.image_image];ext z;simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
      constructor
      · rintro ⟨j,rfl⟩;exact ⟨finCongr hk.symm (a+j),(supportEq j).symm⟩
      · rintro ⟨i,rfl⟩;let j := finCongr hk i
        exact ⟨j-a,(supportEq _).trans (by rw [show a+(j-a)=j by abel];simp [sup,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.support,j])⟩
    rw [←range,Finset.card_image_of_injective _ (rim15 D hb).1]
  · have val := l.injective ((sideEq Z.first).trans (((M.fan Z.first).mpr (Or.inl rfl)).trans xs.symm))
    apply Fin.ext
    change (inner (side Z.first)).val=(inner 10).val
    exact congrArg (fun i : Site => i.val) val
  · intro s
    have eq : Finset.univ.filter (fun i => side i=s)=Finset.univ.filter (fun i => Z.fan.third i=l (inner s)) := by
      ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,←sideEq,l.injective.eq_iff]
      constructor
      · exact congrArg inner
      · intro h
        apply Fin.ext
        change (inner (side i)).val=(inner s).val
        exact congrArg (fun k : Site => k.val) h
    exact eq.symm ▸ Z.fan.atMostTwo (l (inner s))

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace
