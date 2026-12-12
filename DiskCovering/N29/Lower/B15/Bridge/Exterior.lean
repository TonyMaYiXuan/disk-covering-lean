module

public import DiskCovering.N29.Lower.B15.Bridge.PortOriginal
public import DiskCovering.N29.Lower.B15.FanMultiplicity

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore
open Residual.Bridge.Receiver.BridgeLeaf
open scoped Classical
noncomputable section
abbrev O := Fin 15
abbrev Row := O ⊕ (Shell ⊕ Bool)
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=15}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hk : P.size=10}

def support (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) (i : Shell) :=
  P.supporter (finCongr hk.symm i)

theorem support_face (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) (i : Shell) :
    ({boundary P hk i,boundary P hk (i+1),support P hk i}:Finset (Fin n))∈D.labels.1 := by
  have next {k : Nat} (e : k=10) (i : Shell) : finRotate k (finCongr e.symm i)=finCongr e.symm (i+1) := by
    subst k;exact (by decide +kernel : ∀ j : Shell,finRotate 10 j=j+1) i
  change ({P.vertices (finCongr hk.symm i),P.vertices (finCongr hk.symm (i+1)),
    P.supporter (finCongr hk.symm i)}:Finset (Fin n))∈D.labels.1
  have mem := P.outside (finCongr hk.symm i)
  rw [next hk i] at mem
  exact mem

structure Carriers (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=15)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) where
  x : Fin n
  y : Fin n
  first : O
  leaf : rest (positiveOwners d) Q={x}
  parent : Q.filter (fun j => j∈neighbors D.labels.1 x)={y}
  y_shell : y∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
  at_rim : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenStrip.marked D hb x={first,first+1}
  degree_faces : (sideFaces D.labels.1 (positiveOwners d) x).card=2
  fan : DiskCovering.N29.Lower.B15.Classification.FifteenFan.Original D hb
  endOwner : Bool→Fin n
  end_inj : Function.Injective endOwner
  owns : ∀ b,endOwner b∈positiveOwners d
  crossFace : ∀ b,({x,y,endOwner b}:Finset (Fin n))∈D.labels.1

def vertices (Z : Carriers D Q hb P hk) : Row→Finset (Fin n)
  | .inl i => DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run D hb Z.fan.third i
  | .inr (.inl i) => {boundary P hk i,boundary P hk (i+1),support P hk i}
  | .inr (.inr b) => {Z.x,Z.y,Z.endOwner b}

theorem face (Z : Carriers D Q hb P hk) (j : Row) : vertices Z j∈D.labels.1 := by
  rcases j with i|(i|b)
  · exact Z.fan.face i
  · exact support_face P hk i
  · exact Z.crossFace b

theorem exact_rows (Z : Carriers D Q hb P hk) (A : Autonomous d mark r D.labels Q) (hn : n=29)
    (count : (onBlock D.labels.1 Q).card=14) :
    Function.Injective (vertices Z) ∧ Finset.univ.image (vertices Z)=D.labels.1 \ onBlock D.labels.1 Q := by
  let owner := DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb
  let Oset := positiveOwners d
  let v := boundary P hk
  let o := support P hk
  have io : Function.Injective owner := D.listed.1.comp (finCongr hb.symm).injective
  have ow (i : O) : owner i∈Oset := by
    have mem := Finset.mem_image_of_mem D.owner (Finset.mem_univ (finCongr hb.symm i))
    rw [D.listed.2.1] at mem
    exact mem
  have sh (i : Shell) : v i∈Q := (Finset.mem_filter.mp (shellImage P hk ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))).1
  have bound (i : Shell) : o i∈Oset := P.genuine_owner _
  have notO {x : Fin n} (h : x∈Q) : x∉Oset := Finset.disjoint_left.mp A.nonowners h
  have notQ {x : Fin n} (h : x∈Oset) : x∉Q := fun HQ => notO HQ h
  have restX : Z.x∈rest Oset Q := Z.leaf.symm ▸ Finset.mem_singleton_self _
  have xo : Z.x∉Oset := fun h => (Finset.mem_sdiff.mp restX).2 (Finset.mem_union_right _ h)
  have xq : Z.x∉Q := fun h => (Finset.mem_sdiff.mp restX).2 (Finset.mem_union_left _ h)
  have yq : Z.y∈Q := (Finset.mem_filter.mp Z.y_shell).1
  have rimO (i : O) : vertices Z (.inl i)∩Oset={owner i,owner (i+1)} := by
    ext j;simp only [vertices,DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    have h := Z.fan.nonowner i;have a := ow i;have b := ow (i+1);change _∉Oset at h;dsimp only [owner] at *;grind
  have shellO (i : Shell) : vertices Z (.inr (.inl i))∩Oset={o i} := by
    ext j;simp only [vertices,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    have ha:=notO (sh i);have hb:=notO (sh (i+1));have hc:=bound i;change (j=v i ∨ j=v (i+1) ∨ j=o i) ∧ j∈Oset ↔ j=o i;grind
  have shellQ (i : Shell) : vertices Z (.inr (.inl i))∩Q={v i,v (i+1)} := by
    ext j;simp only [vertices,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    have ha:=sh i;have hb:=sh (i+1);have hc:=notQ (bound i);change (j=v i ∨ j=v (i+1) ∨ j=o i) ∧ j∈Q ↔ j=v i ∨ j=v (i+1);grind
  have bridgeO (b : Bool) : vertices Z (.inr (.inr b))∩Oset={Z.endOwner b} := by
    ext j;simp only [vertices,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    have yo:=notO yq;have endO:=Z.owns b;change _∈Oset at endO;grind
  have bridgeQ (b : Bool) : vertices Z (.inr (.inr b))∩Q={Z.y} := by
    ext j;simp only [vertices,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    have endQ:=notQ (Z.owns b);grind
  have ownerNe : ∀ i : O,i≠i+1 := by decide +kernel
  have shellNe : ∀ i : Shell,i≠i+1 := by decide +kernel
  have classify (j : Row) : ((vertices Z j∩Oset).card,(vertices Z j∩Q).card)=
      match j with | .inl _ => (2,(vertices Z j∩Q).card) | .inr (.inl _) => (1,2) | .inr (.inr _) => (1,1) := by
    rcases j with i|(i|b)
    · simp [rimO,io.ne (ownerNe i)]
    · simp [shellO,shellQ,v.injective.ne (shellNe i)]
    · simp [bridgeO,bridgeQ]
  have same {k : Nat} [NeZero k] (u : Fin k ↪ Fin n) (i j : Fin k)
      (rule : ∀ a b : Fin k,({a,a+1}:Finset (Fin k))={b,b+1} → a=b)
      (eq : ({u i,u (i+1)}:Finset (Fin n))={u j,u (j+1)}) : i=j := by
    apply rule i j;apply Finset.image_injective u.injective
    simpa only [Finset.image_insert,Finset.image_singleton] using eq
  have injective : Function.Injective (vertices Z) := by
    intro i j eq
    have c := (classify i).symm.trans ((congrArg (fun f : Finset (Fin n) => ((f∩Oset).card,(f∩Q).card)) eq).trans (classify j))
    have eo := congrArg (fun f : Finset (Fin n) => f∩Oset) eq
    have eq' := congrArg (fun f : Finset (Fin n) => f∩Q) eq
    rcases i with i|(i|i) <;> rcases j with j|(j|j) <;> try { simp at c }
    · apply congrArg Sum.inl
      rw [rimO,rimO] at eo
      exact same ⟨owner,io⟩ i j (by decide +kernel) eo
    · exact congrArg (fun i : Shell => Sum.inr (Sum.inl i)) (same v i j (by decide +kernel) (by simpa only [shellQ] using eq'))
    · exact congrArg (fun b : Bool => Sum.inr (Sum.inr b)) (Z.end_inj (by simpa only [bridgeO,Finset.singleton_inj] using eo))
  refine ⟨injective,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · rintro f m;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
    refine Finset.mem_sdiff.mpr ⟨face Z j,fun core => ?_⟩
    have sub := (Finset.mem_filter.mp core).2
    rcases j with i|(i|b)
    · exact notQ (ow i) (sub (by simp [vertices,DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run,owner]))
    · exact notQ (bound i) (sub (by simp [vertices,o]))
    · exact notQ (Z.owns b) (sub (by simp [vertices]))
  · have size := D.incidences.face_count
    have fortyone : D.labels.1.card=41 := by omega
    have sub : onBlock D.labels.1 Q ⊆ D.labels.1 := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset sub,count,fortyone,Finset.card_image_of_injective _ injective,
      Finset.card_univ];decide +kernel

theorem original (A : Autonomous d mark r D.labels Q) (hn : n=29) (hb : (positiveOwners d).card=15)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (shape : Profile D P 13 10 12 14 3)
    (leaf : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenStrip.LeafCase D Q hb) (fan : DiskCovering.N29.Lower.B15.Classification.FifteenFan.Original D hb) :
    ∃ Z : Carriers D Q hb P shape.2.1,Function.Injective (vertices Z) ∧
      Finset.univ.image (vertices Z)=D.labels.1 \ onBlock D.labels.1 Q := by
  obtain ⟨x,y,i,alone,ys,parent,mark,_,two⟩ := leaf
  obtain ⟨_,_,a,ao,b,bo,ab,fa,fb⟩ := parent_faces A alone parent
  let e : Bool→Fin n := fun side => if side then b else a
  have inj : Function.Injective e := by intro i j eq;cases i <;> cases j <;> simp_all [e]
  let Z : Carriers D Q hb P shape.2.1 := ⟨x,y,i,alone,parent,ys,mark,two,fan,e,inj,
    fun side => by cases side <;> simp_all [e],
    fun side => by cases side <;> simp_all [e]⟩
  exact ⟨Z,exact_rows Z A hn shape.2.2.2.1⟩

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior
