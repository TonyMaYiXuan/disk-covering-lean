module

public import DiskCovering.N29.Lower.B17.K11.ManyEar

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.Many
open DiskCovering.N29.Lower.Classification (Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.B17.Classification.SeventeenEleven (MarkedRing ringFace)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf Exact.Interval
open scoped Classical BigOperators
noncomputable section
variable {k : ℕ}
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

def face (E : Packet D hb) (i : Slot) := insert (E.w i) ((ends (origins D hb) i).image (ownerAt D hb))
def advance (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Slot) :=
  ownerTurn D hb i+(if i∈origins D hb then ownerTurn D hb (tip i) else 0)
def net (a : Orientation D.labels) (T : Original D Q) (E : Packet D hb) (i : Slot) :=
  (cost (if i∈origins D hb then 2 else 0):ℝ)+faceFlux D a T.x (face E i)-(adv:ℝ)*advance D hb i-
    ownerPay (length (scaled d (ownerAt D hb i)))

def ringNet (a : Orientation D.labels) (T : MarkedRing D Q k) (E : Packet D hb) (i : Slot) :=
  (cost (if i∈origins D hb then 2 else 0):ℝ)+faceFlux D a T.x (face E i)-(adv:ℝ)*advance D hb i-
    ownerPay (length (scaled d (ownerAt D hb i)))

theorem ring_balance (T : MarkedRing D Q k) (E : Packet D hb) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hn : n=29) (hs : P.size=k) (q : Q.card=12) (full : Q=Finset.univ \ positiveOwners d)
    (a : Orientation D.labels) :
    (∑ j,faceFlux D a T.x (ringFace T j))+(∑ i∈kept (origins D hb),faceFlux D a T.x (face E i))=0 := by
  let S := origins D hb
  let K := kept S
  let A := onBlock D.labels.1 Q
  let B := Finset.univ.image (ringFace T)
  let C := K.image (face E)
  let G := S.image (triangle D hb)
  let O := positiveOwners d
  let o := ownerAt D hb
  let rank := fun f : Finset (Fin n) => (f.filter (·∈Q)).card
  have qO (x : Fin n) : x∈Q ↔ x∉O := by simp [full,O]
  have ow (i : Slot) : o i∈O := by
    change ownerAt D hb i∈positiveOwners d
    rw [←(rim17 D hb).2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have oQ (i : Slot) : o i∉Q := fun m => (qO _).mp m (ow i)
  have vQ (j) : T.v j∈Q := (Finset.mem_filter.mp (T.labels.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  have vo (j) : T.o j∉Q := fun m => (qO _).mp m (T.labels.2.2.1 j)
  have wQ (j) (h : j∈K) : E.w j∈Q := (qO _).mpr (E.non j h)
  have gb {f} (m : f∈G) : f∈D.labels.1 ∧ f⊆O := by
    obtain ⟨i,ii,rfl⟩:=Finset.mem_image.mp m
    refine ⟨(Finset.mem_filter.mp ii).2,?_⟩
    intro v hv;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hv;exact ow j
  have view (j) : (ringFace T j).filter (·∈Q)={T.v j,T.v (finRotate k j)} := by
    simp [ringFace,Finset.filter_insert,Finset.filter_singleton,vQ,vo]
  have inner (i) (h : i∈K) : (face E i).filter (·∈Q)={E.w i} := by
    simp [face,ends,Finset.filter_insert,Finset.filter_singleton,oQ,wQ i h,o]
  have outer (i) (h : i∈K) : (face E i).filter (·∈O)=(ends S i).image o := by
    change (insert (E.w i) ((ends S i).image o)).filter (·∈O)=(ends S i).image o
    rw [Finset.filter_insert,ite_eq_right (show E.w i∉O from E.non i h)]
    exact Finset.filter_true_of_mem (by
      intro v hv
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact ow j)
  have cB : Function.Injective (ringFace T) := by
    intro j k eq; apply T.bases
    apply Finset.image_injective T.labels.1
    simpa only [view,Finset.image_insert,Finset.image_singleton] using congrArg (fun f : Finset (Fin n) => f.filter (·∈Q)) eq
  have cC : Set.InjOn (face E) K := by
    intro i hi j hj eq
    have both := congrArg (fun f : Finset (Fin n) => f.filter (·∈O)) eq
    rw [outer i hi,outer j hj] at both
    exact ends_injective S (Finset.image_injective (rim17 D hb).1 both)
  have cG : Function.Injective (triangle D hb) := fun i j eq =>
    starts_injective (Finset.image_injective (rim17 D hb).1 eq)
  have ra {f} (hf : f∈A) : rank f=3 := by
    obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hf
    rw [show rank f=f.card by unfold rank;rw [Finset.filter_true_of_mem (fun v hv => sub hv)]]
    exact (D.incidences.faces _ mem).1
  have rb {f} (hf : f∈B) : rank f=2 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    have ne := T.labels.1.ne (T.step_ne j)
    change ((ringFace T j).filter (·∈Q)).card=2
    rw [view j,Finset.card_insert_of_notMem (fun hit => ne (Finset.mem_singleton.mp hit)),Finset.card_singleton]
  have rc {f} (hf : f∈C) : rank f=1 := by obtain ⟨j,h,rfl⟩:=Finset.mem_image.mp hf;simp [rank,inner j h]
  have rg {f} (hf : f∈G) : rank f=0 := by
    have e : f.filter (·∈Q)=∅ := Finset.filter_eq_empty_iff.mpr (fun v hv h => (qO v).mp h ((gb hf).2 hv))
    change (f.filter (·∈Q)).card=0
    rw [e,Finset.card_empty]
  have ab := Finset.disjoint_left.mpr (show ∀ f∈A,f∈B → False from fun _ a b => by have := (ra a).symm.trans (rb b);omega)
  have ac := Finset.disjoint_left.mpr (show ∀ f∈A,f∈C → False from fun _ a c => by have := (ra a).symm.trans (rc c);omega)
  have bc := Finset.disjoint_left.mpr (show ∀ f∈B,f∈C → False from fun _ b c => by have := (rb b).symm.trans (rc c);omega)
  have abc := Finset.disjoint_union_left.mpr ⟨ac,bc⟩
  have last : Disjoint (A∪B∪C) G := by
    apply Finset.disjoint_left.mpr;intro f old g;have z := rg g
    rcases Finset.mem_union.mp old with prev|c
    · rcases Finset.mem_union.mp prev with a|b
      · have := ra a;omega
      · have := rb b;omega
    · have := rc c;omega
  have all : A∪B∪C∪G=D.labels.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      rcases Finset.mem_union.mp hf with x|g
      · rcases Finset.mem_union.mp x with ab|c
        · rcases Finset.mem_union.mp ab with a|b
          · exact (Finset.mem_filter.mp a).1
          · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp b;exact T.labels.2.2.2 j
        · obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp c;exact E.actual j h
      · exact (gb g).1
    · rw [Finset.card_union_of_disjoint last,Finset.card_union_of_disjoint abc,Finset.card_union_of_disjoint ab]
      dsimp only [B,C,G]
      rw [Finset.card_image_of_injective _ cB,Finset.card_image_iff.mpr cC,Finset.card_image_of_injective _ cG]
      simp only [Finset.card_univ,Fintype.card_fin]
      have core := P.face_count
      change A.card+P.size+2=2*Q.card at core
      have originalCount := D.incidences.face_count
      have counted : K.card+S.card=17 := size S
      omega
  have core : (∑ f∈A,faceFlux D a T.x f)=0 := Finset.sum_eq_zero (fun _ hf =>
    zero_on_core D a T.x (Finset.disjoint_left.mpr (fun v hv => (qO v).mp hv)) hf)
  have ear : (∑ f∈G,faceFlux D a T.x f)=0 := Finset.sum_eq_zero (fun _ hf =>
    owner_zero a T.x (gb hf).1 (gb hf).2)
  have tel := telescope D a T.x
  rw [←all,Finset.sum_union last,ear,add_zero,Finset.sum_union abc,Finset.sum_union ab,core,zero_add] at tel
  dsimp only [B,C] at tel
  rw [Finset.sum_image (fun _ _ _ _ h => cB h),Finset.sum_image cC] at tel
  exact tel

theorem balance (T : Original D Q) (E : Packet D hb) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hn : n=29) (hs : P.size=11) (q : Q.card=12) (full : Q=Finset.univ \ positiveOwners d)
    (a : Orientation D.labels) :
    (∑ j,faceFlux D a T.x (shellFace T j))+(∑ i∈kept (origins D hb),faceFlux D a T.x (face E i))=0 := by
  exact ring_balance (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Original.toMarked T) E P hn hs q full a

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.Many
