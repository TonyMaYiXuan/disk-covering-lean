module

public import DiskCovering.N29.Lower.B15.Four.RecipeDomain

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Reading count)
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch positiveOwners)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (offset)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical BigOperators

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- The three finite admissions come from the same 16 central faces, each
true deep star, and the number of original shell-only faces. -/
theorem actual {v : Fin 10→Fin n} (Z : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Named D Q v)
    (A : Autonomous d mark r D.labels Q) (all : Q∪positiveOwners d=Finset.univ)
    (sixteen : (central D Q).card=16) (E : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.Actual D Q v) (few : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.ThreeEars.Few D Q v) :
    Required Z.plan.faces := by
  let G:=Z.plan.faces
  let b:=Z.label
  have inj : Function.Injective (fun f : Finset (Fin 14)=>f.image b):=Finset.image_injective b.injective
  have cells : G.image (fun f=>f.image b)=central D Q:=Z.cells
  refine ⟨?_,?_,?_⟩
  · rw [←cells,Finset.card_image_of_injective _ inj] at sixteen
    exact sixteen
  · intro j
    let z:=b (deepId j)
    have nz:=Z.deep j
    have low:=block_degree D A all nz
    have map : (G.filter (fun f=>deepId j∈f)).image (fun f=>f.image b)=
        (central D Q).filter (fun g=>z∈g):=by
      rw [←cells]
      ext f
      constructor
      · intro h;obtain ⟨g,gm,rfl⟩:=Finset.mem_image.mp h
        obtain ⟨gg,jm⟩:=Finset.mem_filter.mp gm
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ gg,Finset.mem_image_of_mem _ jm⟩
      · intro h;obtain ⟨fm,zm⟩:=Finset.mem_filter.mp h
        obtain ⟨g,gm,rfl⟩:=Finset.mem_image.mp fm
        obtain ⟨a,ag,eq⟩:=Finset.mem_image.mp zm
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨gm,b.injective eq ▸ ag⟩)
    rw [←map,Finset.card_image_of_injective _ inj] at low
    change 4≤(G.filter (fun f=>deepId j∈f)).card
    exact low.2.symm ▸ low.1
  · let F:=(central D Q).filter (fun f=>f⊆shellSet D Q)
    have inc : (shellRows G).image (fun f=>f.image b)⊆F:=by
      intro f fm;obtain ⟨g,gm,rfl⟩:=Finset.mem_image.mp fm
      obtain ⟨cell,outer⟩:=Finset.mem_filter.mp gm
      refine Finset.mem_filter.mpr ⟨cells ▸ Finset.mem_image_of_mem _ cell,?_⟩
      intro z zm;obtain ⟨q,qm,rfl⟩:=Finset.mem_image.mp zm
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (outer qm)
      change Z.label (shellId j)∈_
      rw [Z.shell];exact Z.rim _
    have cap:=Finset.card_le_card inc
    rw [Finset.card_image_of_injective _ inj] at cap
    have count : (starts D Q v).card=F.card:=(E rfl).1.2.2.1
    exact cap.trans (count ▸ few rfl)

def Admitted (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n) : Prop:=
  ∀ sz : m=10,∀ Z : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Named D Q (fun j=>v (finCongr sz.symm j)),Required Z.plan.faces

theorem of_original_disk {v : Fin m→Fin n} (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (hb : (positiveOwners d).card=15) (q14 : Q.card=14)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (szP : P.size=m)
    (E : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.Actual D Q v) (few : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Four.ThreeEars.Few D Q v) : Admitted D Q v:=by
  intro sz
  have shell_size : P.size=10 := szP.trans sz
  clear szP
  subst m
  intro Z
  have eq:=P.face_count
  have sixteen : (central D Q).card=16:=by change (central D Q).card+P.size+2=2*Q.card at eq;omega
  have complete : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint A.nonowners,q14,hb,Finset.card_univ,Fintype.card_fin,hn])
  exact actual Z A complete sixteen E few

theorem covered {v : Fin 10→Fin n} (Z : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Named D Q v) (allowed : Required Z.plan.faces)
    (checked : group Z.plan.k Z.plan.offset Z.plan.width=true) :
    ∃ H : Hit,lookup Z.plan.faces=some H ∧ Nonempty (Reading H.1 D Q):=by
  obtain ⟨H,h⟩:=group_sound Z.plan Z.valid allowed checked
  exact ⟨H,h,placed Z h⟩

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain
