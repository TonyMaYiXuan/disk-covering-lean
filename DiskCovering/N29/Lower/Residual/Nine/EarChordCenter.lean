module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordStokes

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action exterior regular)
open Bridge.Receiver.BridgeLeaf (Slot rim17)
open DiskCovering.N29.Lower.Residual.Receiver (kept)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen Classification.OriginalArea Classification.FifteenOuter B15.Classification.FifteenOuter B17.K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area Area.Complex
open scoped Classical BigOperators
noncomputable section

def headSlot (i : Slot) : Face := ⟨i.val,by omega⟩
def twoOwners (w : Slot→ℕ) : Prop := ∀ i : Slot,2≤((motif (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) (headSlot i)).filter (fun v => v.val<17)).card
instance (w) : Decidable (twoOwners w) := by unfold twoOwners;infer_instance

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

theorem owner_site (K : Canonical B) (s : Site) : K.label s∈positiveOwners d ↔ s.val<17 := by
  have ownHit (i : Slot) : K.o i∈positiveOwners d := by
    rw [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.o,←(rim17 D hb).2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (own K.action i))
  constructor
  · intro h;rw [←(rim17 D hb).2.1] at h
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp h
    obtain ⟨k,which⟩:=(by decide : ∀ a : OwnerAction,Function.Surjective (own a)) K.action j
    have id : K.label (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O k)=K.label s := by rw [K.atOwner,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.o,which,eq]
    rw [←(label_inj K) id];exact k.isLt
  · intro lo;simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.label,lo] using ownHit ⟨s.val,lo⟩

theorem center_identity (K : Canonical B) (ok : accounting K.w) (heads : twoOwners K.w) (T : Orientation D.labels) :
    (∑ g∈D.labels.1,raw T d g)-(∑ g∈earGroup D hb,raw T d g)-(∑ g∈smallGroup B.exterior.actual,raw T d g)=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.shell K+strip K := by
  let t:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w;let X:=B.exterior
  let O:=positiveOwners d;let U:=earGroup D hb;let J:=smallGroup X.actual
  let H:=Finset.univ.image (fun i : Slot => f K t (headSlot i))
  have inj : Function.Injective (f K t) := (Finset.image_injective (label_inj K)).comp ok.1.2.1
  have chi : Function.Injective (fun i : Slot => f K t (headSlot i)) := inj.comp (by decide : Function.Injective headSlot)
  have UJ : Disjoint U J := by
    apply Finset.disjoint_left.mpr;intro u hu hj
    obtain ⟨i,hk,rfl⟩:=Finset.mem_image.mp hj
    have yes : X.actual.w i∈B17.K11.Classification.SeventeenEleven.Ear.Many.face X.actual i := Finset.mem_insert_self _ _
    have ho : B17.K11.Classification.SeventeenEleven.Ear.Many.face X.actual i∈owners D := by rw [←X.ooo];exact hu
    have part := (Finset.mem_filter.mp ho).2
    exact X.actual.non i hk (part yes)
  have equal : H=U∪J := by
    apply Finset.eq_of_subset_of_card_le
    · intro g gh;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp gh
      let M:=motif t (headSlot i);let v:=f K t (headSlot i)
      have real : v∈D.labels.1 := K.faces (ok.1.1 (headSlot i))
      have a : v∩O=(M.filter (fun s => s.val<17)).image K.label := by
        ext u
        simp only [v,f,M,Finset.mem_inter,Finset.mem_image,Finset.mem_filter,O]
        constructor
        · rintro ⟨⟨s,ss,rfl⟩,own⟩;exact ⟨s,⟨ss,(owner_site K s).1 own⟩,rfl⟩
        · rintro ⟨s,⟨ss,lo⟩,rfl⟩;exact ⟨⟨s,ss,rfl⟩,(owner_site K s).2 lo⟩
      have size : 2≤(v∩O).card := by rw [a,Finset.card_image_of_injective _ (label_inj K)];exact heads i
      by_cases regular : (v∩O).card=2
      · apply Finset.mem_union_right;change v∈(B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)).image (B17.K11.Classification.SeventeenEleven.Ear.Many.face X.actual)
        rw [X.soo];exact Finset.mem_filter.mpr ⟨real,regular⟩
      · apply Finset.mem_union_left;change v∈(origins D hb).image (triangle D hb)
        rw [X.ooo];apply Finset.mem_filter.mpr;refine ⟨real,?_⟩
        have three:= (D.incidences.faces _ real).1
        have eq : v∩O=v := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        exact eq ▸ Finset.inter_subset_right
    · have n1:=B17.K11.Classification.SeventeenEleven.Ear.Many.size (origins D hb)
      have ei : Function.Injective (triangle D hb) := (Finset.image_injective (rim17 D hb).1).comp B17.K11.Classification.SeventeenEleven.Ear.Many.starts_injective
      rw [Finset.card_union_of_disjoint UJ,show U.card=(origins D hb).card from Finset.card_image_of_injective _ ei,
        show J.card=(B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)).card from Finset.card_image_iff.mpr (distinct_soo X.actual),
        show H.card=17 by
          change (Finset.univ.image (fun i : Slot => f K t (headSlot i))).card=17
          rw [Finset.card_image_of_injective _ chi]
          exact Fintype.card_fin 17];omega
  let v:=fun j : Face => raw T d (f K t j)
  have head : (∑ i : Slot,v (headSlot i))=(∑ g∈U,raw T d g)+∑ g∈J,raw T d g := by
    rw [←Finset.sum_union UJ,←equal]
    change (∑ i : Slot,raw T d (f K t (headSlot i)))=
      ∑ g∈Finset.univ.image (fun i : Slot => f K t (headSlot i)),raw T d g
    exact (Finset.sum_image chi.injOn).symm
  have split : (∑ i : Slot,v (headSlot i))+(∑ j : S,v (tailSlot j))=∑ i,v i :=
    (Fin.sum_univ_add (a:=17) (b:=9) v).symm
  have shellEq:=shell_stokes K T ok
  have stripEq:=port_stokes K T ok
  have rimEq:=rim_stokes K T
  change (∑ i,v i)+DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.shell K=owner K at shellEq
  change strip K=∑ j : S,v (tailSlot j) at stripEq
  change _-(∑ g∈U,raw T d g)-(∑ g∈J,raw T d g)=_
  linarith only [head,split,shellEq,stripEq,rimEq]

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
