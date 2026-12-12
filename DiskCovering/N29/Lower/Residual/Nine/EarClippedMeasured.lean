module

public import DiskCovering.N29.Lower.Residual.Nine.EarClippedLoss
public import DiskCovering.N29.Lower.Residual.Nine.EarAreaSubset

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped
open Bridge.Receiver.BridgeLeaf (Slot ownerAt)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action before exterior)
open DiskCovering.N29.Lower.Residual.Receiver (keys)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows B17.K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area Area.Complex
open scoped BigOperators Classical
noncomputable section

def countTwo (s : Fin 9) := decide (s≠0)
def beforeStrip (w : Slot→ℕ) : Prop :=
  ∀ i : Slot,w i=0 → ∃ j : Face,j.val<17 ∧ (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w).get j=earTriple i
instance (w) : Decidable (beforeStrip w) := by unfold beforeStrip;infer_instance

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {P : ShellPatch (positiveOwners d) Q D.labels.1}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

theorem originals (K : Canonical B) : (origins D hb).card=count (countTwo K.sep) := by
  let a:=own K.action
  have bij : Function.Bijective a := (by decide : ∀ a : OwnerAction,Function.Bijective (own a)) K.action
  have eq : (gapSet K.sep).image a=(origins D hb).image tip := by
    rw [←zero_mask B];ext k
    constructor
    · intro z;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp z;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(K.zeros i).mpr hi⟩
    · intro z;obtain ⟨i,rfl⟩:=bij.2 k;exact Finset.mem_image.mpr ⟨i,(K.zeros i).mp (Finset.mem_filter.mp z).2,rfl⟩
  have card:=congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ bij.1,Finset.card_image_of_injective _ B17.K11.Classification.SeventeenEleven.Ear.Many.keys.1] at card
  have size:=(by decide : ∀ s : Fin 9,(gapSet s).card=count (countTwo s)) K.sep
  exact card.symm.trans size

private theorem anterior (K : Canonical B) (_T : Orientation D.labels) (before : beforeStrip K.w)
    (j : Slot) (hit : j∈origins D hb) : ∃ h : Face,h.val<17 ∧ f K (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w) h=triangle D hb j := by
  obtain ⟨i,index⟩:=(by decide : ∀ a : OwnerAction,Function.Surjective (own a)) K.action (tip j)
  have old := zero_mask B
  have zero : K.w i=0 := by
    have member : own K.action i∈(origins D hb).image tip := index.symm ▸ Finset.mem_image_of_mem tip hit
    rw [←old] at member;exact (Finset.mem_filter.mp member).2
  obtain ⟨k,lt,row⟩:=before i zero
  have perm:=(by decide : ∀ a : OwnerAction,∀ i j : Slot,own a i=tip j →
    ({own a (i-1),own a i,own a (i+1)}:Finset Slot)=B17.K11.Classification.SeventeenEleven.Ear.start j) K.action i j index
  have original:=congrArg (Finset.image (ownerAt D hb)) perm
  refine ⟨k,lt,?_⟩
  simpa only [f,motif,row,earTriple,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.vertices,Finset.image_insert,Finset.image_singleton,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atOwner,
    DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.o,triangle] using original

/-- The three lower moment rows use only the 13 central and nine SSO faces.
All deleted original ear faces lie in the preceding part of the annulus list. -/
theorem measured (K : Canonical B) (M : CappedMinimum 29 n r d) (hn : n=29) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (valid : accounting K.w) (before : beforeStrip K.w) :
    Measured K (allowance (countTwo K.sep)) := by
  let t:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w
  let R:=Finset.univ.image (f K t)
  let G:=D.labels.1\R
  let N:=Finset.univ.image (fun j : S => f K t (tailSlot j))
  let E:=(origins D hb).image (triangle D hb)
  let val:=raw T d
  have tail : Function.Injective tailSlot := by decide
  have inj : Function.Injective (f K t) := (Finset.image_injective (label_inj K)).comp valid.1.2.1
  have inR : R⊆D.labels.1 := by rintro g hg;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hg;exact K.faces (valid.1.1 j)
  have inN : N⊆R := by rintro g hg;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hg;exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have chosen : ∀ y∈E,∃ j : Face,j.val<17 ∧ f K t j=y := by
    rintro y hy;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hy;exact anterior K T before i hi
  have gLive : G⊆D.labels.1\E := by
    intro x hx;obtain ⟨m,out⟩:=Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨m,?_⟩;intro e;obtain ⟨j,_,rfl⟩:=chosen x e;exact out (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have nLive : N⊆D.labels.1\E := by
    intro x hx;refine Finset.mem_sdiff.mpr ⟨inR (inN hx),?_⟩;intro e
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨i,lt,id⟩:=chosen _ e
    have eq:=congrArg Fin.val (inj id)
    change i.val=17+j.val at eq;omega
  have separated (i : Slot) (hi : i∈origins D hb) : i+1∉origins D hb := (B.exterior.separated i hi).1
  have lower F (ok : F⊆D.labels.1\E) := subset hb M hn coarse cap (countTwo K.sep) (origins D hb)
    (Finset.Subset.refl _) (originals K) separated T F ok
  have dis : Disjoint G N := Finset.disjoint_left.mpr (fun _ g h => (Finset.mem_sdiff.mp g).2 (inN h))
  have all39 : D.labels.1.card=39 := by have a:=D.incidences.face_count;omega
  have n26 : R.card=26 := by simp [R,Finset.card_image_of_injective _ inj]
  have n9 : N.card=9 := by
    change (Finset.univ.image (f K t∘tailSlot)).card=9
    rw [Finset.card_image_of_injective _ (inj.comp tail)]
    exact Fintype.card_fin 9
  have n13 : G.card=13 := by rw [Finset.card_sdiff_of_subset inR,all39,n26]
  have n22 : (G∪N).card=22 := by rw [Finset.card_union_of_disjoint dis,n13,n9]
  have s26 : ∑ g∈R,val g=∑ j : Face,val (f K t j) := Finset.sum_image (fun _ _ _ _ eq => inj eq)
  have s9 : ∑ g∈N,val g=strip K := by rw [port_stokes K T valid];exact Finset.sum_image (fun _ _ _ _ eq => (inj.comp tail) eq)
  have s13 : ∑ g∈G,val g=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.shell K := by
    have sum:=Finset.sum_sdiff (f:=val) inR;change (∑ g∈G,val g)+(∑ g∈R,val g)=_ at sum
    rw [s26,←rim_stokes K T] at sum
    have accounting := shell_stokes K T valid
    change (∑ j : Face,val (f K t j))+DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.shell K=owner K at accounting
    linarith only [sum,accounting]
  have old:=Area.Complex.measured K DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance hn T (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.subset hb M hn coarse cap T) valid
  have g:=lower G gLive;have nn:=lower N nLive;have u:=lower (G∪N) (Finset.union_subset gLive nLive)
  change _≤∑ g∈G,val g at g;change _≤∑ g∈N,val g at nn;change _≤∑ g∈G∪N,val g at u
  rw [n13,s13] at g;rw [n9,s9] at nn;rw [n22,Finset.sum_union dis,s13,s9] at u
  have weaken (a : ℝ) (pos : 0≤a) : (a*(lowerFace:ℝ)-(allowance (countTwo K.sep):ℝ))*r^2≤
      (a*(faceCap:ℝ)-(allowance (countTwo K.sep):ℝ))*r^2 :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right (mul_le_mul_of_nonneg_left (by norm_num [lowerFace,faceCap]) pos) _) (sq_nonneg _)
  push_cast at g nn u
  exact ⟨old.total,old.central,old.joined,(weaken 22 (by norm_num)).trans u,(weaken 13 (by norm_num)).trans g,
    (weaken 9 (by norm_num)).trans nn⟩

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped
