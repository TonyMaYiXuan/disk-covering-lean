module

public import DiskCovering.N29.Lower.Residual.Bridge.SignedPlacement
public import DiskCovering.N29.Lower.Classification.OriginalFourArea
public import DiskCovering.N29.Lower.Classification.OriginalSmallStar
public import DiskCovering.N29.Lower.Classification.OriginalBlockStokes

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
open DiskCovering.N29.Lower.Residual.Receiver (outer)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section

def realFaces (g : Run→ℕ) := (centers g).card=28 ∧
  (∀ t∈centers g,∃ j : Slot,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer j∈t) ∧
  ((centers g).filter fun t => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner 9∈t).card=g 1+2
instance (g : Run→ℕ) : Decidable (realFaces g) := by unfold realFaces;infer_instance

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ}

theorem leaf_degree (R : Physical D x g) (T : Remaining D Q hb x) (f : Bool) (ok : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hs : P.size=9) (verified : realFaces (sourceFor g f)) :
    (neighbors D.labels.1 x).card=sourceFor g f 1+2 := by
  let w := sourceFor g f
  let map := fun i => R.label (oldSite g f i)
  let F := onBlock D.labels.1 Q
  let K := D.labels.1
  have inj : Function.Injective map := R.label.injective.comp
    ((by decide : ∀ (f : Bool) (u : Slot),Function.Injective (fun i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site =>
      match slotCode i with | .inl j => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (site f j) | .inr j => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (if f then u-j else j))) f (pivot g))
  have leaf : map (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner 9)=x := (congrArg R.label ((by decide : ∀ (f : Bool) (u : Slot),
    (match slotCode (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner 9) with | .inl j => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (site f j) | .inr j => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (if f then u-j else j))
      =DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner 9) f (pivot g))).trans R.leaf
  have noQ : x∉Q := by
    have out : x∈rest (positiveOwners d) Q := T.alone.symm ▸ Finset.mem_singleton_self _
    exact fun h => (Finset.mem_sdiff.mp out).2 (Finset.mem_union_left _ h)
  have noO : x∉positiveOwners d := by
    have out : x∈rest (positiveOwners d) Q := T.alone.symm ▸ Finset.mem_singleton_self _
    exact fun h => (Finset.mem_sdiff.mp out).2 (Finset.mem_union_right _ h)
  have own (i : Slot) : map (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i)∈positiveOwners d := by
    obtain ⟨b,z,rim⟩ := R.rim
    change R.label (oldSite g f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i))∈_
    simp only [oldSite,(by decide : ∀ i,slotCode (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i)=.inr i) i,rim]
    rw [←(rim17 D b).2.1];exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨card,outer,degree⟩ := verified
  let embed := fun t : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site => t.image map
  have injF : Function.Injective embed := Finset.image_injective inj
  have sub : (centers w).image embed⊆K\F := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j,jm⟩ := outer v hv
    have m : embed v∈K := by
      have h := R.triangles _ ((of_decide_eq_true ok) _ hv)
      change v.image (⇑R.label ∘ oldSite g f) ∈ D.labels.1
      simpa only [Finset.image_image] using h
    exact Finset.mem_sdiff.mpr ⟨m,fun inner => Finset.disjoint_right.mp A.nonowners (own j)
      ((Finset.mem_filter.mp inner).2 (Finset.mem_image_of_mem _ jm))⟩
  have nk : K.card=39 := by have h := D.incidences.face_count;dsimp only [K];omega
  have nf : F.card=11 := by have h := P.face_count;have hq := T.eleven;dsimp only [F];omega
  have inc : F⊆K := Finset.filter_subset _ _
  have rest : (centers w).image embed=K\F := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ injF,Finset.card_sdiff_of_subset inc,nk,nf];exact card.ge)
  have actual : ((centers w).filter (fun t => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner 9∈t)).image embed=K.filter (fun t => x∈t) := by
    ext t
    constructor
    · intro h;obtain ⟨v,m,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨vm,leafm⟩ := Finset.mem_filter.mp m
      have h0 := Finset.mem_sdiff.mp (sub (Finset.mem_image_of_mem _ vm))
      exact Finset.mem_filter.mpr ⟨h0.1,leaf ▸ Finset.mem_image_of_mem _ leafm⟩
    · intro h;obtain ⟨h,xm⟩ := Finset.mem_filter.mp h
      have out : t∈K\F := Finset.mem_sdiff.mpr ⟨h,fun inside => noQ ((Finset.mem_filter.mp inside).2 xm)⟩
      rw [←rest] at out
      obtain ⟨v,vm,rfl⟩ := Finset.mem_image.mp out
      obtain ⟨a,am,id⟩ := Finset.mem_image.mp xm
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨vm,(inj (id.trans leaf.symm)) ▸ am⟩)
  have num := (B18.Classification.Eighteen.Chord.original_degree D noO).2.symm
  change (neighbors D.labels.1 x).card=(K.filter (fun t => x∈t)).card at num
  rw [←actual,Finset.card_image_of_injective _ injF] at num
  exact num.trans degree

theorem full_wallet (R : Physical D x g) (T : Remaining D Q hb x) (f : Bool) (ok : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) (verified : realFaces (sourceFor g f)) :
    DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.outerPoly R f≤(39*(areaCap:ℝ)-(tax (sourceFor g f):ℝ))*r^2 := by
  obtain ⟨Y,pos⟩ := D.incidences.recurs.original_orientation M
  have eq := leaf_degree R T f ok A hn P hs verified
  have no : x∉positiveOwners d := by
    have mm : x∈rest (positiveOwners d) Q := T.alone.symm ▸ Finset.mem_singleton_self _
    exact fun h => (Finset.mem_sdiff.mp mm).2 (Finset.mem_union_right _ h)
  have cnt : D.labels.1.card=39 := by have t := D.incidences.face_count;omega
  rw [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.owner_identity]
  unfold tax
  split
  next degree =>
    have cap := Classification.FourLink.owner_cap D M Y no (by omega)
    rw [cnt] at cap
    norm_num [faceCap,areaCap] at cap ⊢
    nlinarith only [cap,sq_nonneg r]
  split
  next degree =>
    have cap := Classification.SmallStar.contained M Y pos x no (by omega) D.labels.1 (by rfl) (Finset.filter_subset _ _)
    rw [raw_stokes,cnt] at cap
    norm_num [faceCap,areaCap] at cap ⊢
    linarith only [cap]
  have cap := Finset.sum_le_sum (s:=D.labels.1) (fun t h => raw_cap Y M.covering h)
  rw [raw_stokes,Finset.sum_const,cnt,nsmul_eq_mul] at cap
  norm_num [faceCap,areaCap] at cap ⊢
  linarith only [cap]

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
