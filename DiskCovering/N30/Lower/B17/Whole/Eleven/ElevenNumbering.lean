module

public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenHighMount
public import DiskCovering.N30.Lower.B18.K10.Collar

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenNumbering
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.ShortCaps
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators
noncomputable section

/-- Finite source rows retain a true central triangle or one actual annular incidence. -/
abbrev Core (m : Fin 1038) := ↥(triangles (base m))
abbrev Outer (w : Code) := (j : Rim) × Fin (widthAt w j)
abbrev Ears (w : Code) := {u : Rim × Fin 3 // w.ear=some u}
abbrev Slots (m : Fin 1038) (w : Code) := Core m ⊕ (Rim ⊕ (Outer w ⊕ Ears w))
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (two : (deepSites M.diagram.center).card=2)
variable (p : Placement) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

def coreEquiv (central : (triangles (base p.model)).image (Finset.image (name M P hk two p))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D)) : Core p.model ≃ ↥(layer D (Q D) 3) := by
  let real (t : Core p.model) : (t.val.image (name M P hk two p))∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D) :=
    central ▸ Finset.mem_image_of_mem (Finset.image (name M P hk two p)) t.property
  let put (t : Core p.model) : ↑(layer D (Q D) 3) :=
    ⟨⟨t.val.image (name M P hk two p),(Finset.mem_filter.mp (real t)).1⟩,
      (core_iff D _).mpr (Finset.mem_filter.mp (real t)).2⟩
  apply Equiv.ofBijective put
  constructor
  · intro a b h
    apply Subtype.ext
    apply Finset.image_injective ((distinct M P hk two).comp p.vertices.injective)
    exact congrArg (fun t : ↑(layer D (Q D) 3)=>t.val.val) h
  · rintro ⟨f,hf⟩
    have src : f.val∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D):=Finset.mem_filter.mpr ⟨f.property,(core_iff D f).mp hf⟩
    rw [←central] at src
    obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp src
    exact ⟨⟨t,ht⟩,Subtype.ext (Subtype.ext eq)⟩

def outerEquiv {w : Code} (sync : Synchronized M P hk p whole w) : Outer w ≃ Port M P whole := by
  let put (z : Outer w):=outerPort M P hk p whole sync z.1 z.2
  let E:=rimOrder hk p
  have first (i : Rim) : E i=receiver hk p i:=order_apply hk p i
  apply Equiv.ofBijective put
  constructor
  · rintro ⟨i,k⟩ ⟨j,t⟩ h
    have bucket:=congrArg Sigma.fst h
    change receiver hk p i=receiver hk p j at bucket
    have ij:=E.injective ((first i).trans (bucket.trans (first j).symm))
    subst j
    have offsets:=congrArg (fun u : Port M P whole=>u.2.val) h
    have a:=k.isLt
    have b:=t.isLt
    have kt : k=t:=by
      apply Fin.ext
      change (if p.back then widthAt w i-(k.val+1) else k.val)=
        (if p.back then widthAt w i-(t.val+1) else t.val) at offsets
      split at offsets <;> omega
    subst t;rfl
  · rintro ⟨i,k⟩
    let j:=E.symm i
    have here : receiver hk p j=i:=(first j).symm.trans (E.apply_symm_apply i)
    have wide : widthAt w j=B15.PositiveCells.ShellFan.width M P whole i:=(sync.widths j).trans
      (congrArg (B15.PositiveCells.ShellFan.width M P whole) here)
    let t : Fin (widthAt w j):=⟨if p.back then widthAt w j-(k.val+1) else k.val,by
      have l:=k.isLt;split <;> omega⟩
    refine ⟨⟨j,t⟩,Sigma.ext here ((Fin.heq_ext_iff (congrArg (B15.PositiveCells.ShellFan.width M P whole) here)).mpr ?_)⟩
    change (if p.back then widthAt w j-(t.val+1) else t.val)=k.val
    have l:=k.isLt
    cases b:p.back <;> simp only [t,b,Bool.false_eq_true,ite_false,ite_true]
    omega

theorem outer_matches {w : Code} (sync : Synchronized M P hk p whole w) (j : Rim)
    (t : Fin (widthAt w j)) :
    outerEquiv M P hk p whole sync ⟨j,t⟩=outerPort M P hk p whole sync j t:=rfl

def rimEquiv : Rim ≃ ↑(layer D (Q D) 2) :=
  ((portEquiv p).trans (finCongr hk.symm)).trans (B18.K10.B18Actual.TenCollar.rimEquiv M P whole)

def earEquiv {w : Code} (sync : Synchronized M P hk p whole w) (net : Mesh M P hk hb p w) :
    Ears w ≃ ↑(layer D (Q D) 0) := by
  let E (u : Ears w) := (net.ear u.val.1 u.val.2 u.property).choose
  let put (u : Ears w) : ↑(layer D (Q D) 0) :=
    ⟨E u,(net.ear u.val.1 u.val.2 u.property).choose_spec.2⟩
  apply Equiv.ofBijective put
  constructor
  · intro u v _
    exact Subtype.ext (Option.some.inj (u.property.symm.trans v.property))
  · intro f
    cases tag:w.ear with
    | none =>
      have zero : ears D=0:=by simpa [tag] using sync.flag.symm
      have empty := Finset.card_eq_zero.mp zero
      change (layer D (Q D) 0)=∅ at empty
      exact (Finset.eq_empty_iff_forall_notMem.mp empty f.val f.property).elim
    | some v =>
      let u:Ears w:=⟨v,tag⟩
      have card : (layer D (Q D) 0).card=1:=by
        have h:=sync.flag.symm
        simp only [tag] at h
        exact h
      exact ⟨u,Subtype.ext (Finset.card_le_one.mp card.le _ (put u).property _ f.property)⟩

variable {w : Code}
def slotEquiv (sync : Synchronized M P hk p whole w) (net : Mesh M P hk hb p w)
    (central : (triangles (base p.model)).image (Finset.image (name M P hk two p))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D)) : Slots p.model w ≃ M.diagram.Face := by
  let E3:=coreEquiv M P hk two p central
  let E2:=rimEquiv M P hk p whole
  let E1:=(outerEquiv M P hk p whole sync).trans (entries M P whole)
  let E0:=earEquiv M P hk hb p whole sync net
  let put : Slots p.model w→M.diagram.Face:=Sum.elim (fun t=>(E3 t).val) (Sum.elim
    (fun t=>(E2 t).val) (Sum.elim (fun t=>(E1 t).val) (fun t=>(E0 t).val)))
  let rank (f : M.diagram.Face):=(f.val∩Q D).card
  have grade {k : ℕ} (f : ↥(layer D (Q D) k)) : rank f.val=k := (Finset.mem_filter.mp f.property).2
  apply Equiv.ofBijective put
  constructor
  · rintro (a|a|a|a) (b|b|b|b) h <;> dsimp only [put,Sum.elim_inl,Sum.elim_inr] at h
    all_goals first
      | exact congrArg Sum.inl (E3.injective (Subtype.ext h))
      | exact congrArg Sum.inr (congrArg Sum.inl (E2.injective (Subtype.ext h)))
      | exact congrArg Sum.inr (congrArg Sum.inr (congrArg Sum.inl (E1.injective (Subtype.ext h))))
      | exact congrArg Sum.inr (congrArg Sum.inr (congrArg Sum.inr (E0.injective (Subtype.ext h))))
      | have d:=congrArg rank h; rw [grade,grade] at d; omega
  · intro f
    have cap : rank f≤3 := (Finset.card_le_card (Finset.inter_subset_left (s₁:=f.val) (s₂:=Q D))).trans f.card.le
    have inL {k : ℕ} (eq:rank f=k) : f∈layer D (Q D) k:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
    rcases (show rank f=0 ∨ rank f=1 ∨ rank f=2 ∨ rank f=3 by omega) with h|h|h|h
    · let y : ↑(layer D (Q D) 0):=⟨f,inL h⟩
      exact ⟨.inr (.inr (.inr (E0.symm y))),congrArg Subtype.val (E0.apply_symm_apply y)⟩
    · let y : ↑(layer D (Q D) 1):=⟨f,inL h⟩
      exact ⟨.inr (.inr (.inl (E1.symm y))),congrArg Subtype.val (E1.apply_symm_apply y)⟩
    · let y : ↑(layer D (Q D) 2):=⟨f,inL h⟩
      exact ⟨.inr (.inl (E2.symm y)),congrArg Subtype.val (E2.apply_symm_apply y)⟩
    · let y : ↑(layer D (Q D) 3):=⟨f,inL h⟩
      exact ⟨.inl (E3.symm y),congrArg Subtype.val (E3.apply_symm_apply y)⟩

/-- The same placement realizes every input of the low-degree receiver ledger and a
bijection from its four row types to the 41 actual faces. -/
theorem physical (hm : M.diagram.m=30) (S : Classification.OriginalShape.Shape M P) :
    ∃ (tw : (deepSites M.diagram.center).card=2) (a : Fin P.size) (q : Placement) (code : Code),
      let C:=rebase P a
      Placed (g M C hk tw) q ∧ Synchronized M C hk q whole code ∧ Mesh M C hk hb q code ∧
      DegreeRules q.model code ∧ (∃j,degree q.model code j≤5) ∧ Nonempty (Slots q.model code ≃ M.diagram.Face) := by
  obtain ⟨tw,a,q,code,places,central,sync,net⟩:=original_mesh M P hk hm hb whole S
  let C:=rebase P a
  have rules:=degree_rules M C hk tw q whole hm hb places code sync
  have low : ∃j,degree q.model code j≤5:=by
    obtain ⟨v,hv,lo⟩:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenHigh.eleven_low M P hk hb hm whole S
    have on:=all_sites M C hk tw hm hb
    obtain ⟨z,_,eq⟩:=Finset.mem_image.mp (on.symm ▸ hv)
    let j:=q.vertices.symm z
    have nameEq : name M C hk tw q j=v:=by unfold name;rw [q.vertices.apply_symm_apply];exact eq
    exact ⟨j,by rw [physical_degree M C hk tw q whole hm hb places code sync,nameEq];exact lo⟩
  exact ⟨tw,a,q,code,places,sync,net,rules,low,⟨slotEquiv M C hk hb tw q whole sync net central⟩⟩

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenNumbering
