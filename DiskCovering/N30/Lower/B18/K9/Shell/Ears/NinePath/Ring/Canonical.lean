module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.OriginalWord
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Catalog
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.OriginalWord
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Catalog

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan B15.PositiveCells.ShellFan B16.StarFaceGeometry Classification.TwoFanTours

def group (p : Fin 3) (i : Fin 9) : Fin 3:=Classification.B17Profile.Six.SeventeenProfile.run (i+⟨p.val,by omega⟩)
def phase (i : Fin 9) : Fin 3:=⟨i.val%3,Nat.mod_lt _ (by decide)⟩
def junction (p : Fin 3) (i : Fin 9):Prop:=group p (i-1)≠group p i
instance (p : Fin 3) (i : Fin 9) : Decidable (junction p i):=by unfold junction;infer_instance

def valid (g : Fin 9→ℕ) (p : Fin 3):Prop:=
  (∑i,g i)=14 ∧ (∀i,g i≤ if i.val<2 then 2 else 4) ∧
  ∀i,2 ≤ i.val → ¬junction p i → 0<g i

instance (g : Fin 9→ℕ) (p : Fin 3) : Decidable (valid g p):=by unfold valid;infer_instance

private theorem relative : ∀u i : Fin 9,
    Classification.B17Profile.Six.SeventeenProfile.run (u+i)=Classification.B17Profile.Six.SeventeenProfile.run u+group (phase u) i ∧
    (junction (phase u) i → Classification.B17Profile.Six.SeventeenProfile.boundaryIndex (Classification.B17Profile.Six.SeventeenProfile.run u+group (phase u) (i-1))=u+i ∧
      finRotate 3 (Classification.B17Profile.Six.SeventeenProfile.run u+group (phase u) (i-1))=Classification.B17Profile.Six.SeventeenProfile.run u+group (phase u) i) ∧
    (¬junction (phase u) i → ∀v : Fin 3,u+i≠Classification.B17Profile.Six.SeventeenProfile.boundaryIndex v):=by native_decide

def shellEquiv {k : ℕ} (hk : k=9) (b : Fin k) : Fin 9 ≃ Fin k:=
  (Equiv.addLeft (b.cast hk)).trans (finCongr hk.symm)

private theorem shell_sum {k : ℕ} (hk : k=9) (b : Fin k) (g : Fin k→ℕ) :
    (∑i,g (Classification.TwoFanTours.index hk b i))=∑s,g s:=(shellEquiv hk b).sum_comp g

open scoped BigOperators
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {whole : originalBlock M.root=Q M.diagram} {span : MixedSpan M.diagram} {A : TwoCuts M.diagram span}

/-- Each listed orientation supplies one inequality on all three corners and
their three opposite squared half-edges of an original, non-erased face. -/
def FaceCharges {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r) : Prop:=
  ∀r : Faces.Row,r∈Faces.bank.val → ∀f∈DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.remaining D,∀x y z : Fin D.m,
    x∈f.val → y∈f.val → z∈f.val → x≠y → x≠z → y≠z →
    area f upperRadius+rate r.wx*angleAt x f+rate r.wy*angleAt y f+rate r.wz*angleAt z f+
      (rate r.kx*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D z y+rate r.ky*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D x z+rate r.kz*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D y x)/4≤(r.fare:ℝ)/1000000

/-- Deep sites and the 13 retained central faces after rotating the actual
shared-cut shell to position zero. The outer-shell word starts at that cut. -/
structure CoreChart (C : Slots M P whole A) (hk : P.size=9) where
  p : Fin 3
  g : Fin 9→ℕ
  deep : Fin 3→Fin M.diagram.m
  distinct : Function.Injective deep
  prices : FaceCharges M.diagram
  legal : valid g p
  ordinary : ∀i,g i=plain C (Classification.TwoFanTours.index hk C.shell i)
  rim : ∀i,(P.insideFace (Classification.TwoFanTours.index hk C.shell i)).val={
    vertex P hk C.shell i,vertex P hk C.shell (finRotate 9 i),deep (group p i)}
  junctions : ∀i,junction p i → ∃f : M.diagram.Face,f.val={
    deep (group p (i-1)),deep (group p i),vertex P hk C.shell i}
  inner : ∃f : M.diagram.Face,f.val={deep 0,deep 1,deep 2} ∧ f.val=deepSites M.diagram.center

theorem core_chart (C : Slots M P whole A) (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (two : ears M.diagram=2) (hk : P.size=9) (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center) :
    Nonempty (CoreChart C hk):=by
  obtain ⟨R,received⟩:=private_receivers M P hm hb two whole hk t center
  let u:=C.shell.cast hk-R.base.cast hk
  let p:=phase u
  let I:=Classification.TwoFanTours.index hk C.shell
  let dp:=fun j : Fin 3=>R.site (Classification.B17Profile.Six.SeventeenProfile.run u+j)
  let g:=fun i=>plain C (I i)
  have cast (i : Fin 9) : I i=Classification.TwoFanTours.index hk R.base (u+i):=by
    apply Fin.ext
    change ((C.shell.cast hk)+i).val=((R.base.cast hk)+(C.shell.cast hk-R.base.cast hk+i)).val
    apply congrArg Fin.val;abel
  have idx (i : Fin 9) : vertex P hk C.shell i=vertex P hk R.base (u+i):=congrArg P.vertex (cast i)
  have idxNext (i : Fin 9) : finRotate 9 (u+i)=u+finRotate 9 i:=by simp only [finRotate_apply];abel
  have iz : I 0=C.shell:=by dsimp only [I,Classification.TwoFanTours.index];simp
  have io : I 1=finRotate P.size C.shell:=by
    have eq:=Classification.TwoFanTours.index_next hk C.shell (0:Fin 9)
    change I (finRotate 9 0)=finRotate P.size (I 0) at eq
    rw [iz,show finRotate 9 0=(1:Fin 9) by decide] at eq;exact eq
  have special (i : Fin 9) : I i=C.shell ∨ I i=finRotate P.size C.shell ↔ i.val<2:=by
    have inj:=Classification.TwoFanTours.index_injective hk C.shell
    constructor
    · intro h
      rcases h with x|y
      · have e : i=0:=inj (x.trans iz.symm)
        subst i;decide
      · have e : i=1:=inj (y.trans io.symm)
        subst i;decide
    · intro lo
      rcases (show i=(0:Fin 9) ∨ i=1 from (show i.val=0 ∨ i.val=1 by omega).imp Fin.ext Fin.ext) with rfl|rfl
      · exact Or.inl iz
      · exact Or.inr io
  refine ⟨⟨p,g,dp,fun x y e=>add_left_cancel (R.injective e),
    (fun r mem f _ _ _ _=>Faces.paid M.diagram (M.diagram.rho_lt.trans radius_lt_upperRadius) r (Faces.checked r mem) f),⟨(shell_sum hk C.shell (plain C)).trans (fourteen C hb two),?_,?_⟩,
    fun _=>rfl,?_,?_,?_⟩⟩
  · intro i
    simpa only [special i] using range C hm hb two (I i)
  · intro i hi mid
    have off:=(relative u i).2.2 mid
    have pay:=received (u+i) off
    rw [←cast i,width_word C] at pay
    obtain ⟨out0,out1⟩:=not_or.mp (mt (special i).mp (not_lt.mpr hi))
    simp only [ite_eq_right out0,ite_eq_right out1,add_zero] at pay
    exact pay
  · intro i
    change (P.insideFace (I i)).val=_
    rw [cast,R.rim,idx i,idx (finRotate 9 i),idxNext,(relative u i).1]
  · intro i changeAt
    obtain ⟨atShell,next⟩:=(relative u i).2.1 changeAt
    obtain ⟨f,labels⟩:=R.junction (Classification.B17Profile.Six.SeventeenProfile.run u+group p (i-1))
    exact ⟨f,by rw [idx i,labels,atShell,next]⟩
  · obtain ⟨f,labels,full⟩:=R.central
    refine ⟨f,?_,full⟩
    have cycle (j : Fin 3) : ({j+0,j+1,j+2}:Finset _)=Finset.univ:=by fin_cases j <;> decide
    have basic : ({0,1,2}:Finset (Fin 3))=Finset.univ:=by decide
    have same:=(cycle (Classification.B17Profile.Six.SeventeenProfile.run u)).trans basic.symm
    have image:=congrArg (Finset.image R.site) same
    simp only [Finset.image_insert,Finset.image_singleton] at image
    exact labels.trans image.symm

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
