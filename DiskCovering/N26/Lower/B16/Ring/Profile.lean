module

public import DiskCovering.N26.Lower.B16.Ring.Domain

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open Uniform.Residual.B16Uniform.Census B15.Macro.Residual.B15Macro DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.FullRim
open scoped BigOperators

def seen {k b : Nat} (p : Fin k → Fin b) := Finset.univ.image p
def lone {k b : Nat} (p : Fin k → Fin b) (o : Fin b) : Prop := ∀i j,p i=o → p j=o → i=j
instance {k b : Nat} (p : Fin k → Fin b) (o : Fin b) : Decidable (lone p o) :=
  inferInstanceAs (Decidable (∀i j,p i=o → p j=o → i=j))

def twice {k b : Nat} (p : Fin k → Fin b) := (seen p).filter fun o => ¬lone p o
def profile {k b : Nat} (p : Fin k → Fin b) := ((seen p).card,(twice p).card)

theorem profile_congr {k l b c : Nat} {p : Fin k → Fin b} {q : Fin l → Fin c}
    (e : Fin k ≃ Fin l) (a : Fin b ≃ Fin c) (matchUp : ∀i, a (p i)=q (e i)) :
    profile p=profile q := by
  have hit (o : Fin b) : o∈seen p ↔ a o∈seen q := by
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨e i,Finset.mem_univ _,(matchUp i).symm⟩
    · intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      obtain ⟨i,rfl⟩ := e.surjective j
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,a.injective ((matchUp i).trans hj)⟩
  have single (o : Fin b) : lone p o ↔ lone q (a o) := by
    constructor
    · intro one x y hx hy
      obtain ⟨i,rfl⟩ := e.surjective x
      obtain ⟨j,rfl⟩ := e.surjective y
      exact congrArg e (one i j (a.injective ((matchUp i).trans hx)) (a.injective ((matchUp j).trans hy)))
    · intro one i j hi hj
      exact e.injective (one _ _ ((matchUp i).symm.trans (congrArg a hi)) ((matchUp j).symm.trans (congrArg a hj)))
  have image (P : Finset (Fin b)) (Q : Finset (Fin c)) (h : ∀i,i∈P ↔ a i∈Q) :
      P.card=Q.card := by
    have eq : P.image a=Q := by
      ext t
      obtain ⟨i,rfl⟩ := a.surjective t
      constructor
      · intro hi
        obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hi
        exact (h i).mp (a.injective eq ▸ hj)
      · intro hi
        exact Finset.mem_image.mpr ⟨i,(h i).mpr hi,rfl⟩
    rw [←eq,Finset.card_image_of_injective _ a.injective]
  apply Prod.ext
  · exact image _ _ hit
  · change (twice p).card=(twice q).card
    apply image
    intro o
    simp only [twice,Finset.mem_filter,hit,single]

/-- The finite profile of the actual support labels satisfies the geometric
price and multiplicity constraints at the given boundary count. -/
theorem support_profile {n : Nat} {D : RadialStrictVoronoiCover n workingUpper}
    (X : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) {b : Nat} (hb : D.B=b) :
    let p := profile fun i : Fin X.cycle.length => (X.support i).owner
    supported b X.cycle.length p.1 p.2=true := by
  classical
  let label := fun i : Fin X.cycle.length => (X.support i).owner
  have same : twice label=repeatedOwners X := by
    unfold twice repeatedOwners
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  change supported b X.cycle.length (DiskCovering.N26.Lower.Minimality.usedOwners X).card (twice label).card=true
  rw [same]
  exact actual_supported_at D X hb

def profileOK (w : List Nat) : Bool :=
  let p := profile (fun i : Fin w.length => cyclicPin (advanceBefore w i.val))
  supported 16 w.length p.1 p.2

def sourceWords (k : Nat) := (weakWords k 16).filter profileOK

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=16) (cap : R≤workingUpper) (hm : D.m=26)

include hb cap hm

/-- The positive outer rim of the original patch and the area-selected angular
cycle have the same sites, edge order and supporting boundary owners. -/
theorem rim_equiv_labels (X : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) :
    ∃ e : Fin X.cycle.length ≃ Fin A.rim.size, ∀ i,
      A.rim.vertex (e i)=X.cycle.vertex i ∧
      A.rim.vertex (finRotate A.rim.size (e i))=X.cycle.vertex (finRotate X.cycle.length i) ∧
      A.supportOwner (e i)=(X.support i).owner := by
  let B (i : Fin X.cycle.length) :=
    Minimality.EightSupport.edge_identified_mid D cap hm A X (Or.inr (Or.inr (Or.inl hb))) i
  let f := fun i => (B i).choose
  have corr (i : Fin X.cycle.length) := (B i).choose_spec
  have next (i : Fin X.cycle.length) : f (finRotate X.cycle.length i)=finRotate A.rim.size (f i) :=
    A.rim.vertex.injective ((corr _).1.trans (corr i).2.1.symm)
  have inj : Function.Injective f := fun i j eq =>
    X.cycle.vertex_injective ((corr i).1.symm.trans ((congrArg A.rim.vertex eq).trans (corr j).1))
  let base : Fin X.cycle.length := ⟨0,by have := ((shell_cases X hm).2.2.1 hb).1; omega⟩
  have each (n : Nat) : f ((finRotate _)^[n] base)=(finRotate _)^[n] (f base) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',next,ih]
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨n,hn⟩ := (rotateAt_bijective (f base)).surjective j
    exact ⟨(finRotate _)^[n.val] base,(each n.val).trans hn⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,corr⟩

theorem rim_equiv (X : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) :
    ∃ e : Fin X.cycle.length ≃ Fin A.rim.size, ∀ i,A.supportOwner (e i)=(X.support i).owner := by
  obtain ⟨e,bind⟩ := rim_equiv_labels D A hb cap hm X
  exact ⟨e,fun i => (bind i).2.2⟩

theorem actual_profile (cut : Fin A.rim.size) : profileOK (word D A hb cut)=true := by
  obtain ⟨X⟩ := original_cycle D cap
  obtain ⟨e,owners⟩ := rim_equiv D A hb cap hm X
  let w := word D A hb cut
  let addr := fun i : Fin w.length => cyclicPin (advanceBefore w i.val)
  let arc := arcOf D hb (firstOwner (D:=D) A cut)
  let hk : w.length=A.rim.size := by simp [w,word,supportWord]
  let labels : Fin w.length ≃ Fin A.rim.size := ((finCongr hk).trans
    (Equiv.ofBijective (rotateAt cut) (rotateAt_bijective cut))).trans (finRotate _).symm
  have corr (i : Fin w.length) : arc (addr i)=A.supportOwner (labels i) := by
    change arcOf D hb _ (cyclicPin (advanceBefore w i.val))=_
    rw [arc_iter]
    exact (support_address D A (Winding.step D A hb) (transport D A hb) cut i.val
      (hk ▸ i.isLt.le)).symm
  let support := fun i : Fin X.cycle.length => (X.support i).owner
  have labelEq (i : Fin w.length) : arc (addr i)=support ((labels.trans e.symm) i) := by
    have key := owners (e.symm (labels i))
    rw [e.apply_symm_apply] at key
    exact (corr i).trans key
  have he := profile_congr (p:=addr) (q:=support) (labels.trans e.symm) arc labelEq
  have hk' : w.length=X.cycle.length := by
    exact hk.trans (by simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm)
  change supported 16 w.length (profile addr).1 (profile addr).2=true
  rw [he,hk']
  exact support_profile X (show (atCap D cap).B=16 from hb)

/-- Every genuinely cut macro belongs to the independently generated full
source domain, with the single/repeated-owner budget computed from its own
cyclic prefix sums. -/
theorem source_complete (cut : Fin A.rim.size) : word D A hb cut∈sourceWords A.rim.size :=
  List.mem_filter.mpr ⟨(actual_word D A hb cap hm cut).1,actual_profile D A hb cap hm cut⟩

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
