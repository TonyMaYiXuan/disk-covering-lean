module

public import DiskCovering.N28.Lower.Minimality.Flat27.JointWord
public import DiskCovering.N28.Lower.B16.OuterBand
public import DiskCovering.N28.Lower.Classification.OwnerCycleRotation
public import DiskCovering.N28.Lower.Minimality.EarPayment16
meta import DiskCovering.N28.Lower.Minimality.Flat27.JointWord
meta import DiskCovering.N28.Lower.B16.OuterBand
meta import DiskCovering.N28.Lower.Classification.OwnerCycleRotation
meta import DiskCovering.N28.Lower.Minimality.EarPayment16

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRoute
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Classification.OwnerCycleRotation
open scoped Classical BigOperators
noncomputable section
abbrev Inner := Fin 9 ⊕ Fin 2
abbrev Role := Fin 16 ⊕ Inner

def innerNumber : Inner → Fin 27 := Sum.elim (fun i => ⟨16+i.val,by omega⟩) (fun j => ⟨25+j.val,by omega⟩)
def number : Role → Fin 27 := Sum.elim onRim innerNumber
def prefixSize (w : Word) (i : Fin 9) := ((w.take i.val).map advance).sum
def width (w : Word) (i : Fin 9) := advance (w.getD i.val 0)

def hasEdge (w : Word) (u v : Fin 27) := ∃ t∈faces w,u∈t ∧ v∈t
instance (w : Word) (u v : Fin 27) : Decidable (hasEdge w u v) := by unfold hasEdge; infer_instance
private theorem symm {w : Word} {u v} (h : hasEdge w u v) : hasEdge w v u := by
  obtain ⟨t,ht,hu,hv⟩ := h
  exact ⟨t,ht,hv,hu⟩

private def beltOK (w : Word) : Bool := decide (
  (∀ a : Fin 16,hasEdge w (onRim a) (onRim (a+1))) ∧
  (∀ i : Fin 9, ∀ k : Fin 4,k.val≤width w i →
    hasEdge w (innerNumber (.inl i)) (onRim (Fin.ofNat 16 (prefixSize w i+k.val)))))

set_option maxRecDepth 65536 in
private theorem belts : roots.all beltOK=true := by native_decide

def innerSite {d : Fin 27 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
    (sh : Fin 9 ≃ Fin A.rim.size) (dp : Fin 2 ↪ Fin 27) : Inner → Fin 27 :=
  Sum.elim (fun i => A.rim.vertex (sh i)) dp

/-- Only the labelled edges between two actual non-owners are needed
from the core classification. Every owner edge, annular slot, and original
face link to a boundary center is derived from the actual saturated frame. -/
structure Core {d : Fin 27 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C) (w : Word) where
  shell : Fin 9 ≃ Fin A.rim.size
  step (i : Fin 9) : shell (i+1)=finRotate A.rim.size (shell i)
  deep : Fin 2 ↪ Fin 27
  deepMem (i) : deep i∈deepSites d
  advances (i) : A.advance (shell i)=width w i
  edges (f : VoronoiFace d) (i j : Inner) : innerSite A shell deep i∈f.val →
    innerSite A shell deep j∈f.val → i≠j → hasEdge w (innerNumber i) (innerNumber j)

namespace Core
variable {d : Fin 27 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} {w : Word}
variable (K : Core A w)

def base := A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (K.shell 0))
def order (h16 : C.count=16) := shifted h16 ((finCongr h16.symm).symm K.base)

theorem step_order (h16 : C.count=16) (j : Fin 16) : K.order h16 (j+1)=C.next (K.order h16 j) :=
  (next_shift _ _ _).symm

private theorem iterate_order (h16 : C.count=16) (a : Nat) :
    K.order h16 (Fin.ofNat 16 a)=C.next^[a] K.base := by
  induction a with
  | zero => simp [order,shifted]
  | succ k ih =>
    have eq : Fin.ofNat 16 (k+1)=Fin.ofNat 16 k+1 := by
      apply Fin.ext
      change (k+1)%16=(k%16+1)%16
      simp [Nat.mod_add_mod]
    rw [eq,K.step_order,ih,Function.iterate_succ_apply']

private theorem prefix_succ (hw : w.length=9) (i : Fin 8) :
    prefixSize w i.succ=width w i.castSucc+prefixSize w i.castSucc := by
  change ((w.take (i.val+1)).map advance).sum=advance (w.getD i.val 0)+((w.take i.val).map advance).sum
  have hi : i.val<w.length := by omega
  rw [List.take_succ_eq_append_getElem hi,List.map_append,List.sum_append]
  simp [List.getD_eq_getElem?_getD,hi,Nat.add_comm]

private theorem starts (hw : w.length=9) (Q : originalBlock A.root=interiorSites d)
    (no : IsEmpty (OwnerFace d)) (i : Fin 9) :
    A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (K.shell i))=C.next^[prefixSize w i] K.base := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have step : i.castSucc + 1 = i.succ := Fin.ext (by simp)
    have eq : K.shell i.succ=finRotate A.rim.size (K.shell i.castSucc) := by
      simpa only [step] using K.step i.castSucc
    rw [eq,Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply,A.support_advance Q no,K.advances,ih,
      prefix_succ hw,Function.iterate_add_apply]

def site (h16 : C.count=16) : Role → Fin 27 :=
  Sum.elim (fun a => C.owner (K.order h16 a)) (innerSite A K.shell K.deep)

private theorem bij (h16 : C.count=16) : Function.Bijective (K.site h16) := by
  have ss (i) : A.rim.vertex (K.shell i)∈interiorSites d :=
    originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem _)).1
  have dd (i) := (Finset.mem_sdiff.mp (K.deepMem i)).1
  have oi (i) : C.owner (K.order h16 i)∉interiorSites d := fun h => mem_interiorSites.mp h (C.owner_boundary _)
  have sd (i j) : A.rim.vertex (K.shell i)≠K.deep j := fun he =>
    (Finset.mem_sdiff.mp (K.deepMem j)).2 (he ▸ (Finset.mem_inter.mp (A.rim.vertex_mem _)).2)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [Role,Inner]⟩
  rintro (a|(a|a)) (b|(b|b)) he
  · exact congrArg Sum.inl ((K.order h16).injective (C.owner_injective he))
  · change C.owner (K.order h16 a) = A.rim.vertex (K.shell b) at he
    exact (oi a (he.symm ▸ ss b)).elim
  · change C.owner (K.order h16 a) = K.deep b at he
    exact (oi a (he.symm ▸ dd b)).elim
  · change A.rim.vertex (K.shell a) = C.owner (K.order h16 b) at he
    exact (oi b (he ▸ ss a)).elim
  · exact congrArg (fun i : Fin 9 => Sum.inr (Sum.inl i)) (K.shell.injective (A.rim.vertex.injective he))
  · exact (sd a b he).elim
  · change K.deep a = C.owner (K.order h16 b) at he
    exact (oi b (he ▸ dd a)).elim
  · exact (sd b a he.symm).elim
  · exact congrArg (fun i : Fin 2 => Sum.inr (Sum.inr i)) (K.deep.injective he)

private theorem owner_pair (h16 : C.count=16)
    (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) (f : VoronoiFace d)
    {a b : Fin 16} (ne : a≠b) (ha : C.owner (K.order h16 a)∈f.val)
    (hb : C.owner (K.order h16 b)∈f.val) : b=a+1 ∨ a=b+1 := by
  rcases DiskCovering.N28.Lower.Minimality.EarPayment16.consecutive hn A.diagram.normalized hp h16
      ((K.order h16).injective.ne ne) f ha hb with h|h
  · exact Or.inl ((K.order h16).injective (h.trans (K.step_order h16 a).symm))
  · exact Or.inr ((K.order h16).injective (h.trans (K.step_order h16 b).symm))

include K in
theorem chart (hw : Constraints w) (h16 : C.count=16) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (Q : originalBlock A.root=interiorSites d) : Nonempty (Chart C w) := by
  have no : IsEmpty (OwnerFace d) :=
    ⟨fun f => DiskCovering.N28.Lower.Minimality.EarPayment16.no_owner_face hn A.diagram.normalized hp h16 f.val f.prop⟩
  have fit := of_decide_eq_true (List.all_eq_true.mp belts w (listed hw))
  change (∀ a : Fin 16,hasEdge w (onRim a) (onRim (a+1))) ∧
    (∀ i : Fin 9, ∀ k : Fin 4, k.val≤width w i → hasEdge w (innerNumber (.inl i))
      (onRim (Fin.ofNat 16 (prefixSize w i+k.val)))) at fit
  let phys := Equiv.ofBijective (K.site h16) (K.bij h16)
  have num : Function.Bijective number := by
    change (∀ ⦃a b : Role⦄, number a=number b → a=b) ∧ ∀ y : Fin 27,∃ x : Role,number x=y
    native_decide
  let N := Equiv.ofBijective number num
  let P := N.symm.trans phys
  have place (u : Role) : P (number u)=K.site h16 u := by
    change phys (N.symm (N u))=_
    exact congrArg phys (N.symm_apply_apply u)
  have od (f : VoronoiFace d) {i : Fin 2} {a : Fin 16}
      (hD : K.deep i∈f.val) (hO : C.owner (K.order h16 a)∈f.val) : False := by
    have H := Geometry.CentralPatch.CentralPatchLink.deep_face_subset A.diagram.normalized A.root (A.deep (K.deepMem i))
      (Finset.mem_sdiff.mp (K.deepMem i)).2 f hD hO
    exact (mem_interiorSites.mp (originalBlock_subset A.root H)) (C.owner_boundary _)
  have os (f : VoronoiFace d) (s : Fin 9) (a : Fin 16)
      (hS : A.rim.vertex (K.shell s)∈f.val) (hO : C.owner (K.order h16 a)∈f.val) :
      hasEdge w (innerNumber (.inl s)) (onRim a) := by
    let i := K.shell s
    have distinct : C.owner (K.order h16 a)≠A.rim.vertex i := fun he =>
      (mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1))
        (he ▸ C.owner_boundary _)
    have hm : C.owner (K.order h16 a) ∈ neighbors d (A.rim.vertex i) ∩ unitBoundaryCells d :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr ⟨distinct.symm,f.witness,
        f.witness_mem A.diagram.normalized.no_three_collinear _ hS,
        f.witness_mem A.diagram.normalized.no_three_collinear _ hO⟩,C.owner_boundary _⟩
    rw [(B16.Classification.ActualCentral.Frame.owner_neighbors A) Q i] at hm
    obtain ⟨j,_,heq⟩ := Finset.mem_image.mp hm
    have hj := C.owner_injective heq
    have hslot := A.ownerAt_iterate Q no i j
    rw [show A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)=_ from K.starts hw.size Q no s] at hslot
    have ea : Fin.ofNat 16 (prefixSize w s+j.val)=a := by
      apply (K.order h16).injective
      rw [K.iterate_order,Nat.add_comm,Function.iterate_add_apply,←hslot,hj]
    have lim : j.val≤width w s := (Nat.le_of_lt_succ j.isLt).trans_eq (K.advances s)
    have bound : width w s<4 := Nat.mod_lt _ (by decide)
    have H := fit.2 s ⟨j.val,by omega⟩ lim
    rwa [ea] at H
  have step (i : Fin 16) : K.order h16 (nextOwner i)=C.next (K.order h16 i) := by
    have eq : nextOwner i=i+1 := by apply Fin.ext; rfl
    rw [eq]; exact K.step_order h16 i
  refine ⟨⟨P,K.order h16,fun i => place (Sum.inl i),step,?_⟩⟩
  intro f a b ha hb hne
  obtain ⟨u,rfl⟩ := num.surjective a
  obtain ⟨v,rfl⟩ := num.surjective b
  rw [place] at ha hb
  have uv : u≠v := fun h => hne (congrArg number h)
  rcases u with x|x <;> rcases v with y|y
  · have ne : x≠y := fun h => uv (congrArg Sum.inl h)
    rcases K.owner_pair h16 hn hp f ne ha hb with h|h
    · subst y; exact fit.1 x
    · subst x; exact symm (fit.1 y)
  · rcases y with s|j
    · exact symm (os f s x hb ha)
    · exact (od f hb ha).elim
  · rcases x with s|j
    · exact os f s y ha hb
    · exact (od f ha hb).elim
  · exact K.edges f x y ha hb (fun h => uv (congrArg Sum.inr h))

include K in
/-- A reading of the actual inner edges determines an impossible original
configuration once the saturated annulus fixes its boundary labels. -/
theorem excluded (hw : Constraints w) (h16 : C.count=16) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (Q : originalBlock A.root=interiorSites d) : False := by
  obtain ⟨H⟩ := K.chart hw h16 hn hp Q
  obtain ⟨b,hb,rs,hd,r,hr,⟨M⟩⟩ := recognize hw H
  exact M.excluded hn hb hd hr

end Core
end
end DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRoute
