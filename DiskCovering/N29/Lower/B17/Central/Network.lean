module

public import DiskCovering.N29.Lower.B17.Central.FacesAll

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim ShellPatch cycleNext positiveOwners switchPoint)
open Geometry.Basic (sqNorm)
open Geometry.Radial (sqDist_swap)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped Classical
noncomputable section
abbrev Rod := (Fin 17 × Fin 2) ⊕ (Fin 39 × Fin 3)
def anchor (i : Fin 17) : Fin 85:=⟨i.val,by omega⟩
def center (i : Fin 29) : Fin 85:=⟨17+i.val,by omega⟩
def faceNode (i : Fin 39) : Fin 85:=⟨46+i.val,by omega⟩
def owner (i : Fin 17) (k : Fin 2) : Fin 29:=Fin.castAdd 12 (if k=0 then i else nextOwner i)

def edge (ports : Fin 39→Fin 3 ↪ Fin 29) : Rod→Fin 85 × Fin 85
  | .inl (i,k)=>(anchor i,center (owner i k))
  | .inr (j,k)=>(faceNode j,center (ports j k))

theorem different (ports : Fin 39→Fin 3 ↪ Fin 29) : Function.Injective (edge ports) := by
  intro e f eq
  have a:=congrArg (fun z : Fin 85 × Fin 85=>z.1.val) eq
  have b:=congrArg (fun z : Fin 85 × Fin 85=>z.2.val) eq
  rcases e with ⟨i,k⟩|⟨i,k⟩ <;> rcases f with ⟨j,l⟩|⟨j,l⟩
  · change i.val=j.val at a;have same : i=j:=Fin.ext a;subst j
    have pair : Function.Injective (owner i) := (by decide : ∀ i : Fin 17,Function.Injective (owner i)) i
    have id : owner i k=owner i l:=Fin.ext (by change 17+(owner i k).val=17+(owner i l).val at b;omega)
    rw [pair id]
  · change i.val=46+j.val at a;omega
  · change 46+i.val=j.val at a;omega
  · change 46+i.val=46+j.val at a;have same : i=j:=Fin.ext (by omega);subst j
    have id : ports i k=ports i l:=Fin.ext (by change 17+(ports i k).val=17+(ports i l).val at b;omega)
    rw [(ports i).injective id]

theorem count (ports : Fin 39→Fin 3 ↪ Fin 29) : (Finset.univ.image (edge ports)).card=151 := by
  rw [Finset.card_image_of_injective _ (different ports),Finset.card_univ]
  norm_num [Rod,Fintype.card_sum,Fintype.card_prod]

def position (a : Fin 17→Point) (c : Fin 29→Point) (h : Fin 39→Point) (i : Fin 85) : Point :=
  if t : i.val<17 then a ⟨i.val,t⟩ else if s : i.val<46 then c ⟨i.val-17,by omega⟩ else h ⟨i.val-46,by omega⟩

theorem address (a : Fin 17→Point) (c : Fin 29→Point) (h : Fin 39→Point) :
    (∀ i,position a c h (anchor i)=a i) ∧ (∀ i,position a c h (center i)=c i) ∧
    ∀ i,position a c h (faceNode i)=h i := by
  refine ⟨fun i=>by simp [position,anchor,i.isLt],fun i=>?_,fun i=>?_⟩
  · simp [position,center,show ¬17+i.val<17 by omega,show 17+i.val<46 by omega]
  · simp [position,faceNode,show ¬46+i.val<17 by omega,show ¬46+i.val<46 by omega]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} 
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

def originalAnchor (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Fin 17) :=
  switchPoint D.turns (finCongr hb.symm i)

theorem touch (D : PhysicalDiagram d mark r) {P : ShellPatch (positiveOwners d) Q D.labels.1}
    (hb : (positiveOwners d).card=17) (L : Labels D Q P hb) (M : CappedMinimum 29 n r d)
    (i : Fin 17) : sqNorm (originalAnchor D hb i)=1 ∧
    ∀ k : Fin 2,sqDist (originalAnchor D hb i) (d (L.centers (owner i k)))≤r^2 := by
  let j:=finCongr hb.symm i
  have shift {m : ℕ} (h : m=17) (i : Fin 17) : cycleNext (finCongr h.symm i)=finCongr h.symm (nextOwner i) := by
    subst m;exact (by decide : ∀ i : Fin 17,cycleNext i=nextOwner i) i
  obtain ⟨sq,tie,leg⟩:=D.arcs.closed_arcs.switch_incidence M.covering j
  rw [shift hb i] at tie
  refine ⟨sq,fun k=>?_⟩
  by_cases zero : k=0
  · simpa [owner,zero,L.owner_at,ownerAt,originalAnchor,j] using leg
  · simpa [owner,zero,L.owner_at,ownerAt,originalAnchor,j] using (tie ▸ leg)

structure Physical (D : PhysicalDiagram d mark r) {P : ShellPatch (positiveOwners d) Q D.labels.1}
    (L : Labels D Q P hb) (fs : Fin 39→Finset (Fin n)) where
  witness : Fin 39→Point
  ports : Fin 39→Fin 3 ↪ Fin 29
  sites : ∀ j,Finset.univ.image (fun i=>L.centers (ports j i))=fs j
  same : ∀ j,inUnitDisk (witness j) ∧ ∀ i l : Fin 3,
    sqDist (witness j) (d (L.centers (ports j i)))=sqDist (witness j) (d (L.centers (ports j l)))
  bound : ∀ v : Rod,let p:=position (originalAnchor D hb) (d ∘ L.centers) witness
    sqDist (p (edge ports v).1) (p (edge ports v).2)≤r^2

theorem actual (D : PhysicalDiagram d mark r) {P : ShellPatch (positiveOwners d) Q D.labels.1}
    (M : CappedMinimum 29 n r d) (L : Labels D Q P hb) (hn : n=29)
    (fs : Fin 39→Finset (Fin n)) (real : ∀ j,fs j∈D.labels.1) : Nonempty (Physical D L fs) := by
  have onto : Function.Surjective L.centers := by
    have all : Finset.univ.image L.centers=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_image_of_injective _ L.centers.injective];simp [hn])
    intro x;obtain ⟨i,_,id⟩:=Finset.mem_image.mp (all.symm ▸ Finset.mem_univ x);exact ⟨i,id⟩
  let e:=Equiv.ofBijective L.centers ⟨L.centers.injective,onto⟩
  let base:=fun j=> (fs j).map e.symm.toEmbedding
  have three (j) : (base j).card=3:=by simpa [base] using (D.incidences.faces _ (real j)).1
  let b:=fun j=>(base j).orderEmbOfFin (three j)
  let ports:=fun j=>(b j).toEmbedding
  have hit (j) (k : Fin 3) : L.centers (ports j k)∈fs j := by
    have m:=(base j).orderEmbOfFin_mem (three j) k
    obtain ⟨u,mem,id⟩:=Finset.mem_map.mp m
    change e.symm u=ports j k at id
    change e (ports j k)∈fs j;rw [←id,e.apply_symm_apply];exact mem
  have site (j) : Finset.univ.image (fun k=>L.centers (ports j k))=fs j := by
    apply Finset.eq_of_subset_of_card_le
    · intro z m;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m;exact hit j i
    · have injective : Function.Injective (fun k => L.centers (ports j k)) :=
        L.centers.injective.comp (ports j).injective
      rw [Finset.card_image_of_injective _ injective,(D.incidences.faces _ (real j)).1]
      simp
  choose w disk legs using (fun j=>D.face_rods M.covering (real j))
  refine ⟨⟨w,ports,site,fun j=>⟨disk j,fun a b=>
    le_antisymm ((legs j _ (hit j a)).2 _) ((legs j _ (hit j b)).2 _)⟩,?_⟩⟩
  let p:=position (originalAnchor D hb) (d ∘ L.centers) w
  have pos:=address (originalAnchor D hb) (d ∘ L.centers) w
  rintro (⟨i,k⟩|⟨j,k⟩)
  · change sqDist (p (anchor i)) (p (center (owner i k)))≤_
    rw [show p (anchor i)=_ from pos.1 i,show p (center (owner i k))=_ from pos.2.1 _]
    exact (touch D hb L M i).2 k
  · change sqDist (p (faceNode j)) (p (center (ports j k)))≤_
    rw [show p (faceNode j)=_ from pos.2.2 j,show p (center (ports j k))=_ from pos.2.1 _]
    exact (sqDist_swap _ _).trans_le (legs j _ (hit j k)).1

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
