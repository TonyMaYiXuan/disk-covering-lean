module

public import DiskCovering.N29.Lower.B17.Bridge.ShellCharge
public import DiskCovering.N29.Lower.B17.CompoundGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

def wedge (d : Fin n→Point) (a b : Fin n) := cross (scaled d a) (scaled d b)/2

/-- Remove each actual ordinary ear once from the original directed polygon.
All retained and skipped edges still reference the same ordered list of owners. -/
theorem clipped_area (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (ori : Orientation D.labels) (pos : ∀ f,0<tripleArea d (ori.val f)) :
    let S := origins D hb
    let o := ownerAt D hb
    (∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept S,wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next S i)))+(∑ i∈S,area ori d (triangle D hb i))=
      ∑ f∈D.labels.1,area ori d f := by
  let S := origins D hb
  let K := K11.Classification.SeventeenEleven.Ear.Many.kept S
  let o := ownerAt D hb
  let w := fun i : Slot => wedge d (o i) (o (tip i))
  let b := fun i : Slot => wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next S i))
  let a := fun i : Slot => area ori d (triangle D hb i)
  have sub : S⊆K := K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb
  have fil : K.filter (·∈S)=S := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr sub)
  have rim (i : Slot) : (o i,o (tip i))∈D.labels.2 := (rim17 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have clip (i : Slot) (j : i∈S) : b i+a i=w i+w (tip i) := by
    have real := (Finset.mem_filter.mp j).2
    have ids := (by decide : ∀ i : Slot,i≠tip i ∧ i≠tip (tip i) ∧ tip i≠tip (tip i)) i
    have form : triangle D hb i={o i,o (tip i),o (tip (tip i))} := by simp [triangle,start,o,tip]
    have ar := DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.rim_area ori pos ((rim17 D hb).1.ne ids.1) ((rim17 D hb).1.ne ids.2.1)
      ((rim17 D hb).1.ne ids.2.2) (rim i) (form ▸ real)
    dsimp only [a,b,w];rw [form,ar,K11.Classification.SeventeenEleven.Ear.Many.next,ite_eq_left j]
    dsimp [tip,wedge,cross];ring
  have each (i : Slot) : b i+(if i∈S then a i else 0)=w i+(if i∈S then w (tip i) else 0) := by
    by_cases j : i∈S
    · simpa only [ite_eq_left j] using clip i j
    · simp [b,w,K11.Classification.SeventeenEleven.Ear.Many.next,j]
  have total := Finset.sum_congr (s₁:=K) rfl (fun i _ => each i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,fil] at total
  have saved := Finset.sum_sdiff (f:=w) (Finset.subset_univ (S.image tip))
  rw [Finset.sum_image (fun i _ j _ eq => K11.Classification.SeventeenEleven.Ear.Many.keys.1 eq)] at saved
  change (∑ i∈K,w i)+(∑ i∈S,w (tip i))=∑ i,w i at saved
  have raw : (∑ i,w i)=∑ e∈D.labels.2,wedge d e.1 e.2 := by
    rw [(rim17 D hb).2.2,Finset.sum_image (fun i _ j _ eq => (rim17 D hb).1 (congrArg Prod.fst eq))]
    rfl
  have st := DiskCovering.N29.Lower.Classification.OriginalArea.stokes ori d
  change (∑ f∈D.labels.1,area ori d f)=∑ e∈D.labels.2,wedge d e.1 e.2 at st
  exact total.trans (saved.trans (raw.trans st.symm))

theorem graded_area (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (short : K11.Classification.SeventeenEleven.Ear.Many.Ordinary D hb) (ori : Orientation D.labels) (pos : ∀ f,0<tripleArea d (ori.val f)) :
    let S := origins D hb
    let o := ownerAt D hb
    (∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept S,wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next S i)))=
      (∑ f∈row D 0,area ori d f)+(∑ f∈row D 1,area ori d f)+(∑ f∈row D 2,area ori d f) := by
  let O := positiveOwners d
  let F := D.labels.1
  let h := area ori d
  let m := fun f : Finset (Fin n) => (f∩O).card
  have third : row D 3=owners D := by
    ext f;change (f∈F.filter (fun f => m f=3)) ↔ (f∈F.filter (·⊆O))
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨mf,k⟩
      refine ⟨mf,?_⟩
      have size := (D.incidences.faces _ mf).1
      have eq : f∩O=f := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by change f.card≤m f;omega)
      exact Finset.inter_eq_left.mp eq
    · rintro ⟨mf,sub⟩;refine ⟨mf,?_⟩
      dsimp only [m];rw [Finset.inter_eq_left.mpr sub,(D.incidences.faces _ mf).1]
  have inj : Function.Injective (triangle D hb) := (Finset.image_injective (rim17 D hb).1).comp K11.Classification.SeventeenEleven.Ear.Many.starts_injective
  have last : (∑ f∈row D 3,h f)=∑ i∈origins D hb,h (triangle D hb i) := by
    rw [third,short,Finset.sum_image inj.injOn]
  have each (f : Finset (Fin n)) (mf : f∈F) : h f=
      (if m f=0 then h f else 0)+(if m f=1 then h f else 0)+(if m f=2 then h f else 0)+(if m f=3 then h f else 0) := by
    have le : m f≤f.card := Finset.card_le_card Finset.inter_subset_left
    have sz := (D.incidences.faces _ mf).1
    have cases : m f=0 ∨ m f=1 ∨ m f=2 ∨ m f=3 := by omega
    rcases cases with z|z|z|z <;> simp [z]
  have split := Finset.sum_congr rfl each
  simp only [Finset.sum_add_distrib] at split
  simp_rw [←Finset.sum_filter] at split
  change (∑ f∈F,h f)=(∑ f∈row D 0,h f)+(∑ f∈row D 1,h f)+(∑ f∈row D 2,h f)+(∑ f∈row D 3,h f) at split
  rw [last] at split
  have clipped := clipped_area D hb ori pos
  change _= (∑ f∈row D 0,h f)+(∑ f∈row D 1,h f)+(∑ f∈row D 2,h f)
  linarith only [clipped,split]

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
