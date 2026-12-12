module

public import DiskCovering.N29.Lower.B16.SmallEarPrice
public import DiskCovering.N29.Lower.B17.CompoundGeometry
public import DiskCovering.N29.Lower.B16.ChordExit
public import DiskCovering.N29.Lower.Residual.SpokeCore
meta import DiskCovering.N29.Lower.B16.SmallEarPrice
meta import DiskCovering.N29.Lower.B17.CompoundGeometry
meta import DiskCovering.N29.Lower.B16.ChordExit
meta import DiskCovering.N29.Lower.Residual.SpokeCore

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext diskEdges positiveOwners switchPoint)
open Geometry.Basic (cross dot length sqNorm vsmul)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain
open DiskCovering.N29.Lower.Classification.OriginalArea Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Residual.Receiver00
open Residual.Bridge.Receiver.BridgeLeaf (steps)
open scoped BigOperators Classical
noncomputable section
abbrev Slot := Fin 16
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)

theorem radii (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (i : Slot) :
    Contains ownerRange (length (scaled d (ownerAt D hb i))) := by
  have own:=(OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem (ownerAt D hb) (Finset.mem_univ i)
  have rad:=DiskCovering.N29.Lower.Classification.AnnularPrice.original_radius M coarse cap own
  norm_num [DiskCovering.N29.Lower.Classification.AnnularPrice.owners,ownerRange,B17.Classification.SeventeenEleven.Domain.far,DiskCovering.N29.Lower.Classification.OriginalArea.p,scaled,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q,B18.Classification.Eighteen.Chord.q] at rad ⊢
  exact rad

def turn (i : Slot) := Geometry.Basic.VectorAngle.angle (scaled d (ownerAt D hb i)) (scaled d (ownerAt D hb (i+1)))
theorem rim_turns (L : CappedMinimum 29 n r d) : 2*Real.pi≤∑ i,turn D hb i := by
  have h := DiskCovering.N29.Lower.Classification.AnnularPrice.owner_turns D L (by omega)
  have aux {k : ℕ} (same : k=16) (o : Fin k→Fin n) :
      (∑ j,Geometry.Basic.VectorAngle.angle (scaled d (o j)) (scaled d (o (cycleNext j))))=
      ∑ i : Slot,Geometry.Basic.VectorAngle.angle (scaled d (o (finCongr same.symm i)))
        (scaled d (o (finCongr same.symm (OwnerAnnulus.Sixteen.Cut.nextOwner i)))) := by
    subst k
    have next : ∀ i : Slot,cycleNext i=OwnerAnnulus.Sixteen.Cut.nextOwner i := by decide
    simp [next]
  exact h.trans_eq (aux hb D.owner)

theorem step (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (large : ∀ i,1<length (scaled d (ownerAt D hb i))) (i : Slot) :
    let a:=scaled d (ownerAt D hb i);let b:=scaled d (ownerAt D hb (i+1))
    0≤cross a b ∧ Geometry.Basic.SignedAngle.value a b=turn D hb i ∧
    turn D hb i≤beta B18.Classification.Eighteen.Chord.q (length a)+beta B18.Classification.Eighteen.Chord.q (length b) := by
  let j := finCongr hb.symm i
  have shift {b : ℕ} (h : b=16) (i : Slot) : cycleNext (finCongr h.symm i)=finCongr h.symm (OwnerAnnulus.Sixteen.Cut.nextOwner i) := by
    subst b; exact (show ∀ i : Slot,cycleNext i=OwnerAnnulus.Sixteen.Cut.nextOwner i by decide) i
  have ne : D.owner j≠D.owner (cycleNext j) := D.listed.1.ne (by rw [shift hb i];exact (finCongr hb.symm).injective.ne ((show ∀ i : Slot,i≠OwnerAnnulus.Sixteen.Cut.nextOwner i by decide) i))
  have left := DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance.actual_cross L D.arcs ne
  rw [shift hb i] at left
  let x := ownerAt D hb i
  let y := ownerAt D hb (OwnerAnnulus.Sixteen.Cut.nextOwner i)
  have crossPos : 0≤cross (scaled d x) (scaled d y) := by
    have eq : cross (scaled d x) (scaled d y)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*cross (d x) (d y) := by dsimp [scaled,vsmul,cross];ring
    rw [eq];exact mul_nonneg (sq_nonneg _) left.le
  refine ⟨crossPos,ite_eq_left crossPos,?_⟩
  let u := switchPoint D.turns j
  let z := vsmul (B18.Classification.Eighteen.Chord.q:ℝ) u
  obtain ⟨unit,tie,leg⟩ := D.arcs.closed_arcs.switch_incidence L.covering j
  rw [shift hb i] at tie
  have ru : length z=(B18.Classification.Eighteen.Chord.q:ℝ) := by
    rw [show length z=(B18.Classification.Eighteen.Chord.q:ℝ)*length u from length_vsmul_nonneg _ _ (by norm_num [B18.Classification.Eighteen.Chord.q])]
    simp [u,length,unit]
  have ax : sqDist (scaled d x) z≤1 := by rw [sqDist_swap];exact B17.K11.Classification.SeventeenEleven.Domain.small L cap leg
  have by' : sqDist (scaled d y) z≤1 := by rw [sqDist_swap];exact B17.K11.Classification.SeventeenEleven.Domain.small L cap (tie ▸ leg)
  exact DiskCovering.N29.Lower.Classification.AnnularPrice.common_foot ru (large i) (large (OwnerAnnulus.Sixteen.Cut.nextOwner i)) ax by'

def triangle (i : Slot) : Finset (Fin n):={ownerAt D hb i,ownerAt D hb (i+1),ownerAt D hb (i+2)}

theorem skip (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (large : ∀ i,1<length (scaled d (ownerAt D hb i))) (i : Slot) (actual : triangle D hb i∈D.labels.1) :
    let z:=fun k=>scaled d (ownerAt D hb k)
    Geometry.Basic.SignedAngle.value (z i) (z (i+2))=turn D hb i+turn D hb (i+1) ∧
    turn D hb i+turn D hb (i+1)≤Real.arcsin (1/length (z i))+Real.arcsin (1/length (z (i+2))) := by
  let Z:=fun k=>scaled d (ownerAt D hb k)
  let o:=ownerAt D hb
  have oi:=(OwnerAnnulus.Sixteen.Cut.rim16 D hb).1
  have neq:=(by decide : ∀ j:Slot,j≠j+1 ∧ j≠j+2 ∧ j+1≠j+2) i
  obtain ⟨w,e1,e2,leg⟩:=B17.K11.Classification.SeventeenEleven.Domain.circle L cap actual (i:=o i) (j:=o (i+1)) (k:=o (i+2))
    (by simp [triangle,o]) (by simp [triangle,o]) (by simp [triangle,o]) (oi.ne neq.1) (oi.ne neq.2.1) (oi.ne neq.2.2)
  have left : sqDist w (Z i)≤(1:ℝ)^2 := by simpa using leg
  have mid : sqDist w (Z (i+1))≤(1:ℝ)^2 := by simpa using e1 ▸ leg
  have right : sqDist w (Z (i+2))≤(1:ℝ)^2 := by simpa using e2 ▸ leg
  have dot (j : Slot) (v : sqDist w (Z j)≤(1:ℝ)^2) := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (by norm_num : 0≤(1:ℝ)) (large j) v
  have wp : 0<Geometry.Basic.dot w w := by simpa [Geometry.Basic.dot,sqNorm,pow_two] using Geometry.Basic.SignedAngle.norm_pos_of_dot_pos (dot i left)
  have chain := Geometry.Basic.SignedAngle.value_add_of_halfPlane (dot i left) (dot _ mid) (dot _ right)
  have center := Geometry.Basic.SignedAngle.value_add_of_halfPlane (dot i left) wp (dot _ right)
  have a:=(step D hb L cap large i).2.1
  have b:=(step D hb L cap large (i+1)).2.1
  change Geometry.Basic.SignedAngle.value (Z i) (Z (i+1))=turn D hb i at a
  change Geometry.Basic.SignedAngle.value (Z (i+1)) (Z (i+1+1))=turn D hb (i+1) at b
  rw [show i+1+1=i+2 by abel] at b
  have l := DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(1:ℝ)) (large i) left
  have r := DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(1:ℝ)) (large _) right
  have pl := le_abs_self (Geometry.Basic.SignedAngle.value (Z i) w)
  have pr := le_abs_self (Geometry.Basic.SignedAngle.value w (Z (i+2)))
  rw [Geometry.Basic.SignedAngle.abs_value] at pl
  rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.VectorAngle.angle_symm w _] at pr
  refine ⟨by linarith only [a,b,chain],?_⟩
  change _≤Real.arcsin (1/length (Z i))+Real.arcsin (1/length (Z (i+2)))
  linarith only [l,r,pl,pr,center,chain,a,b]

theorem actual_ear (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {f : Finset (Fin n)}
    (hf : f∈D.labels.1) (sub : f⊆positiveOwners d) : ∃ t : Slot,triangle D hb t∈D.labels.1 := by
  let o:=ownerAt D hb
  have actual:=(OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1
  obtain ⟨a,b,c,ab,ac,bc,eq⟩:=Finset.card_eq_three.mp (D.incidences.faces f hf).1
  subst f
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (actual.symm ▸ sub (Finset.mem_insert_self a _))
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (actual.symm ▸ sub (show b∈({o i,b,c}:Finset (Fin n)) by simp))
  obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp (actual.symm ▸ sub (show c∈({o i,o j,c}:Finset (Fin n)) by simp))
  have ij:=OwnerAnnulus.Sixteen.Cut.owner_chord_steps D hb L.covering cap (adjacent_of_face hf ab (by simp) (by simp))
  have ik:=OwnerAnnulus.Sixteen.Cut.owner_chord_steps D hb L.covering cap (adjacent_of_face hf ac (by simp) (by simp))
  have jk:=OwnerAnnulus.Sixteen.Cut.owner_chord_steps D hb L.covering cap (adjacent_of_face hf bc (by simp) (by simp))
  have chosen : ∀ i j k : Slot,i≠j → i≠k → j≠k → (steps i j≤3 ∨ steps j i≤3) →
      (steps i k≤3 ∨ steps k i≤3) → (steps j k≤3 ∨ steps k j≤3) →
      ∃ t:Slot,t∈({i,j,k}:Finset Slot) ∧ t+2∈({i,j,k}:Finset Slot) := by native_decide
  obtain ⟨t,a,b⟩:=chosen i j k (fun e=>ab (congrArg o e)) (fun e=>ac (congrArg o e)) (fun e=>bc (congrArg o e)) ij ik jk
  have mem {s:Slot} (h : s∈({i,j,k}:Finset Slot)) : o s∈({o i,o j,o k}:Finset (Fin n)) := by
    simpa only [Finset.image_insert,Finset.image_singleton] using Finset.mem_image_of_mem o h
  have ne:=(OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((by decide : ∀ t:Slot,t+2≠t) t)
  have chord:=mem_neighbors.mp (adjacent_of_face hf ne (mem b) (mem a))
  have fill:=D.incidences.recurs.filled_labels (by omega : 2≤(positiveOwners d).card)
  have side (s:Slot) : ({o s,o (s+1)}:Finset (Fin n))∈diskEdges D.labels.1 := fill.rim_subset (OwnerAnnulus.Sixteen.Cut.rim_side (D:=D) (hb:=hb) s)
  have next : t+1+1=t+2 := by abel
  exact ⟨t,Residual.Receiver.SpokeWalk.clique_face D (side t) (by simpa only [next] using side (t+1)) chord⟩

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar
