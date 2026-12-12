module

public import DiskCovering.N29.Lower.B17.ChordFilling

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim diskEdges positiveOwners)
open Geometry.Basic (cross dot length sqNorm vsmul)
open Geometry.Radial (sqDist_swap)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear SeventeenEleven.Ear.Compound
open Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea K11.Classification.SeventeenEleven.Domain SeventeenEleven.Domain
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

private def slots (i : Slot) : Fin 4→Slot := ![i,i+1,i+2,i+3]
private theorem different : ∀ i : Slot,Function.Injective (slots i) := by decide

/-- The three actual positive consecutive angular increments are short
enough for one principal lift. The chord has a common unit-disk witness
even when neither one of its two incident triangles is all-owner. -/
theorem actual_turn (data : OwnerRadii D hb) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    {i : Slot} (edge : ownerAt D hb (i+3)∈neighbors D.labels.1 (ownerAt D hb i)) :
    let z := fun k => scaled d (ownerAt D hb k)
    Geometry.Basic.SignedAngle.value (z i) (z (i+3))=turn3 D hb i ∧
    turn3 D hb i≤Real.arcsin (1/length (z i))+Real.arcsin (1/length (z (i+3))) := by
  let o := ownerAt D hb
  let z := fun k => scaled d (o k)
  let δ := ownerTurn D hb
  have far (k : Slot) : 2<length (z k) := radius_large data k
  have pos (k : Slot) : 0<length (z k) := by linarith only [far k]
  have limits (k : Slot) : 0≤δ k ∧ δ k≤448/1000 :=
    ⟨(Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1,(DiskCovering.N29.Lower.B17.Classification.SeventeenFourChord.step D hb M cap k).2⟩
  have step (k : Slot) : Geometry.Basic.SignedAngle.value (z k) (z (k+1))=δ k :=
    (owner_step_of_large D M cap hb (fun j => by linarith only [far j]) k).2.1
  have add₂ : i+1+1=i+2 := by abel
  have add₃ : i+2+1=i+3 := by abel
  obtain ⟨α,_,h₀⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (pos i)
  have h₁ := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z (i+1)) (pos i) h₀
  rw [step] at h₁
  have h₂ := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z (i+1+1)) (pos (i+1)) h₁
  rw [step,add₂] at h₂
  have h₃ := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z (i+2+1)) (pos (i+2)) h₂
  rw [step,add₃] at h₃
  have hd : α+δ i+δ (i+1)+δ (i+2)-α∈Set.Ioo (-Real.pi) Real.pi := by
    obtain ⟨u,U⟩:=limits i;obtain ⟨v,V⟩:=limits (i+1);obtain ⟨w,W⟩:=limits (i+2)
    constructor <;> linarith only [u,v,w,U,V,W,Real.pi_gt_d2]
  have join : Geometry.Basic.SignedAngle.value (z i) (z (i+3))=turn3 D hb i := by
    have l:=Geometry.Basic.SignedAngle.value_of_polar_lifts (pos i) (pos (i+3)) h₀ h₃ hd
    change _=δ i+δ (i+1)+δ (i+2);linarith only [l]
  obtain ⟨f,m,inside⟩ := Finset.mem_biUnion.mp (mem_neighbors.mp edge)
  obtain ⟨w,_,rods⟩ := D.face_rods M.covering m
  let W := vsmul (B18.Classification.Eighteen.Chord.q:ℝ) w
  have included := (Finset.mem_powersetCard.mp inside).1
  have legs (k : Slot) (hit : o k∈f) : sqDist W (z k)≤(1:ℝ)^2 := by
    rw [sqDist_swap,one_pow]
    change sqDist (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (d (o k))) (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) w)≤1
    exact K11.Classification.SeventeenEleven.Domain.small M cap (rods _ hit).1
  have l := legs i (included (by simp [o]))
  have h := legs (i+3) (included (by simp [o]))
  have lpos : 1<length (z i) := by linarith only [far i]
  have hpos : 1<length (z (i+3)) := by linarith only [far (i+3)]
  have left := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (by norm_num) lpos l
  have right := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=1) (by norm_num) hpos h
  have center : 0<dot W W := by simpa [dot,sqNorm,pow_two] using Geometry.Basic.SignedAngle.norm_pos_of_dot_pos left
  have add := Geometry.Basic.SignedAngle.value_add_of_halfPlane left center right
  have pl := le_abs_self (Geometry.Basic.SignedAngle.value (z i) W)
  have pr := le_abs_self (Geometry.Basic.SignedAngle.value W (z (i+3)))
  rw [Geometry.Basic.SignedAngle.abs_value] at pl;rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.VectorAngle.angle_symm W _] at pr
  refine ⟨join,?_⟩
  linarith only [add,join,pl,pr,Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(1:ℝ)) lpos l,
    Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(1:ℝ)) hpos h]

/-- Every original three-index owner chord contradicts the strict area
price for the complementary fourteen rim edges and the chord. The true
face filling is recovered for arbitrary triangles and interior labels. -/
theorem impossible (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (hn : n≤29) {i j : Slot} (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i))
    (three : steps i j=3) : False := by
  have val := (by decide : ∀ i j : Slot,steps i j=3 → j=i+3) i j three
  subst j
  let o := ownerAt D hb
  let z := fun k => scaled d (o k)
  let p : Fin 4↪Fin n := ⟨fun j => o (slots i j),(rim17 D hb).1.comp (different i)⟩
  have fill := D.incidences.recurs.filled_labels (by omega : 2≤(positiveOwners d).card)
  have rim (k : Slot) : (o k,o (k+1))∈D.labels.2 := (rim17 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have next (k : Slot) : ({o k,o (k+1)}:Finset (Fin n))∈diskEdges D.labels.1 :=
    fill.rim_subset (Finset.mem_image_of_mem (fun e : Fin n×Fin n => ({e.1,e.2}:Finset (Fin n))) (rim k))
  have add₂ : i+1+1=i+2 := by abel
  have add₃ : i+2+1=i+3 := by abel
  have short : ({o (i+3),o i}:Finset (Fin n))∈diskEdges D.labels.1 := by
    simpa only [Finset.pair_comm] using mem_neighbors.mp edge
  have sides : ∀ k,SeventeenEleven.Ear.Compound.Quadrilateral.side p k∈diskEdges D.labels.1 := by
    intro k;rw [SeventeenEleven.Ear.Compound.Quadrilateral.side_eq];fin_cases k
    · exact next i
    · change ({o (i+1),o (i+2)}:Finset (Fin n))∈_;rw [←add₂];exact next (i+1)
    · change ({o (i+2),o (i+3)}:Finset (Fin n))∈_;rw [←add₃];exact next (i+2)
    · exact short
  obtain ⟨a,pos⟩:=D.incidences.recurs.original_orientation M
  obtain ⟨U,sub,count,surgery⟩:=SeventeenEleven.Ear.Compound.Quadrilateral.area a d p sides (rim i) fill.unique (fun f h => (D.incidences.faces f h).1) (Or.inl rfl) 2 (fun _ sz _ => sz)
  have data := owner_radii D hb M coarse cap
  apply patch_impossible data M cap hn (actual_turn data M cap edge) a pos U sub count
  change (∑ k∈removed i,cross (z k) (z (k+1))/2)-cross (z i) (z (i+3))/2=_
  rw [surgery]
  have ns:= (by decide : ∀ i : Slot,i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) i
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change _=cross (z i) (z (i+1))/2+(cross (z (i+1)) (z (i+2))/2+
    (cross (z (i+2)) (z (i+3))/2+cross (z (i+3)) (z i)/2))
  have rev : cross (z (i+3)) (z i)= -cross (z i) (z (i+3)) := by dsimp [cross];ring
  simp [removed,ns.1,ns.2.1,ns.2.2,add₂,add₃,rev];ring

theorem short (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (hn : n≤29) {i j : Slot} (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) :
    steps i j≤2 ∨ steps j i≤2 := by
  have lim := DiskCovering.N29.Lower.B17.Classification.SeventeenFourChord.short D hb M cap hn edge
  rcases lim with ab|ba
  · left
    by_contra! high
    exact impossible D hb M coarse cap hn edge (by omega)
  · right
    by_contra! high
    exact impossible D hb M coarse cap hn (neighbor_symm edge) (by omega)
end
end DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord
