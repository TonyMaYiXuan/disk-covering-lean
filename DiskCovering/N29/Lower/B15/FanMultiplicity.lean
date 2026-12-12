module

public import DiskCovering.N29.Lower.Classification.OriginalFourArea
public import DiskCovering.N29.Lower.B15.Bridge.Pair
public import DiskCovering.N29.Lower.Classification.FullAnnulusPhysical
public import DiskCovering.N29.Lower.Residual.Bridge.Turns
meta import DiskCovering.N29.Lower.Classification.OriginalFourArea
meta import DiskCovering.N29.Lower.B15.Bridge.Pair
meta import DiskCovering.N29.Lower.Classification.FullAnnulusPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenFan
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim arcTurnCap cycleNext positiveOwners)
open Geometry.Basic (cross)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open Residual.Bridge.Receiver.BridgeLeaf (steps reaches physical_short_turn lifted_step_bound liftDiff turnLimit)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
abbrev O := Fin 15
def sees (i j : O) := j=i ∨ j=i+1 ∨ j=i+2
instance (i j : O) : Decidable (sees i j) := by unfold sees;infer_instance
def within (i j : O) := steps i j≤2 ∨ steps j i≤2
instance (i j : O) : Decidable (within i j) := by unfold within;infer_instance

private theorem next {b : ℕ} (hb : b=15) (i : O) : cycleNext (finCongr hb.symm i)=finCongr hb.symm (i+1) := by
  subst b;apply Fin.ext;rfl
private theorem countSteps {b : ℕ} (hb : b=15) (i j : O) :
  steps (finCongr hb.symm i) (finCongr hb.symm j)=steps i j := by subst b;rfl

private theorem short (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=15)
    {i j : O} {x : Fin n} (p : reaches D x (finCongr hb.symm i)) (q : reaches D x (finCongr hb.symm j)) :
    ¬(5≤steps i j ∧ steps i j≤10) := by
  intro sig
  have cut : ∀ i j : O,5≤steps i j ∧ steps i j≤10 → i≠j ∧ (steps i j:ℚ)*arcTurnCap<1-turnLimit false ∧
      (steps j i:ℚ)*arcTurnCap<1-turnLimit false := by native_decide
  obtain ⟨ne,a,b⟩ := cut i j sig
  let f := finCongr hb.symm
  have p₁ := physical_short_turn D M.covering hu false rfl p q (by rw [countSteps hb];exact_mod_cast a)
  have p₂ := lifted_step_bound D.arcs (f j) (f i)
  have s : (steps (f j) (f i):ℝ)*(arcTurnCap:ℝ)<1-(turnLimit false:ℝ) := by rw [countSteps hb];exact_mod_cast b
  have diff : (f i).val≠(f j).val := fun h => ne (f.injective (Fin.ext h))
  have sum : liftDiff D.turns (f i) (f j)+liftDiff D.turns (f j) (f i)=1 := by
    rcases lt_or_gt_of_ne diff with h|h <;> simp [liftDiff,h,not_lt_of_gt h] <;> ring
  linarith only [p₁,p₂,s,sum]

def Run (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) (w : O→Fin n) (i : O) : Finset (Fin n) :=
  {w i,DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb i,DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (i+1)}

structure Original (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) where
  third : O→Fin n
  nonowner : ∀ i,third i∉positiveOwners d
  face : ∀ i,Run D hb third i∈D.labels.1
  near : ∀ i j,third i=third j → within i j
  atMostTwo : ∀ x : Fin n,(Finset.univ.filter (fun i => third i=x)).card≤2

private theorem closeTable : ∀ i j : O,(∀ a b,sees i a → sees j b → ¬(5≤steps a b ∧ steps a b≤10)) → within i j := by
  native_decide
private theorem threeSlots : ∀ U : Finset O,3≤U.card → (∀ i∈U,∀ j∈U,within i j) →
    ∃ k : O,∀ f : Fin 3,(⟨f.val,by omega⟩:O)+k∈U := by native_decide

/-- Multiplicity of any actual labelled ring. It applies to the caller's chosen rim
apex function, as well as to the function produced by rim_faces. -/
theorem bounded (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=15)
    (W : O→Fin n) (non : ∀ i,W i∉positiveOwners d) (row : ∀ i,Run D hb W i∈D.labels.1)
    (noThree : DiskCovering.N29.Lower.B15.Classification.FifteenStrip.NoThree D hb) :
    (∀ i j,W i=W j → within i j) ∧ ∀ x : Fin n,(Finset.univ.filter (fun i => W i=x)).card≤2 := by
  let f := finCongr hb.symm
  have different (i j : O) : W i≠DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb j := by
    intro eq
    apply non i
    rw [eq]
    exact D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (finCongr hb.symm j))
  have reach (i a : O) (pa : sees i a) : reaches D (W i) (f a) := by
    have left : DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb i∈neighbors D.labels.1 (W i) :=
      adjacent_of_face (row i) (different i i) (by simp [Run]) (by simp [Run])
    have right : DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (i+1)∈neighbors D.labels.1 (W i) :=
      adjacent_of_face (row i) (different i (i+1)) (by simp [Run]) (by simp [Run])
    rcases pa with rfl|rfl|rfl
    · exact Or.inl left
    · exact Or.inl right
    · exact Or.inr ⟨f (i+1),by rw [next hb];congr 1;abel,right⟩
  have close (i j : O) (same : W i=W j) : within i j :=
    closeTable i j (fun a b pa pb => short M hu hb (reach i a pa) (same.symm ▸ reach j b pb))
  refine ⟨close,?_⟩
  intro x
  by_contra! bad
  let U := Finset.univ.filter (fun i : O => W i=x)
  change 2 < U.card at bad
  obtain ⟨k,trip⟩ := threeSlots U (by omega) (fun i hi j hj => close i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  have zero := (Finset.mem_filter.mp (trip 0)).2
  apply noThree k x (zero ▸ non _)
  intro j
  let i := DiskCovering.N29.Lower.B15.Classification.FifteenStrip.base j+k
  have eq : W i=x := (Finset.mem_filter.mp (trip j)).2
  have face := row i
  change {W i,DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb i,DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (i+1)}∈D.labels.1 at face
  rw [eq] at face
  have idx : DiskCovering.N29.Lower.B15.Classification.FifteenStrip.base j+1+k=i+1 := by dsimp [i];abel
  have pair : {x,DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb i,DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (i+1)} =
      ({DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb i,DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (i+1),x}:Finset (Fin n)) := by
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [pair] at face
  simpa only [DiskCovering.N29.Lower.B15.Classification.FifteenStrip.labels,idx,i] using face

/-- Every original SOO apex occurs at most twice, on both the full-block
and the genuine bridge-leaf branches of the fifteen-owner disk. -/
theorem original (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=15)
    (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (noThree : DiskCovering.N29.Lower.B15.Classification.FifteenStrip.NoThree D hb) :
    Nonempty (Original D hb) := by
  obtain ⟨w,out,paid,_⟩ := DiskCovering.N29.Lower.Classification.AnnularPrice.rim_faces D (by omega) none
  let f := finCongr hb.symm
  let W := fun i : O => w (f i)
  have non (i : O) := out (f i)
  have row (i : O) : Run D hb W i∈D.labels.1 := by
    simpa only [Run,W,DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner,f,next hb] using paid (f i)
  obtain ⟨near,bound⟩ := bounded M hu hb W non row noThree
  exact ⟨⟨W,non,row,near,bound⟩⟩

/-- The actual exterior bridge leaf pays the four-face loss of the original
fifteen-owner disk, independently of the central triangulation. -/
theorem leaf_budget (M : CappedMinimum 29 n r d) {Q : Finset (Fin n)}
    (hn : n=29) (hb : (positiveOwners d).card=15) (T : Orientation D.labels)
    (leaf : Bridge.Classification.FifteenStrip.LeafCase D Q hb) :
    (∑ ij∈D.labels.2,cross (d ij.1) (d ij.2)/2)≤(41*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-119/100)*r^2 := by
  obtain ⟨x,y,i,alone,hy,parent,marks,four,count⟩ := leaf
  have outside : x∈Residual.Bridge.Receiver.BridgeLeaf.rest (positiveOwners d) Q := by rw [alone];simp
  have no : x∉positiveOwners d := fun h => (Finset.mem_sdiff.mp outside).2 (Finset.mem_union_right _ h)
  have faces := D.incidences.face_count
  have size : D.labels.1.card=41 := by omega
  have paid := DiskCovering.N29.Lower.Classification.FourLink.owner_cap D M T no four
  rw [size] at paid
  norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] at paid ⊢
  nlinarith only [paid,sq_nonneg r]

end
end DiskCovering.N29.Lower.B15.Classification.FifteenFan
