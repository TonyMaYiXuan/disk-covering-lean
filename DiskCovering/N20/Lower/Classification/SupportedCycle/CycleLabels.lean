module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.OwnerFirstLabels
public import DiskCovering.N20.Lower.Classification.NormalForms.LabelledCoverage

@[expose] public section

/-! A rotation of the actual outer owner order and an optional reversal
of the actual inner cycle are independent permutations of the same twenty
sites.  The optional deep site stays fixed.  In particular this construction
does not reflect an annulus or change any face: it supplies the literal site
bijection used to express the actual mixed word as a cap/fan model.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N20.Lower.Classification.CoreEnumeration DiskCovering.N20.Lower.Classification.NormalForms
open DiskCovering.N20.Lower.Classification.FiniteCoreBridge
noncomputable section

namespace CycleLabels

/-- Subtract the selected cut, with a piecewise linear representative. -/
def cutEquiv {B : ℕ} (start : Fin B) : Fin B ≃ Fin B where
  toFun i := ⟨if i.val<start.val then i.val+B-start.val else i.val-start.val,by
    have hi := i.isLt
    have hs := start.isLt
    split_ifs <;> omega⟩
  invFun i := ⟨if i.val+start.val<B then i.val+start.val else i.val+start.val-B,by
    have hi := i.isLt
    have hs := start.isLt
    split_ifs <;> omega⟩
  left_inv := by
    intro i
    apply Fin.ext
    dsimp
    have hi := i.isLt
    have hs := start.isLt
    split_ifs <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    dsimp
    have hi := i.isLt
    have hs := start.isLt
    split_ifs <;> omega

theorem cutEquiv_val {B : ℕ} (start i : Fin B) :
    (cutEquiv start i).val=(i.val+B-start.val)%B := by
  change (if i.val<start.val then i.val+B-start.val else i.val-start.val)=_
  have hi := i.isLt
  have hs := start.isLt
  by_cases h : i.val<start.val
  · rw [ite_eq_left h,Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h]
    have he : i.val+B-start.val=(i.val-start.val)+B := by omega
    rw [he]
    simp only [Nat.add_mod,Nat.mod_self,Nat.add_zero,
      Nat.mod_eq_of_lt (show i.val-start.val<B by omega)]

@[simp] theorem cutEquiv_start {B : ℕ} (start : Fin B) :
    (cutEquiv start start).val=0 := by
  simp [cutEquiv]

theorem cutEquiv_next {B : ℕ} (start i : Fin B) :
    cutEquiv start (finRotate B i)=finRotate B (cutEquiv start i) := by
  apply Fin.ext
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (cutEquiv start i)]
  change (if (finRotate B i).val<start.val
    then (finRotate B i).val+B-start.val else (finRotate B i).val-start.val)=
    ((if i.val<start.val then i.val+B-start.val else i.val-start.val)+1)%B
  simp only [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i]
  have hi := i.isLt
  have hs := start.isLt
  by_cases hnext : i.val+1<B
  · rw [Nat.mod_eq_of_lt hnext]
    by_cases hbefore : i.val<start.val
    · rw [ite_eq_left hbefore]
      by_cases hnextbefore : i.val+1<start.val
      · rw [ite_eq_left hnextbefore,Nat.mod_eq_of_lt (show i.val+B-start.val+1<B by omega)]
        omega
      · rw [ite_eq_right hnextbefore]
        have he : i.val+B-start.val+1=B := by omega
        rw [he,Nat.mod_self]
        omega
    · rw [ite_eq_right hbefore,ite_eq_right (show ¬i.val+1<start.val by omega),
        Nat.mod_eq_of_lt (show i.val-start.val+1<B by omega)]
      omega
  · have hlast : i.val+1=B := by omega
    rw [hlast,Nat.mod_self]
    by_cases hzero : start.val=0
    · simp only [hzero,Nat.not_lt_zero,ite_false,Nat.sub_zero,hlast,Nat.mod_self]
    · have hspos : 0<start.val := by omega
      have hnot : ¬i.val<start.val := by omega
      rw [ite_eq_left hspos,ite_eq_right hnot,
        Nat.mod_eq_of_lt (show i.val-start.val+1<B by omega)]
      omega

def blockValue (B k : ℕ) (start : Fin B) (reflected : Bool) (v : Fin 20) : ℕ :=
  if h : v.val<B then (cutEquiv start ⟨v.val,h⟩).val
  else if reflected then
    if v.val<B+k then B+(k-1-(v.val-B)) else v.val
  else v.val

theorem blockValue_lt (B k : ℕ) (hsize : B+k≤20) (start : Fin B)
    (reflected : Bool) (v : Fin 20) : blockValue B k start reflected v<20 := by
  unfold blockValue
  split_ifs with houter href hinner
  · have h := (cutEquiv start ⟨v.val,houter⟩).isLt
    omega
  · have hv := v.isLt
    omega
  · exact v.isLt
  · exact v.isLt

theorem blockValue_injective (B k : ℕ) (_hsize : B+k≤20) (start : Fin B)
    (reflected : Bool) : Function.Injective (blockValue B k start reflected) := by
  intro v w he
  apply Fin.ext
  by_cases hv : v.val<B
  · have hvbound := (cutEquiv start ⟨v.val,hv⟩).isLt
    by_cases hw : w.val<B
    · have hh : cutEquiv start ⟨v.val,hv⟩=cutEquiv start ⟨w.val,hw⟩ := by
        apply Fin.ext
        simpa only [blockValue,dite_eq_left hv,dite_eq_left hw] using he
      exact congrArg (fun j : Fin B => j.val) ((cutEquiv start).injective hh)
    · simp only [blockValue,dite_eq_left hv,dite_eq_right hw] at he
      split_ifs at he <;> omega
  · by_cases hw : w.val<B
    · have hwbound := (cutEquiv start ⟨w.val,hw⟩).isLt
      simp only [blockValue,dite_eq_right hv,dite_eq_left hw] at he
      split_ifs at he <;> omega
    · simp only [blockValue,dite_eq_right hv,dite_eq_right hw] at he
      cases reflected <;> simp only [Bool.false_eq_true,eq_self,ite_false,ite_true] at he
      · exact he
      · split_ifs at he <;> omega

def blockEquiv (B k : ℕ) (hsize : B+k≤20) (start : Fin B) (reflected : Bool) :
    Fin 20 ≃ Fin 20 := by
  let f : Fin 20 → Fin 20 := fun v =>
    ⟨blockValue B k start reflected v,blockValue_lt B k hsize start reflected v⟩
  have hi : Function.Injective f := by
    intro v w he
    exact blockValue_injective B k hsize start reflected (congrArg Fin.val he)
  exact Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩

@[simp] theorem blockEquiv_val (B k : ℕ) (hsize : B+k≤20)
    (start : Fin B) (reflected : Bool) (v : Fin 20) :
    (blockEquiv B k hsize start reflected v).val=blockValue B k start reflected v := rfl

theorem reverse_vertexMap (k v : ℕ) :
    vertexMap k (k-1) true v=if v<k then k-1-v else v := by
  by_cases hv : v<k
  · simp only [vertexMap,ite_eq_left hv,eq_self,ite_true]
    have he : k-1+k-v=(k-1-v)+k := by omega
    rw [he]
    simp only [Nat.add_mod,Nat.mod_self,Nat.add_zero,
      Nat.mod_eq_of_lt (show k-1-v<k by omega)]
  · simp only [vertexMap,ite_eq_right hv]

def innerMap (k : ℕ) (reflected : Bool) (v : ℕ) : ℕ :=
  if reflected then vertexMap k (k-1) true v else v

theorem blockValue_inner (B k : ℕ) (start : Fin B) (reflected : Bool)
    (v : Fin 20) (hv : B≤v.val) :
    blockValue B k start reflected v=B+innerMap k reflected (v.val-B) := by
  simp only [blockValue,dite_eq_right (show ¬v.val<B by omega),innerMap]
  cases reflected
  · simp only [Bool.false_eq_true,ite_false]
    omega
  · simp only [eq_self,ite_true,reverse_vertexMap]
    by_cases h : v.val<B+k
    · rw [ite_eq_left h,ite_eq_left (show v.val-B<k by omega)]
    · rw [ite_eq_right h,ite_eq_right (show ¬v.val-B<k by omega)]
      omega

end CycleLabels

namespace GuardedCycle
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {R : ℝ} {D : DiskCovering.N20.Lower.Classification.Data R} (E : GuardedCycle D)

/-- The same original physical sites, with the selected outer cut and the
inner orientation chosen by the actual mixed word. -/
def cycleLabels (hRU : R≤radiusUpper) (outerStart : Fin D.cycle.count)
    (reflected : Bool) : Fin D.prepared.m ≃ Fin 20 :=
  (E.ownerFirstLabels hRU).trans
    (DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.blockEquiv D.cycle.count E.k E.total_budget outerStart reflected)

def cycleOwners (_E : GuardedCycle D) (outerStart : Fin D.cycle.count) :
    Fin D.cycle.count ≃ Fin D.cycle.count := DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.cutEquiv outerStart

theorem cycleOwners_val (outerStart i : Fin D.cycle.count) :
    (E.cycleOwners outerStart i).val=(i.val+D.cycle.count-outerStart.val)%D.cycle.count :=
  DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.cutEquiv_val outerStart i

theorem cycleOwners_next (outerStart i : Fin D.cycle.count) :
    E.cycleOwners outerStart (finRotate D.cycle.count i)=
      finRotate D.cycle.count (E.cycleOwners outerStart i) :=
  DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.cutEquiv_next outerStart i

theorem cycleLabels_owner (hRU : R≤radiusUpper) (outerStart : Fin D.cycle.count)
    (reflected : Bool) (i : Fin D.cycle.count) :
    (E.cycleLabels hRU outerStart reflected (D.cycle.owner i)).val=
      (E.cycleOwners outerStart i).val := by
  change DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.blockValue D.cycle.count E.k outerStart reflected
    (E.ownerFirstLabels hRU (D.cycle.owner i))=_
  simp only [DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.blockValue,E.ownerFirstLabels_owner,dite_eq_left i.isLt]
  rfl

theorem cycleLabels_owner_mod (hRU : R≤radiusUpper) (outerStart i : Fin D.cycle.count)
    (reflected : Bool) :
    (E.cycleLabels hRU outerStart reflected (D.cycle.owner i)).val=
      (i.val+D.cycle.count-outerStart.val)%D.cycle.count := by
  rw [E.cycleLabels_owner,E.cycleOwners_val]

theorem cycleLabels_inner (hRU : R≤radiusUpper) (outerStart : Fin D.cycle.count)
    (reflected : Bool) (v : Fin D.prepared.m) (hv : v ∈ interiorSites D.prepared.center) :
    (E.cycleLabels hRU outerStart reflected v).val=
      D.cycle.count+DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.innerMap E.k reflected (E.coreLabel v) := by
  change DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.blockValue D.cycle.count E.k outerStart reflected
    (E.ownerFirstLabels hRU v)=_
  have hh := E.ownerFirstLabels_inner hRU v hv
  rw [DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.blockValue_inner _ _ _ _ _ (by omega),hh,Nat.add_sub_cancel_left]

theorem cycleLabels_boundary_iff (hRU : R≤radiusUpper) (outerStart : Fin D.cycle.count)
    (reflected : Bool) (v : Fin D.prepared.m) :
    v ∈ unitBoundaryCells D.prepared.center ↔
      (E.cycleLabels hRU outerStart reflected v).val<D.cycle.count := by
  constructor
  · intro hv
    obtain ⟨i,rfl⟩ := (D.cycle.owner_range v).1 hv
    rw [E.cycleLabels_owner]
    exact (E.cycleOwners outerStart i).isLt
  · intro hv
    by_contra hn
    rw [E.cycleLabels_inner hRU outerStart reflected v (mem_interiorSites.mpr hn)] at hv
    omega

theorem cycleLabels_cycle (hRU : R≤radiusUpper) (outerStart : Fin D.cycle.count)
    (reflected : Bool) (j : Fin E.k) :
    (E.cycleLabels hRU outerStart reflected (E.vertex j)).val=
      D.cycle.count+(if reflected then E.k-1-j.val else j.val) := by
  rw [E.cycleLabels_inner hRU outerStart reflected _ (E.vertex_inner j),E.coreLabel_cycle]
  simp only [DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.innerMap,DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.reverse_vertexMap,ite_eq_left j.isLt]

theorem cycleLabels_deep (hRU : R≤radiusUpper) (outerStart : Fin D.cycle.count)
    (reflected : Bool) (v : Fin D.prepared.m) (hv : v ∈ interiorSites D.prepared.center)
    (hoff : ∀ j : Fin E.k,E.vertex j≠v) :
    (E.cycleLabels hRU outerStart reflected v).val=D.cycle.count+E.k := by
  rw [E.cycleLabels_inner hRU outerStart reflected v hv,E.coreLabel_off_inner v hv hoff]
  simp [DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.innerMap,vertexMap]

def cycleCore (reflected : Bool) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex :=
  if reflected then mapComplex E.k (E.k-1) true (faceSet E.coreState)
  else faceSet E.coreState

theorem cycleCore_mem (hRU : R≤radiusUpper) (reflected : Bool) :
    E.cycleCore reflected ∈ cores (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).circle
      (DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).deep := by
  cases reflected
  · simpa only [cycleCore,Bool.false_eq_true,ite_false] using E.core_member hRU
  · have hs : E.k-1<(DiskCovering.N20.Lower.Classification.CoreData.actual (E.catalogueIndex hRU)).circle := by
      rw [←E.catalogue_circle hRU]
      have hk := E.k_lower
      omega
    have h := labelled_core_map_mem (E.catalogueIndex hRU) (E.core_member hRU) ⟨E.k-1,hs⟩ true
    simpa only [cycleCore,eq_self,ite_true,←E.catalogue_circle hRU] using h

theorem cycleCore_faces (reflected : Bool) :
    E.cycleCore reflected=E.filling.image
      (fun f => f.val.image (fun v => DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.innerMap E.k reflected (E.coreLabel v))) := by
  cases reflected
  · simp only [cycleCore,Bool.false_eq_true,ite_false,DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.innerMap,coreState,
      DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_faces]
  · simp only [cycleCore,eq_self,ite_true,DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels.innerMap,coreState,
      DiskCovering.N20.Lower.Classification.SupportedCycle.OrientedState.state_faces,mapComplex,Finset.image_image,Function.comp_def]

/-- Every actual III face, with its complete site set, has exactly the
transported core face set.  No extra, missing or invented face is admitted. -/
theorem cycleLabels_inner_faces (hRU : R≤radiusUpper) (outerStart : Fin D.cycle.count)
    (reflected : Bool) :
    (innerFaces D.prepared.center).image
        (fun f => f.val.image (fun v => (E.cycleLabels hRU outerStart reflected v).val))=
      shiftCore D.cycle.count (E.cycleCore reflected) := by
  rw [←E.filling_eq_innerFaces hRU,E.cycleCore_faces]
  simp only [shiftCore,Finset.image_image,Function.comp_def]
  apply Finset.image_congr
  intro f hf
  apply Finset.image_congr
  intro v hv
  exact E.cycleLabels_inner hRU outerStart reflected v
    (mem_interiorSites.mpr (E.filling_all_inner hRU hf v hv))

end GuardedCycle
end
end DiskCovering.N20.Lower.Classification.SupportedCycle
