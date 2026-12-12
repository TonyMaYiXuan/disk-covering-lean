module

public import DiskCovering.N27.Lower.B14.RingArea.AnchorLower
meta import DiskCovering.N27.Lower.B14.RingArea.AnchorLower
public import DiskCovering.N27.Lower.Classification.Bundle06
meta import DiskCovering.N27.Lower.Classification.Bundle06
public import DiskCovering.N27.Lower.B14.RingArea.Bundle01
meta import DiskCovering.N27.Lower.B14.RingArea.Bundle01
public import DiskCovering.N27.Lower.Classification.SupportWordEncoding
meta import DiskCovering.N27.Lower.Classification.SupportWordEncoding

@[expose] public section

namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.N27.Lower.Classification.Area14 (edgeArea faceCap shell_area_nonneg shell_area_upper)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.Geometry.Circle (mirror)

open Area.B14Part DiskCovering.N27.Lower.B14.Area K9.Classification.NineShellLabels DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators

def oi (n : Nat) : Fin 14 := ⟨n%14,Nat.mod_lt _ (by decide)⟩

def ownerSlot (base : Fin 14) (r : Bool) (i : Nat) : Nat :=
  (DiskCovering.N27.Lower.Classification.SupportWordEncoding.ownerMap base r (oi i)).val

def anchorSlot (base : Fin 14) (r : Bool) (i : Nat) : Nat :=
  ownerSlot base r (if r then i+1 else i)

def anchorFrame (base : Fin 14) (r : Bool) : Pullback :=
  ⟨r,((List.range 14).map (anchorSlot base r)).toArray⟩

private theorem check_frame : ∀ base : Fin 14, ∀ r : Bool,
    ((cycleEdges 14 0).map (anchorFrame base r).oriented).Perm (cycleEdges 14 0) ∧
    ∀ i : Fin 14, (anchorFrame base r).label i.val = anchorSlot base r i.val ∧
      ((ownerSlot base r i.val = anchorSlot base r i.val ∧
        ownerSlot base r ((i.val+1)%14) = (anchorSlot base r i.val+1)%14) ∨
       (ownerSlot base r ((i.val+1)%14) = anchorSlot base r i.val ∧
        ownerSlot base r i.val = (anchorSlot base r i.val+1)%14)) := by native_decide

theorem mirror_unit (r : Bool) (p : Point) : sqNorm (mirror r p) = sqNorm p := by
  cases r <;> simp [mirror,sqNorm]

theorem mirror_distance (r : Bool) (p q : Point) :
    sqDist (mirror r p) (mirror r q) = sqDist p q := by
  cases r
  · rfl
  · dsimp [mirror, sqDist]
    ring

theorem mirror_cross (r : Bool) (p q : Point) :
    cross (mirror r p) (mirror r q) = if r then -cross p q else cross p q := by
  cases r
  · rfl
  · dsimp [mirror, cross]
    ring

noncomputable section

private theorem sum_range (n : Nat) (g : Nat → ℝ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n,g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem polygon_sum (n a : Nat) (z : Nat → Point) :
    polygon n a z = (∑ i : Fin n, cross (z (a+i.val)) (z (a+(i.val+1)%n)))/2 := by
  unfold polygon cycleEdges
  simp only [List.map_map,Function.comp_def]
  rw [sum_range]
  exact congrArg (fun value : ℝ => value / 2)
    (Fin.sum_univ_eq_sum_range (fun i : Nat => cross (z (a+i)) (z (a+(i+1)%n))) n).symm

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

def shellId {C : ActualCompetitor R} (D : Data C.centers C.block) (j : Nat) : Fin D.size :=
  ⟨j%D.size,Nat.mod_lt _ (by have := D.size_ge_three; omega)⟩

theorem shell_id_val (j : Fin D.size) : shellId D j.val = j :=
  Fin.ext (Nat.mod_eq_of_lt j.isLt)

theorem shell_id_next (j : Fin D.size) :
    shellId D ((j.val+1)%D.size) = finRotate D.size j := by
  apply Fin.ext
  change (j.val + 1) % D.size % D.size = (finRotate D.size j).val
  rw [Nat.mod_mod, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]

def original (hB : C.owners.card = 14) (i : Nat) : Point :=
  if i < 14 then actualAnchor C hB (oi i)
  else if i < 28 then C.centers (C.ownerCycle.owner (ownerIndex C hB (oi (i-14))))
  else C.centers (D.vertex (shellId D (i-28)))

def coordinate (hB : C.owners.card = 14) (base : Fin 14) (rev : Bool) (i : Nat) : Point :=
  mirror rev (original C D hB (if i < 14 then anchorSlot base rev i
    else if i < 28 then 14+ownerSlot base rev (i-14) else i))

theorem original_anchor (hB : C.owners.card = 14) (i : Fin 14) :
    original C D hB i.val = actualAnchor C hB i := by
  have he : oi i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp [original,i.isLt,he]

theorem coordinate_anchor (hB : C.owners.card = 14) (base : Fin 14) (rev : Bool) (i : Fin 14) :
    coordinate C D hB base rev i.val =
      (anchorFrame base rev).place (original C D hB) i.val := by
  simp only [coordinate,ite_eq_left i.isLt,Pullback.place,((check_frame base rev).2 i).1,
    show (anchorFrame base rev).reverse = rev from rfl]

theorem actual_lower (hB : C.owners.card = 14) (base : Fin 14) (rev : Bool) :
    (lowerQ : ℝ) ≤ polygon 14 0 (coordinate C D hB base rev) := by
  have h₁ : polygon 14 0 (coordinate C D hB base rev) =
      polygon 14 0 ((anchorFrame base rev).place (original C D hB)) := by
    apply polygon_congr
    intro i hi
    simpa only [Nat.zero_add] using coordinate_anchor C D hB base rev ⟨i,hi⟩
  rw [h₁,(anchorFrame base rev).area _ (check_frame base rev).1,polygon_sum]
  have terms (i : Fin 14) :
      cross (original C D hB (0+i.val)) (original C D hB (0+(i.val+1)%14)) =
        cross (actualAnchor C hB i) (actualAnchor C hB (ownerNext i)) := by
    simp only [Nat.zero_add]
    change cross (original C D hB i.val) (original C D hB (ownerNext i).val) = _
    exact congrArg₂ cross (original_anchor C D hB i) (original_anchor C D hB (ownerNext i))
  simp only [terms]
  have h := (anchor_area_lower C hB).le
  unfold Energy.Analytic.CircleAnchorArea.area at h
  norm_num [lowerQ] at h ⊢
  linarith only [h]

theorem coordinate_shell (hB : C.owners.card = 14) (base : Fin 14) (rev : Bool) (j : Nat) :
    coordinate C D hB base rev (28+j) = mirror rev (C.centers (D.vertex (shellId D j))) := by
  simp [coordinate,original,show ¬28+j<14 by omega,show ¬28+j<28 by omega]

theorem actual_shell (hB : C.owners.card = 14) (base : Fin 14) (rev : Bool) :
    polygon D.size 28 (coordinate C D hB base rev) ≤
      (↑(24-D.size) : ℝ)*(triangleQ : ℝ)*C.coveringRadius^2 := by
  rw [polygon_sum]
  simp only [coordinate_shell,shell_id_val,shell_id_next,mirror_cross]
  have he : (∑ i : Fin D.size, edgeArea C (D.vertex i,D.vertex (finRotate D.size i))) =
      (∑ i : Fin D.size, cross (C.centers (D.vertex i))
        (C.centers (D.vertex (finRotate D.size i)))) / 2 := by
    simp only [edgeArea,←Finset.sum_div]
  have upper := shell_area_upper C hB D
  have lower := shell_area_nonneg C D
  rw [he] at upper lower
  have hcap : (triangleQ : ℝ) = faceCap := by norm_num [triangleQ,faceCap]
  rw [hcap,mul_assoc]
  cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,Finset.sum_neg_distrib] <;> linarith

theorem coordinate_owner (hB : C.owners.card = 14) (base : Fin 14) (rev : Bool)
    (u : Nat) (hu : u<14) :
      coordinate C D hB base rev (14+u) =
        mirror rev (C.centers (C.ownerCycle.owner (ownerIndex C hB (oi (ownerSlot base rev u))))) := by
  have ht : ownerSlot base rev u < 14 := (DiskCovering.N27.Lower.Classification.SupportWordEncoding.ownerMap _ _ _).isLt
  simp [coordinate,original,show ¬14+u<14 by omega,show 14+u<28 by omega,
      show ¬14+ownerSlot base rev u<14 by omega,show 14+ownerSlot base rev u<28 by omega]

theorem arm_bounds (hB : C.owners.card = 14) (base : Fin 14) (rev : Bool)
    (i : Fin 14) : sqNorm (coordinate C D hB base rev i.val) = 1 ∧
      ∀ e ∈ anchors i.val, sqDist (coordinate C D hB base rev e.1)
        (coordinate C D hB base rev e.2) ≤ C.coveringRadius^2 := by
  let a : Fin 14 := oi (anchorSlot base rev i.val)
  have ha : anchorSlot base rev i.val < 14 := (DiskCovering.N27.Lower.Classification.SupportWordEncoding.ownerMap _ _ _).isLt
  have ha' : a.val = anchorSlot base rev i.val := Nat.mod_eq_of_lt ha
  have anchorCoord : coordinate C D hB base rev i.val = mirror rev (actualAnchor C hB a) := by
    simp only [coordinate,ite_eq_left i.isLt,original,ite_eq_left ha,a]
  have hstep := K9.Classification.NineShellLabels.anchor_rods C hB a
  have hn : (a+1).val = (anchorSlot base rev i.val+1)%14 := by simp [Fin.val_add,ha']
  have id₀ : oi (anchorSlot base rev i.val) = a := rfl
  have id₁ : oi ((anchorSlot base rev i.val+1)%14) = a+1 := by
    apply Fin.ext
    simp [oi,hn]
  constructor
  · rw [anchorCoord,mirror_unit]
    exact actualAnchor_unit C hB a
  · intro e he
    simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    all_goals
      simp only [anchorCoord,coordinate_owner C D hB base rev _ (show i.val<14 from i.isLt),
        coordinate_owner C D hB base rev _ (Nat.mod_lt _ (by decide : 0 < 14)),mirror_distance]
      rcases ((check_frame base rev).2 i).2 with h|h
      all_goals first | simpa only [h.1,h.2,id₀,id₁,actualAnchor] using hstep.1 |
                        simpa only [h.1,h.2,id₀,id₁,actualAnchor] using hstep.2

end
end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
