module

public import DiskCovering.N29.Lower.B17.K11.EarTopology
public import DiskCovering.N29.Lower.B17.K11.EarChart
meta import DiskCovering.N29.Lower.B17.K11.EarTopology
meta import DiskCovering.N29.Lower.B17.K11.EarChart

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.Count
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (dot length sqNorm)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain
open scoped BigOperators Classical

def row (B : Bounds) := angleRow B B18.Classification.Eighteen.Chord.q
def scalar (B : Bounds) := (row B).check B B18.Classification.Eighteen.Chord.q && decide (0<B.lo ∧ (row B).upper≤224/1000) &&
  Exact.Interval.InverseTrigUpper.asinCheck (1/B.lo) (290/1000) && Exact.Interval.InverseTrigUpper.asinCheck (1/B.lo) (465/1000-(row B).upper)
def grid (B : Bounds) : ℕ→Bool
  | 0 => scalar B
  | k+1 => grid (Geometry.Circle.HarmonicCapTree.leftHalf B) k && grid (Geometry.Circle.HarmonicCapTree.rightHalf B) k

theorem prices : grid ⟨7/2,9/2⟩ 4=true := by native_decide

def units (S : Finset Slot) (i : Slot) : ℕ :=
  if i-1∈S then 0 else if i∈S then (if i-2∈S then 580 else 465)
  else (if i-2∈S then 465 else 448)

def wordStatus (orders : Finset (Finset Slot)) : Bool :=
  decide (∀ S∈orders,(∀ i∈S,i+1∉S) → (∑ i,units S i)≤6254)

private theorem wordStatus_sound (orders : Finset (Finset Slot)) (pass : wordStatus orders=true) :
    ∀ S∈orders,(∀ i∈S,i+1∉S) → (∑ i,units S i)≤6254 := by
  unfold wordStatus at pass
  exact of_decide_eq_true pass

def words : Bool := wordStatus ((Finset.univ : Finset Slot).powersetCard 4)
theorem four_counts : words=true := by native_decide

noncomputable section
theorem prices_sound {t : ℝ} (hit : Contains ownerRange t) :
    beta B18.Classification.Eighteen.Chord.q t≤224/1000 ∧ Real.arcsin (1/t)≤290/1000 ∧
    beta B18.Classification.Eighteen.Chord.q t+Real.arcsin (1/t)≤465/1000 := by
  have cap {B : Bounds} (k : ℕ) (check : grid B k=true) (h : Contains B t) :
      beta B18.Classification.Eighteen.Chord.q t≤224/1000 ∧ Real.arcsin (1/t)≤290/1000 ∧
      beta B18.Classification.Eighteen.Chord.q t+Real.arcsin (1/t)≤465/1000 := by
    induction k generalizing B with
    | zero =>
      obtain ⟨c,mix⟩ := Bool.and_eq_true_iff.mp check
      obtain ⟨c,single⟩ := Bool.and_eq_true_iff.mp c
      obtain ⟨c,bounds⟩ := Bool.and_eq_true_iff.mp c
      obtain ⟨non,lim⟩ := of_decide_eq_true bounds
      have lo : 0<(B.lo:ℝ) := by exact_mod_cast non
      have den : 1/t≤((1/B.lo:ℚ):ℝ) := by push_cast;exact one_div_le_one_div_of_le lo h.1
      have b := (row B).sound c h
      have upper : ((row B).upper:ℝ)≤224/1000 := by
        simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 lim
      have a := Exact.Interval.InverseTrigUpper.asin_sound mix den
      have ag := Exact.Interval.InverseTrigUpper.asin_sound single den
      push_cast at a ag
      exact ⟨b.trans upper,ag,by linarith only [a,b]⟩
    | succ k ih =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp check
      rcases Geometry.Circle.HarmonicCapTree.midpoint_cases h with h|h
      · exact ih l h
      · exact ih r h
  apply cap 4 prices
  rcases hit with ⟨lo,hi⟩
  norm_num [ownerRange,DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.far,B18.Classification.Eighteen.Chord.q] at lo hi
  constructor <;> norm_num <;> linarith only [lo,hi]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

def rad (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Slot) := length (scaled d (ownerAt D hb i))
def foot (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Slot) := beta B18.Classification.Eighteen.Chord.q (rad D hb i)
def aperture (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Slot) := Real.arcsin (1/rad D hb i)

theorem skip (T : Original D Q) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Slot}
    (actual : i∈origins D hb) :
    ownerTurn D hb i+ownerTurn D hb (i+1)≤aperture D hb i+aperture D hb (i+2) := by
  let Z := fun k => scaled d (ownerAt D hb k)
  let o := ownerAt D hb
  have oi := (rim17 D hb).1
  have gen := (Finset.mem_filter.mp actual).2
  have set : triangle D hb i=({o i,o (i+1),o (i+2)}:Finset (Fin n)) := by
    simp [triangle,start,tip,nextOwner,o,show i+1+1=i+2 by abel]
  have m : ({o i,o (i+1),o (i+2)}:Finset (Fin n))∈D.labels.1 := set ▸ gen
  have neq := (by decide : ∀ i : Slot,i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) i
  obtain ⟨w,e1,e2,leg⟩ := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.circle L cap m (i:=o i) (j:=o (i+1)) (k:=o (i+2))
    (by simp) (by simp) (by simp) (oi.ne neq.1) (oi.ne neq.2.1) (oi.ne neq.2.2)
  have large (j : Slot) : 1<length (Z j) := by
    have h := T.mass.2.2.2.1 _ ((rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    change (B18.Classification.Eighteen.Chord.q:ℝ)-1≤length (Z j) at h
    norm_num [B18.Classification.Eighteen.Chord.q] at h;linarith only [h]
  have left : sqDist w (Z i)≤(1:ℝ)^2 := by simpa using leg
  have mid : sqDist w (Z (i+1))≤(1:ℝ)^2 := by simpa using e1 ▸ leg
  have right : sqDist w (Z (i+2))≤(1:ℝ)^2 := by simpa using e2 ▸ leg
  have dot (j : Slot) (v : sqDist w (Z j)≤(1:ℝ)^2) := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (by norm_num : 0≤(1:ℝ)) (large j) v
  have wp : 0<Geometry.Basic.dot w w := by simpa [Geometry.Basic.dot,sqNorm,pow_two] using Geometry.Basic.SignedAngle.norm_pos_of_dot_pos (dot i left)
  have chain := Geometry.Basic.SignedAngle.value_add_of_halfPlane (dot i left) (dot _ mid) (dot _ right)
  have center := Geometry.Basic.SignedAngle.value_add_of_halfPlane (dot i left) wp (dot _ right)
  have a := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.owner_step T L cap hb i).2.1
  have b := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.owner_step T L cap hb (i+1)).2.1
  change Geometry.Basic.SignedAngle.value (Z i) (Z (i+1))=ownerTurn D hb i at a
  change Geometry.Basic.SignedAngle.value (Z (i+1)) (Z (i+1+1))=ownerTurn D hb (i+1) at b
  rw [show i+1+1=i+2 by abel] at b
  have l := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(1:ℝ)) (large i) left
  have r := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(1:ℝ)) (large _) right
  have pl := le_abs_self (Geometry.Basic.SignedAngle.value (Z i) w)
  have pr := le_abs_self (Geometry.Basic.SignedAngle.value w (Z (i+2)))
  rw [Geometry.Basic.SignedAngle.abs_value] at pl
  rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.VectorAngle.angle_symm w _] at pr
  change _≤Real.arcsin (1/length (Z i))+Real.arcsin (1/length (Z (i+2)))
  linarith only [l,r,pl,pr,center,chain,a,b]

theorem at_most_three (T : Original D Q) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) :
    (origins D hb).card≤3 := by
  by_contra! many
  obtain ⟨S,sub,sz⟩ := Finset.exists_subset_card_eq (show 4≤(origins D hb).card by omega)
  let b := foot D hb
  let u := aperture D hb
  let δ := ownerTurn D hb
  let kept := fun i : Slot => if i-1∈S then 0 else δ i
  let carried := fun i : Slot => if i-1∈S then δ i else 0
  let out := fun i : Slot => if i-1∈S then 0 else if i∈S then u i else b i
  let normal := fun i : Slot => if i-1∉S ∧ i-2∉S then b i else 0
  let jump := fun i : Slot => if i-2∈S then u i else 0
  have separated (i : Slot) (ii : i∈S) : i+1∉S := by
    intro ne
    have yes := (Finset.mem_filter.mp (sub ne)).2
    have z := (by decide : ∀ i : Slot,i+1≠i+3 ∧ i+3≠i ∧ i+3≠i+2) i
    let o := ownerAt D hb
    have keys : triangle D hb (i+1)=({o (i+1),o (i+2),o (i+3)}:Finset (Fin n)) := by
      simp [triangle,start,tip,nextOwner,o,show i+1+1=i+2 by abel,show i+2+1=i+3 by abel]
    have tri := keys ▸ yes
    have actual : o (i+3)∈neighbors D.labels.1 (o (i+1)) :=
      adjacent_of_face tri ((rim17 D hb).1.ne z.1) (by simp) (by simp)
    rcases isolated_tip D (sub ii) _ actual with a|c
    · exact z.2.1 ((rim17 D hb).1 a)
    · exact z.2.2 (by simpa [nextOwner,tip,show i+1+1=i+2 by abel] using (rim17 D hb).1 c)
  have back (i : Slot) (h : i-1∈S) : i∉S := by simpa using separated _ h
  have before (i : Slot) (h : i-1∈S) : i-2∉S := by
    intro m
    exact separated _ m (by rwa [show i-2+1=i-1 by abel])
  have step (i : Slot) : kept i+carried (i+1)≤out i+normal (i+1)+jump (i+2) := by
    by_cases prev : i-1∈S
    · have non := back i prev
      simp [kept,carried,out,normal,jump,prev,non,show i+1-2=i-1 by abel]
    · by_cases ear : i∈S
      · simpa [kept,carried,out,normal,jump,prev,ear,show i+1-2=i-1 by abel,u,δ] using skip T L cap (sub ear)
      · have h := (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.owner_step T L cap hb i).2.2
        simpa [kept,carried,out,normal,jump,prev,ear,show i+1-2=i-1 by abel,b,foot,rad,δ,nextOwner] using h
  have shift (f : Slot→ℝ) (j : Slot) : (∑ i,f (i+j))=∑ i,f i := Equiv.sum_comp (Equiv.addRight j) f
  have combined := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset Slot)) => step i)
  simp only [Finset.sum_add_distrib,shift] at combined
  have lhs : (∑ i,kept i)+(∑ i,carried i)=∑ i,δ i := by
    rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl
    intro i _;by_cases p : i-1∈S <;> simp [kept,carried,p]
  rw [lhs,←Finset.sum_add_distrib,←Finset.sum_add_distrib] at combined
  have each (i : Slot) : out i+normal i+jump i≤(units S i:ℝ)/1000 := by
    have rng := DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.owner_range T ((rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨β,α,both⟩ := prices_sound rng
    change b i≤224/1000 at β
    change u i≤290/1000 at α
    change b i+u i≤465/1000 at both
    by_cases p : i-1∈S
    · simp [out,normal,jump,units,p,before i p]
    · by_cases q : i∈S <;> by_cases z : i-2∈S <;>
        simp [out,normal,jump,units,p,q,z] <;> linarith only [β,α,both]
  have table := wordStatus_sound ((Finset.univ : Finset Slot).powersetCard 4) four_counts
  have counted := table S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩) separated
  have bound : (∑ i,(units S i:ℝ))≤6254 := by exact_mod_cast counted
  have total := (border_turn D hb L).trans (combined.trans (Finset.sum_le_sum (fun i _ => each i)))
  rw [←Finset.sum_div] at total
  linarith only [total,bound,Real.pi_gt_d2]

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear.Count
