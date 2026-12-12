module

public import DiskCovering.N29.Lower.B18.MixedCircle
meta import DiskCovering.N29.Lower.B18.MixedCircle

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
open DiskCovering.N29.Lower.Classification (CappedMinimum positiveOwners)
open Geometry.Basic (dot dot_self length length_sq)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical
noncomputable section

abbrev Size (B : Finset (Fin 9)) := (live B).card
def start (B : Finset (Fin 9)) : Fin (Size B)→Fin 9 := (live B).orderEmbOfFin rfl
def finish (B : Finset (Fin 9)) (i : Fin (Size B)) := if start B i∈B then finRotate 9 (start B i) else start B i
def mode (B : Finset (Fin 9)) (i : Fin (Size B)) : Bool := decide (start B i∈B)
def maxHalf (b : Bool) : ℚ := if b then 6063/10000 else 4096/10000
def gap {m : ℕ} (z : Fin m→Point) (i : Fin m) := Geometry.Basic.SignedAngle.value (z i) (z (finRotate m i))
def grouped (B : Finset (Fin 9)) (y w : Fin 9→Point) (i : Fin (Size B)) := endpoints B y w (start B i)

theorem numbering : ∀ B : Finset (Fin 9),(∀ i∈B,slot i 1∉B) →
    (Finset.univ.image (finish B)=Bᶜ) ∧ Function.Injective (finish B) ∧
    (∀ i,finRotate 9 (finish B i)=start B (finRotate (Size B) i)) ∧
    (∀ i,doubled B (start B i)=mode B i ∧ doubled B (finish B i)=mode B i) ∧
    (∀ i∈B,doubled B i=true ∧ doubled B (finRotate 9 i)=true) := by native_decide

theorem size_eq (B : Finset (Fin 9)) (sep : ∀ i∈B,slot i 1∉B) : Size B+B.card=9 := (finite_pairs B sep).1

theorem start_injective (B : Finset (Fin 9)) : Function.Injective (start B) := ((live B).orderEmbOfFin rfl).injective
theorem start_mem (B : Finset (Fin 9)) (i : Fin (Size B)) : start B i∈live B := Finset.orderEmbOfFin_mem _ _ _

theorem closed {n : ℕ} (d : Fin n→Point) (o : Fin 9→Fin n) (w : Fin 9→Point)
    (sep : ∀ i∈duplicates o,slot i 1∉duplicates o)
    (pos : ∀ i,0<length (endpoints (duplicates o) (d ∘ o) w i))
    (wind : (∑ i,turn (endpoints (duplicates o) (d ∘ o) w) i)=2*Real.pi)
    (lim : ∀ i,|turn (endpoints (duplicates o) (d ∘ o) w) i|≤
      half (doubled (duplicates o) i) (radial (d (o i)))+
      half (doubled (duplicates o) (finRotate 9 i)) (radial (d (o (finRotate 9 i))))) :
    let B := duplicates o
    let c := grouped B (d ∘ o) w
    (∑ i,gap c i)=2*Real.pi ∧ ∀ i,|gap c i|≤half (mode B i) (radial (d (o (start B i))))+
      half (mode B (finRotate (Size B) i)) (radial (d (o (start B (finRotate (Size B) i))))) := by
  intro B c
  let z := endpoints B (d ∘ o) w
  obtain ⟨image,inj,next,m,db⟩ := numbering B sep
  have equal (i : Fin 9) (h : i∈B) : o i=o (finRotate 9 i) := (Finset.mem_filter.mp h).2
  have collapse (i : Fin 9) (h : i∈B) : z (finRotate 9 i)=z i := by
    simp only [z,endpoints,(db i h).1,(db i h).2,ite_true,Function.comp_apply,equal i h]
  have endSite (i : Fin (Size B)) : o (finish B i)=o (start B i) := by
    by_cases h : start B i∈B
    · simpa [finish,h] using (equal _ h).symm
    · simp [finish,h]
  have endpoint (i : Fin (Size B)) : z (finish B i)=c i := by
    by_cases h : start B i∈B
    · simpa [finish,h,c,grouped] using collapse _ h
    · simp [finish,h,c,grouped,z]
  have angle (i : Fin (Size B)) : gap c i=turn z (finish B i) := by
    change Geometry.Basic.SignedAngle.value (c i) (c (finRotate (Size B) i))=Geometry.Basic.SignedAngle.value (z (finish B i)) (z (finRotate 9 (finish B i)))
    rw [next,endpoint]; rfl
  have zero (i : Fin 9) (h : i∈B) : turn z i=0 := by
    rw [turn,collapse i h]
    have zz : 0<dot (z i) (z i) := by rw [dot_self,←length_sq]; exact sq_pos_of_pos (pos i)
    linarith only [Geometry.Basic.SignedAngle.value_antisymm_of_halfPlane zz zz]
  constructor
  · have all : (∑ i∈Bᶜ,turn z i)=∑ i,turn z i := by
      have s := Finset.sum_add_sum_compl B (fun i => turn z i)
      have none : (∑ i∈B,turn z i)=0 := Finset.sum_eq_zero zero
      simpa only [none,zero_add] using s
    simp_rw [angle]
    rw [←Finset.sum_image inj.injOn,image,all,wind]
  · intro i
    rw [angle]
    have h := lim (finish B i)
    change |turn z (finish B i)| ≤
      half (doubled B (finish B i)) (radial (d (o (finish B i)))) +
      half (doubled B (finRotate 9 (finish B i))) (radial (d (o (finRotate 9 (finish B i))))) at h
    rw [next,(m i).2,(m (finRotate (Size B) i)).1,endSite] at h
    exact h

theorem window {v : ℝ} (h : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤v) (b : Bool) : half b v≤(maxHalf b:ℝ) := by
  cases b
  · have t := Exact.Interval.InverseTrigUpper.asin_sound DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.fixed_angles.1 (x:=1/(v-1)) (by
      push_cast; exact one_div_le_one_div_of_le (by norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q]) (by linarith))
    norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.stepHalf] at t
    dsimp [half,step,maxHalf]; norm_num; linarith only [t]
  · have t := Exact.Interval.InverseTrigUpper.asin_sound DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.fixed_angles.2.2 (x:=2/v) (by
      push_cast; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q]) h)
    norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.repeatHalf] at t
    dsimp [half,maxHalf]; norm_num; linarith only [t]

theorem demand {n : ℕ} {d : Fin n→Point} {r : ℝ} (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=18) (o : Fin 9→Fin n) (H : Members o)
    (owner : ∀ i,o i∈positiveOwners d) :
    let B := duplicates o
    Real.pi-((18-Size B:ℕ):ℝ)*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o (start B i)))) := by
  intro B
  let f := o ∘ start B
  have inj : Function.Injective f := fun i j h => start_injective B (H.2.2.1 (start_mem B i) (start_mem B j) h)
  let A := Finset.univ.image f
  have sub : A⊆positiveOwners d := by rintro i hi; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi; exact owner _
  have size : A.card=Size B := by simp [A,Finset.card_image_of_injective _ inj]
  have bound := group_demand L hu hb A sub
  rw [size,Finset.sum_image inj.injOn] at bound
  exact bound

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
