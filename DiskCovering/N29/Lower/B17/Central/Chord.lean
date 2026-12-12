module

public import DiskCovering.N29.Lower.B18.ShortChords
public import DiskCovering.N29.Lower.B18.Ears
meta import DiskCovering.N29.Lower.B18.Ears

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Chord
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped BigOperators
def close (i j : Fin 10) := ∃ k : Fin 4,0<k.val ∧ (j=slot i k.val ∨ i=slot j k.val)
instance (i j : Fin 10) : Decidable (close i j) := by unfold close;infer_instance
theorem positions : ∀ i j : Fin 10,i=j ∨ close i j ∨ j=slot i 4 ∨ i=slot j 4 ∨ j=slot i 5 := by native_decide

open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {v o : Fin 10→Fin n} {a : Lifts 10}

theorem full (a : Lifts 10) (i : Fin 10) : span a i 10=∑ j,(a j).val := by
  fin_cases i <;> norm_num [span,Finset.sum_range_succ,Fin.sum_univ_succ,slot] <;> ring

variable (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
variable (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
variable (H : NineGeometry d v a)

include L W hu P in
private theorem positive (j : Fin 10) : 0<length (d (v j)) := by
  have mem := P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)
  have h:=shell_lower D L.covering W mem
  have small : r<2/9 := hu.trans_lt (by norm_num [Root.cap])
  linarith only [h,small]

include L W hu P H in
theorem unwrapped (i : Fin 10) (k : ℕ) (small : k≤5) (edge : v (slot i k)∈neighbors D.labels.1 (v i)) :
    |span a i k|≤2*(chordHalf:ℝ) := by
  have mem (j : Fin 10) : v j∈shell Q (positiveOwners d) D.labels.1 := P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)
  have h:=chord_angle L W hu (mem i) (mem (slot i k)) edge
  have pos:=positive L W hu P
  have bound:=span_abs a (step_limit (D:=D) L W hu P H pos) i k
  have kr : (k:ℝ)≤5 := by exact_mod_cast small
  apply unwrap _ (Geometry.Basic.VectorAngle.angle_mem_Icc _ _) h (cos_span H pos i k)
  norm_num [chordHalf] at bound ⊢
  linarith only [bound,kr,Real.pi_gt_d4]

def trace (F : FaceSet n) (v : Fin 10→Fin n) (i : Fin 10) : List Nat→Prop
  | []=>True
  | k::ks=>v (slot i k)∈neighbors F (v i) ∧ trace F v (slot i k) ks

include L W hu P H in
theorem chain_upper (i : Fin 10) (ks : List Nat) (edges : trace D.labels.1 v i ks) (small : ∀ k∈ks,k≤3) :
    span a i ks.sum≤(ks.length:ℝ)*(2*(chordHalf:ℝ)) := by
  induction ks generalizing i with
  | nil => simp [span]
  | cons k ks ih =>
    obtain ⟨first,tail⟩:=edges
    have cut:=unwrapped L W hu P H i k (by have:=small k (by simp);omega) first
    have rest:=ih (slot i k) tail (fun j mem=>small j (by simp [mem]))
    simp only [List.sum_cons,span_add,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [cut,le_abs_self (span a i k),rest]

include L W hu P H in
theorem no_winding_four (i : Fin 10) (ks : List Nat) (fullSteps : ks.sum=10) (four : ks.length=4)
    (small : ∀ k∈ks,k≤3) : ¬trace D.labels.1 v i ks := by
  intro walk
  have b:=chain_upper L W hu P H i ks walk small
  rw [fullSteps,full,H.1,four] at b
  norm_num [chordHalf] at b;linarith only [b,Real.pi_gt_three]

include L W hu P H in
theorem opposite (i : Fin 10) : v (slot i 5)∉neighbors D.labels.1 (v i) := by
  intro edge
  let j:=slot i 5
  have back : slot j 5=i := by fin_cases i <;> decide
  have rev : v (slot j 5)∈neighbors D.labels.1 (v j) := by rw [back];exact neighbor_symm edge
  have A:=unwrapped L W hu P H i 5 (by decide) edge
  have B:=unwrapped L W hu P H j 5 (by decide) rev
  have total : span a i 5+span a j 5=2*Real.pi := (span_add a i 5 5).symm.trans ((full a i).trans H.1)
  norm_num [chordHalf] at A B
  linarith only [A,B,total,le_abs_self (span a i 5),le_abs_self (span a j 5),Real.pi_gt_three]

include L W hu P H in
theorem four_six (hb : (positiveOwners d).card≤18) (i : Fin 10) : v (slot i 4)∉neighbors D.labels.1 (v i) := by
  intro edge
  let s:=slot i 4
  have pos:=positive L W hu P
  have short:=unwrapped L W hu P H i 4 (by decide) edge
  have total : span a i 4+span a s 6=2*Real.pi := (span_add a i 4 6).symm.trans ((full a i).trans H.1)
  let tag (j : Fin 6) : ↥(positiveOwners d):=⟨o (slot s j.val),P.2.2.1 _⟩
  by_cases inj : Function.Injective tag
  · let δ:=fun j : Fin 6=>(a (slot s j.val)).val
    have b:=six_face_angles D L W hu hb tag inj δ (fun j=>by
      apply (le_abs_self _).trans
      rw [lift_angle H pos]
      exact face_step D L W hu (P.2.2.1 _) (P.2.2.2 _))
    have eq : ∑ j,δ j=span a s 6 := by rw [span,←Fin.sum_univ_eq_sum_range]
    rw [eq] at b
    linarith only [short,total,b,le_abs_self (span a i 4)]
  · have coll : ∃ j k : Fin 6,tag j=tag k ∧ j≠k := by
      by_contra! h;exact inj (fun {j k} eq=>h j k eq)
    obtain ⟨j,k,eq,ne⟩:=coll
    have b : span a s 6≤122/100+4*(82/100) := by
      rcases lt_or_gt_of_ne ne with up|down
      · exact repeated_six (D:=D) L W hu P H pos s up (congrArg Subtype.val eq.symm)
      · exact repeated_six (D:=D) L W hu P H pos s down (congrArg Subtype.val eq)
    norm_num [chordHalf] at short
    linarith only [short,total,b,le_abs_self (span a i 4),Real.pi_gt_d4]

include L W hu P H in
theorem short (hb : (positiveOwners d).card≤18) {i j : Fin 10} (e : v j∈neighbors D.labels.1 (v i)) : close i j := by
  have rev:=neighbor_symm e
  rcases positions i j with eq|ok|a|b|c
  · exact (not_self D.labels.1 (v i) (by simpa only [←eq] using e)).elim
  · exact ok
  · exact (four_six L W hu P H hb i (a ▸ e)).elim
  · exact (four_six L W hu P H hb j (b ▸ rev)).elim
  · exact (opposite L W hu P H i (c ▸ e)).elim
end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Chord
