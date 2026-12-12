module

public import DiskCovering.N26.Lower.B16.K9.SpokeRoles
public import DiskCovering.Geometry.Basic.SignedAngle
meta import DiskCovering.N26.Lower.B16.K9.SpokeRoles

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.PocketTurns
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (dot length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Uniform.Residual.B16Uniform.Census DiskCovering.N26.Lower.Classification Classification.ActualCentral
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators

def walk (i : Shell) (n : Nat) : Shell := (finRotate 9)^[n] i

theorem walk_add (i : Shell) (k n : Nat) : walk (walk i k) n=walk i (k+n) := by
  rw [Nat.add_comm k n]
  exact (Function.iterate_add_apply (finRotate 9) n k i).symm

def index3 : Vector (Vector (Vector (Option Face) 9) 9) 9 :=
  Vector.ofFn fun i : Shell => Vector.ofFn fun j : Shell => Vector.ofFn fun k : Shell =>
    (List.finRange 120).find? fun f => decide (triple f={shellLabel i,shellLabel j,shellLabel k})

def present (c : Nat) (i j k : Shell) :=
  ((((index3.get i).get j).get k).any (fun f => c.testBit f.val))

def gap (m : Fin 512) (i : Shell) (n : Nat) : Bool :=
  decide (2≤n ∧ n<9) && m.val.testBit i.val && m.val.testBit (walk i n).val &&
  (List.range (n-1)).all (fun k => !m.val.testBit (walk i (k+1)).val)

/-- A finite dissection of the directed arc into actual all-shell triangles.
Every split retains the orientation of its two subarcs. -/
def cut (c : Nat) : Nat → Shell → Nat → Bool
  | 0,_,n => n==1
  | fuel+1,i,n => (n==1) || (List.range (n-1)).any (fun k =>
      let a := k+1
      present c i (walk i a) (walk i n) &&
        cut c fuel i a && cut c fuel (walk i a) (n-a))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem decompositions : (List.finRange 512).all (fun m =>
    (cores m).all (fun c => (List.finRange 9).all (fun i => (List.finRange 9).all (fun n =>
      !gap m i n.val || cut c 9 i n.val))))=true := by native_decide

private theorem present_edge {c : Nat} {i j k : Shell} (tri : present c i j k=true) :
    shellEdge c i k=true := by
  unfold present at tri
  cases idx : (((index3.get i).get j).get k) with
  | none => simp [idx] at tri
  | some f =>
    have bit : c.testBit f.val=true := by simpa only [idx,Option.any_some] using tri
    simp only [index3,DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn] at idx
    have ids : triple f={shellLabel i,shellLabel j,shellLabel k} :=
      of_decide_eq_true (List.find?_some (p := fun g : Face => decide (triple g={shellLabel i,shellLabel j,shellLabel k})) idx)
    exact List.any_eq_true.mpr ⟨f,List.mem_finRange _,Bool.and_eq_true_iff.mpr
      ⟨bit,decide_eq_true (by simp [ids])⟩⟩

theorem gap_edge {m : Fin 512} {c : Nat} (mem : c∈cores m) {i n : Shell}
    (actual : gap m i n.val=true) : shellEdge c i (walk i n.val)=true := by
  have v := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp decompositions m (List.mem_finRange _)) c mem) i (List.mem_finRange _)) n (List.mem_finRange _)
  have h : cut c 9 i n.val=true := by simpa only [actual,Bool.not_true,Bool.false_or] using v
  have bounds : 2≤n.val ∧ n.val<9 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp actual).1).1).1
  rcases Bool.or_eq_true_iff.mp h with unit|long
  · have := beq_iff_eq.mp unit
    omega
  · obtain ⟨k,_,yes⟩ := List.any_eq_true.mp long
    exact present_edge (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).1

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
variable (A : Frame D.center D.rho D.boundary) (s9 : A.rim.size=9)

def site (i : Shell) := D.center (physicalSite A s9 i)
def turn (i j : Shell) := DiskCovering.Geometry.Basic.SignedAngle.turn (site A s9 i) (site A s9 j)

def along (i : Shell) (n : Nat) :=
  ∑ k∈Finset.range n,turn A s9 (walk i k) (walk i (k+1))

theorem along_add (i : Shell) (a b : Nat) :
    along A s9 i (a+b)=along A s9 i a+along A s9 (walk i a) b := by
  simp only [along,Finset.sum_range_add,walk_add,Nat.add_assoc]

private theorem split_chord (cap : R≤workingUpper) {i j k : Shell}
    (yes : present (code (actualFaces A s9)) i j k=true) :
    turn A s9 i j+turn A s9 j k=turn A s9 i k := by
  unfold present at yes
  cases idx : (((index3.get i).get j).get k) with
  | none => simp [idx] at yes
  | some f =>
    have bit : (code (actualFaces A s9)).testBit f.val=true := by simpa only [idx,Option.any_some] using yes
    simp only [index3,DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn] at idx
    have ids : triple f={shellLabel i,shellLabel j,shellLabel k} :=
      of_decide_eq_true (List.find?_some (p := fun g : Face => decide (triple g={shellLabel i,shellLabel j,shellLabel k})) idx)
    have used := (Finset.mem_filter.mp ((bit_faces _ _).mp bit)).2
    let F : D.Face := ⟨(triple f).image (label A s9),(Finset.mem_filter.mp used).1⟩
    have far (q : Shell) : D.rho<length (site A s9 q) := by
      have lower := shell_far D.covering (Finset.mem_inter.mp (A.rim.vertex_mem (Fin.cast s9.symm q))).2
      have upper := D.rho_lt.trans_le cap
      change D.rho<length (D.center (A.rim.vertex (Fin.cast s9.symm q)))
      norm_num only [workingUpper] at upper
      linarith
    have dotAt (q : Shell) (hq : shellLabel q∈triple f) : 0<dot F.witness (site A s9 q) := by
      have inFace : physicalSite A s9 q∈F.val := by
        change physicalSite A s9 q∈(triple f).image (label A s9)
        rw [← show label A s9 (shellLabel q)=physicalSite A s9 q from at_shell A s9 q]
        exact Finset.mem_image_of_mem _ hq
      exact DiskCovering.Geometry.Basic.SignedAngle.dot_pos_of_common_disk D.radius_nonneg (far q) (D.witness_rods F inFace)
    exact DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane (dotAt i (by simp [ids])) (dotAt j (by simp [ids])) (dotAt k (by simp [ids]))

theorem cut_sound (cap : R≤workingUpper) (fuel : Nat) (i : Shell) (n : Nat)
    (hc : cut (code (actualFaces A s9)) fuel i n=true) : along A s9 i n=turn A s9 i (walk i n) := by
  induction fuel generalizing i n with
  | zero =>
    have one : n=1 := by simpa [cut] using hc
    subst n
    simp [along,walk]
  | succ d ih =>
    rcases Bool.or_eq_true_iff.mp hc with one|many
    · have one' : n=1 := beq_iff_eq.mp one
      subst n
      simp [along,walk]
    · obtain ⟨k,hk,yes⟩ := List.any_eq_true.mp many
      have hk' := List.mem_range.mp hk
      obtain ⟨first,right⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨tri,left⟩ := Bool.and_eq_true_iff.mp first
      have eq : (k+1)+(n-(k+1))=n := by omega
      have combined := along_add A s9 i (k+1) (n-(k+1))
      rw [eq,ih _ _ left,ih _ _ right,walk_add,eq] at combined
      exact combined.trans (split_chord A s9 cap tri)

/-- The original signed shell path over two consecutive deep spokes has the
same real lift as its directed chord, for every central filling of the cover. -/
theorem actual_turn (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10)
    (cap : R≤workingUpper) (i n : Shell) (h : gap (neighborMask (actualFaces A s9)) i n.val=true) :
    along A s9 i n.val=turn A s9 i (walk i n.val) := by
  have ks := List.all_eq_true.mp decompositions (neighborMask (actualFaces A s9)) (List.mem_finRange _)
  have codes := List.all_eq_true.mp ks _ (classified A s9 hm hb ten).1
  have row := List.all_eq_true.mp codes i (List.mem_finRange _)
  have p := List.all_eq_true.mp row n (List.mem_finRange _)
  exact cut_sound A s9 cap 9 i n.val (by simpa only [h,Bool.not_true,Bool.false_or] using p)

end
end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.PocketTurns
