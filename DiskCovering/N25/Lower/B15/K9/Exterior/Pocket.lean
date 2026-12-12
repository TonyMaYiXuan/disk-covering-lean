module

public import DiskCovering.N25.Lower.B15.K9.Exterior.RimTurns

@[expose] public section

/-! Fold any triangulated pocket of genuine central shell faces. An empty
pocket of four or more edges replaces at least ten original halfsteps by
one witness-to-witness turn on the same cycle. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Pocket

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns
open scoped BigOperators

def atStep (s : Fin 9) (r : Nat) : Fin 9 := ⟨(s.val+r)%9,by omega⟩

theorem next_step (s : Fin 9) (r : Nat) : nextShell (atStep s r)=atStep s (r+1) := by
  apply Fin.ext
  change ((s.val+r)%9+1)%9=(s.val+(r+1))%9
  omega

theorem next_last (s : Fin 9) : nextShell (atStep s 8)=atStep s 0 := by
  apply Fin.ext
  change ((s.val+8)%9+1)%9=(s.val+0)%9
  omega

def triangle (s : Fin 9) (i j k : Nat) : Finset Nat :=
  {(atStep s i).val,(atStep s j).val,(atStep s k).val}

def folds (F : Finset (Finset Nat)) (s : Fin 9) (lo hi : Nat) : Nat → Bool
  | 0 => decide (hi=lo+1)
  | t+1 => decide (hi=lo+1) || (List.range hi).any fun m =>
      decide (lo<m ∧ triangle s lo m hi∈F) &&
        folds F s lo m t && folds F s m hi t

def long (F : Finset (Finset Nat)) : Bool :=
  (List.finRange 9).any fun s => [4,5,6,7].any fun k => folds F s 0 k 6

noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock) (P : Core.NineCore.Actual.Parameters C)

def «prefix» (s : Fin 9) (k : Nat) : ℝ :=
  ∑ j∈Finset.range k,(x C D P (atStep s j)+y C D P (atStep s j))

theorem prefix_step (s : Fin 9) (k : Nat) :
    «prefix» C D P s (k+1)-«prefix» C D P s k=side C D P (atStep s k) (atStep s (k+1)) := by
  rw [«prefix»,Finset.sum_range_succ,←next_step]
  change «prefix» C D P s k+(x C D P _+y C D P _)-«prefix» C D P s k=_
  rw [add_sub_cancel_left,edge_sum]

theorem prefix_full (s : Fin 9) : «prefix» C D P s 9=1 := by
  let m := fun i : Fin 9 => atStep s i.val
  have inj : Function.Injective m := by
    intro i j h
    have hv := congrArg Fin.val h
    change (s.val+i.val)%9=(s.val+j.val)%9 at hv
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  let e := Equiv.ofBijective m ⟨inj,Finite.surjective_of_injective inj⟩
  calc
    _ = ∑ i : Fin 9,(x C D P (e i)+y C D P (e i)) :=
      (Fin.sum_univ_eq_sum_range (fun k => x C D P (atStep s k)+y C D P (atStep s k)) 9).symm
    _ = ∑ i : Fin 9,(x C D P i+y C D P i) := Equiv.sum_comp e (fun i => x C D P i+y C D P i)
    _ = 1 := winding C D P

theorem triangulated (s : Fin 9) (t : Nat) (i j : Nat)
    (h : folds (Core.NineCore.Actual.actualFaces C D P) s i j t=true) :
    «prefix» C D P s j-«prefix» C D P s i=side C D P (atStep s i) (atStep s j) := by
  induction t generalizing i j with
  | zero =>
    have hj : j=i+1 := of_decide_eq_true h
    rw [hj]
    exact prefix_step C D P s i
  | succ t ih =>
    rcases Bool.or_eq_true_iff.mp h with single|many
    · rw [of_decide_eq_true single]
      exact prefix_step C D P s i
    · obtain ⟨k,_,piece⟩ := List.any_eq_true.mp many
      obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp piece
      obtain ⟨mem,left⟩ := Bool.and_eq_true_iff.mp first
      have face := (of_decide_eq_true mem).2
      have add := face_side C D P face (i:=atStep s i) (j:=atStep s k) (k:=atStep s j)
        (by simp [triangle]) (by simp [triangle]) (by simp [triangle])
      linarith only [ih i k left,ih k j second,add]

theorem closing_edge {s : Fin 9} {k : Nat} (low : 2≤k) (high : k≤7)
    (h : folds (Core.NineCore.Actual.actualFaces C D P) s 0 k 6=true) :
    VoronoiAdjacent C.center (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P (atStep s 0)) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P (atStep s k)) := by
  have one : ¬k=0+1 := by omega
  change (decide (k=0+1) || (List.range k).any _)=true at h
  simp only [one,decide_false,Bool.false_or] at h
  obtain ⟨m,_,piece⟩ := List.any_eq_true.mp h
  have hf := (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp piece).1).1).2
  have neq : Core.NineCore.shellVertex (atStep s 0)≠Core.NineCore.shellVertex (atStep s k) := by
    intro eqn
    have hv := congrArg Fin.val eqn
    change (s.val+0)%9=(s.val+k)%9 at hv
    omega
  have e := Core.NineCore.Actual.actual_face_adjacency C D P hf (Core.NineCore.shellVertex (atStep s 0))
    (Core.NineCore.shellVertex (atStep s k)) (by simp [triangle,Core.NineCore.shellVertex])
    (by simp [triangle,Core.NineCore.shellVertex]) neq
  change VoronoiAdjacent C.center (Core.NineCore.Actual.label C D P (Core.NineCore.shellVertex (atStep s 0)))
    (Core.NineCore.Actual.label C D P (Core.NineCore.shellVertex (atStep s k))) at e
  rw [Core.NineCore.Actual.label_shell,Core.NineCore.Actual.label_shell] at e
  exact e

theorem short_pockets : long (Core.NineCore.Actual.actualFaces C D P)=false := by
  cases h : long (Core.NineCore.Actual.actualFaces C D P)
  · rfl
  · obtain ⟨s,_,hh⟩ := List.any_eq_true.mp h
    obtain ⟨k,mem,hk⟩ := List.any_eq_true.mp hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have low : 4≤k := by omega
    have high : k≤7 := by omega
    have eg := closing_edge C D P (by omega) high hk
    have e : VoronoiAdjacent C.center (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P (nextShell (atStep s 8)))
        (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P (atStep s k)) := by
      rwa [next_last]
    have cut := chord_upper C D P e
    rw [next_last,←triangulated C D P s 6 0 k hk] at cut
    have total := prefix_full C D P s
    let a := fun j : Nat => x C D P (atStep s j)
    let b := fun j : Nat => y C D P (atStep s j)
    have cap (j : Nat) : a j≤19/250 ∧ b j≤19/250 := upper_half C D P _
    change (∑ j∈Finset.range 9,(a j+b j))=1 at total
    change b 8 + ((∑ j∈Finset.range k,(a j+b j))-(∑ j∈Finset.range 0,(a j+b j)))+a k≤_ at cut
    rcases mem with rfl|rfl|rfl|rfl <;>
      norm_num [Finset.sum_range_succ] at total cut <;>
      linarith only [total,cut,(cap 4).2,(cap 5).1,(cap 5).2,(cap 6).1,(cap 6).2,
        (cap 7).1,(cap 7).2,(cap 8).1]

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Pocket
