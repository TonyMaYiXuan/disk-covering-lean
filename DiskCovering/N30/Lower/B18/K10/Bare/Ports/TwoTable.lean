module

public import DiskCovering.N30.Lower.B18.K10.Bare.Equal.Words
public import DiskCovering.N30.Lower.B18.K10.Bare.Bill
meta import DiskCovering.N30.Lower.B18.K10.Bare.Equal.Words
meta import DiskCovering.N30.Lower.B18.K10.Bare.Bill

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBareTwoPorts
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open scoped BigOperators Fin.NatCast

def bound (p : Nat) : Nat := if p = 4 then 5910 else 10800
def marks (w : List Nat) : List (Option (Nat × Nat)) := none :: (List.finRange 10).flatMap fun i =>
  (List.range (w.getD i.val 0 - 1)).map fun j => some (i.val, j)

def form (p : Nat) (s : Fin 10) (w : List Nat) :=
  decide (w.getD s.val 0 = 0 ∧ w.getD (s + (p : Fin 10)).val 0 = 0 ∧
    ∀ i : Fin 10, i ≠ s → i ≠ s + (p : Fin 10) → 0 < w.getD i.val 0)

def paid (s : Fin 10) (p : Nat) (w : List Nat) :=
  !form p s w || (marks w).all fun t =>
    let r : Fans.B18Actual.FanChart.Ring := ⟨w, t⟩
    decide (bound p ≤ Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word r)) ||
      DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePorts.detects s p r

def explorePruned (p : Nat) (s : Fin 10) (accept : List Nat → Bool) :
    Nat → Nat → List Nat → Bool
  | 0, k, pref => if k = 0 then accept pref else true
  | n + 1, k, pref =>
    let idx := pref.length
    if idx == s.val || idx == (s + (p : Fin 10)).val then
      if k > 3 * n then true else explorePruned p s accept n k (pref ++ [0])
    else
      if k > 3 * (n + 1) then true else
        [1, 2, 3].all fun j =>
          if j ≤ k then explorePruned p s accept n (k - j) (pref ++ [j]) else true

private theorem sum_bound (w : List Nat) (cap : ∀ d ∈ w, d ≤ 3) : w.sum ≤ 3 * w.length := by
  induction w with
  | nil => simp
  | cons j tail ih =>
    have hj := cap j (by simp)
    have ht := ih fun d hd => cap d (List.mem_cons_of_mem _ hd)
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem getD_append_self (pref rest : List Nat) :
    (pref ++ rest).getD pref.length 0 = rest.getD 0 0 := by
  cases rest with
  | nil => simp
  | cons j tl => simp [List.getD_eq_getElem?_getD]

theorem coversPruned (p : Nat) (s : Fin 10) (accept : List Nat → Bool) (pref rest : List Nat)
    (hlen : pref.length + rest.length = 10) (hsmall : ∀ d ∈ rest, d ≤ 3)
    (hform : form p s (pref ++ rest) = true)
    (hok : explorePruned p s accept rest.length rest.sum pref = true) :
    accept (pref ++ rest) = true := by
  induction rest generalizing pref with
  | nil =>
    simpa [explorePruned] using hok
  | cons j rest ih =>
    have hj3 : j ≤ 3 := hsmall j (by simp)
    have hrest3 : ∀ d ∈ rest, d ≤ 3 := fun d hd => hsmall d (List.mem_cons_of_mem _ hd)
    have hbound : rest.sum ≤ 3 * rest.length := sum_bound rest hrest3
    have hidx_lt : pref.length < 10 := by simp only [List.length_cons] at hlen; omega
    let i : Fin 10 := ⟨pref.length, hidx_lt⟩
    have hfit := of_decide_eq_true hform
    have hget : (pref ++ j :: rest).getD pref.length 0 = j :=
      getD_append_self pref (j :: rest)
    dsimp [explorePruned] at hok
    by_cases hhit : (pref.length == s.val || pref.length == (s + (p : Fin 10)).val) = true
    · simp only [hhit, ↓reduceIte] at hok
      have hj0 : j = 0 := by
        rcases Bool.or_eq_true_iff.mp hhit with hs | hsp
        · have hs' : pref.length = s.val := by simpa using hs
          rw [← hget, hs']; exact hfit.1
        · have hsp' : pref.length = (s + (p : Fin 10)).val := by simpa using hsp
          rw [← hget, hsp']; exact hfit.2.1
      subst hj0
      have hnot : ¬(0 + rest.sum > 3 * rest.length) := by omega
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot h))] at hok
      simp only [Nat.zero_add] at hok
      have hnext := ih (pref ++ [0]) (by simp only [List.length_append, List.length_singleton]; simp only [List.length_cons] at hlen; omega)
        hrest3 (by simpa [List.append_assoc] using hform) hok
      simpa [List.append_assoc] using hnext
    · have hhitF : (pref.length == s.val || pref.length == (s + (p : Fin 10)).val) = false :=
        Bool.eq_false_iff.mpr hhit
      rw [hhitF] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      have hi1 : i ≠ s := by
        intro heq; apply hhit
        apply Bool.or_eq_true_iff.mpr; left
        exact beq_iff_eq.mpr (congrArg Fin.val heq)
      have hi2 : i ≠ s + (p : Fin 10) := by
        intro heq; apply hhit
        apply Bool.or_eq_true_iff.mpr; right
        exact beq_iff_eq.mpr (congrArg Fin.val heq)
      have hj_pos : 0 < j := by
        have h := hfit.2.2 i hi1 hi2
        change 0 < (pref ++ j :: rest).getD pref.length 0 at h
        rwa [hget] at h
      have hnot : ¬(j + rest.sum > 3 * (rest.length + 1)) := by omega
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot h))] at hok
      have hbranch : explorePruned p s accept rest.length rest.sum (pref ++ [j]) = true := by
        have hj123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj123 with rfl | rfl | rfl <;>
          simp only [Bool.and_eq_true] at hok
        · have h := hok.1
          rw [ite_eq_left_iff.mpr (fun hf => False.elim (hf (by omega)))] at h
          simpa [Nat.add_sub_cancel_left] using h
        · have h := hok.2.1
          rw [ite_eq_left_iff.mpr (fun hf => False.elim (hf (by omega)))] at h
          simpa [Nat.add_sub_cancel_left] using h
        · have h := hok.2.2.1
          rw [ite_eq_left_iff.mpr (fun hf => False.elim (hf (by omega)))] at h
          simpa [Nat.add_sub_cancel_left] using h
      have hnext := ih (pref ++ [j]) (by simp only [List.length_append, List.length_singleton]; simp only [List.length_cons] at hlen; omega)
        hrest3 (by simpa [List.append_assoc] using hform) hbranch
      simpa [List.append_assoc] using hnext

end DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBareTwoPorts
