module

public import DiskCovering.N17.Root.OriginalData
meta import DiskCovering.N17.Root.OriginalData

@[expose] public section

/-! Sparse incidence lists for the actual 63-edge graph.  The finite checks
bind every list to `OriginalData.edges` and check its lack of duplicates.
The subsequent real force proof consumes the resulting finite sums. -/

namespace DiskCovering.N17.Root.ForceIncidence

open scoped BigOperators

def sourceList (v : Fin 42) : List (Fin 63) :=
  match v.val with
  | 0 => [0, 12]
  | 1 => [1, 13]
  | 2 => [2, 14]
  | 3 => [3, 15]
  | 4 => [4, 16]
  | 5 => [5, 17]
  | 6 => [6, 18]
  | 7 => [7, 19]
  | 8 => [8, 20]
  | 9 => [9, 21]
  | 10 => [10, 22]
  | 11 => [11, 23]
  | 12 => []
  | 13 => []
  | 14 => []
  | 15 => []
  | 16 => []
  | 17 => []
  | 18 => []
  | 19 => []
  | 20 => []
  | 21 => []
  | 22 => []
  | 23 => []
  | 24 => []
  | 25 => []
  | 26 => []
  | 27 => []
  | 28 => []
  | 29 => [24, 25, 26]
  | 30 => [27, 28, 29]
  | 31 => [30, 31, 32]
  | 32 => [33, 34, 35]
  | 33 => [36, 37, 38]
  | 34 => [39, 40, 41]
  | 35 => [42, 43, 44]
  | 36 => [45, 46, 47]
  | 37 => [48, 49, 50]
  | 38 => [51, 52, 53]
  | 39 => [54, 55, 56]
  | 40 => [57, 58, 59]
  | 41 => [60, 61, 62]
  | _ => []

def targetList (v : Fin 42) : List (Fin 63) :=
  match v.val with
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => []
  | 7 => []
  | 8 => []
  | 9 => []
  | 10 => []
  | 11 => []
  | 12 => [0, 23, 24, 27]
  | 13 => [1, 12, 25, 30]
  | 14 => [2, 13, 33]
  | 15 => [3, 14, 34, 36]
  | 16 => [4, 15, 37, 39]
  | 17 => [5, 16, 42]
  | 18 => [6, 17, 43, 45]
  | 19 => [7, 18, 46]
  | 20 => [8, 19, 48, 51]
  | 21 => [9, 20, 49, 54]
  | 22 => [10, 21, 55]
  | 23 => [11, 22, 28, 57]
  | 24 => [50, 52, 56, 58]
  | 25 => [47, 53, 60]
  | 26 => [40, 44, 61]
  | 27 => [31, 35, 38, 41]
  | 28 => [26, 29, 32, 59, 62]
  | 29 => []
  | 30 => []
  | 31 => []
  | 32 => []
  | 33 => []
  | 34 => []
  | 35 => []
  | 36 => []
  | 37 => []
  | 38 => []
  | 39 => []
  | 40 => []
  | 41 => []
  | _ => []

def sourceEdges (v : Fin 42) : Finset (Fin 63) := (sourceList v).toFinset
def targetEdges (v : Fin 42) : Finset (Fin 63) := (targetList v).toFinset

theorem source_nodup : ∀ v : Fin 42, (sourceList v).Nodup := by native_decide
theorem target_nodup : ∀ v : Fin 42, (targetList v).Nodup := by native_decide

theorem source_filter : ∀ v : Fin 42,
    Finset.univ.filter (fun e : Fin 63 => (DiskCovering.N17.Root.OriginalData.edges e).1 = v) =
      sourceEdges v := by native_decide

theorem target_filter : ∀ v : Fin 42,
    Finset.univ.filter (fun e : Fin 63 => (DiskCovering.N17.Root.OriginalData.edges e).2 = v) =
      targetEdges v := by native_decide

theorem source_sum {α : Type*} [AddCommMonoid α] (v : Fin 42) (f : Fin 63 → α) :
    (∑ e ∈ sourceEdges v, f e) = ((sourceList v).map f).sum := by
  exact List.sum_toFinset f (source_nodup v)

theorem target_sum {α : Type*} [AddCommMonoid α] (v : Fin 42) (f : Fin 63 → α) :
    (∑ e ∈ targetEdges v, f e) = ((targetList v).map f).sum := by
  exact List.sum_toFinset f (target_nodup v)

end DiskCovering.N17.Root.ForceIncidence
