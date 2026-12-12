module

public import DiskCovering.N29.Lower.B15.K11.CensusPackedModel
meta import DiskCovering.N29.Lower.B15.K11.CensusPackedModel

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed

open DiskCovering.N29.Lower.Classification.CensusBits

set_option maxHeartbeats 100000
set_option maxRecDepth 4096

attribute [local irreducible] pool two

def debts (visible filled : Nat) : List EdgeIndex :=
  (List.finRange 69).filter fun i =>
    (boundaryBits.testBit i.val || visible.testBit i.val) && !filled.testBit i.val

def isDebt (s : Complex) (e : Face) : Bool :=
  decide ((e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.boundary ∨ e ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s) ∧ atEdge s e < quota e)

theorem debts_eq_filter (s : Complex) :
    debts (seen s) (spent s) = (List.finRange 69).filter (fun i => isDebt s (edgeAt i)) := by
  unfold debts
  congr 1
  funext i
  simp only [boundaryBits, seen, spent, bit_pack_fin, isDebt, indices, exceeds]
  apply Bool.eq_iff_iff.mpr
  simp [Bool.or_eq_true, Bool.and_eq_true, not_le]

def smallest (options : List FaceMask) (rows : List (List FaceMask)) :=
  rows.foldl (fun best row => if row.length < best.length then row else best) options

theorem smallest_map (options : List Face) (rows : List (List Face)) :
    smallest (options.map encoded) (rows.map (List.map encoded)) =
      (minimumBranch options rows).map encoded := by
  induction rows generalizing options with
  | nil => rfl
  | cons row more ih =>
    simp only [smallest, minimumBranch, List.map_cons, List.foldl_cons, List.length_map]
    split <;> exact ih _

def adjacent : Vector (List FaceMask) 69 :=
  Vector.ofFn fun i : EdgeIndex => poolShapes.filter (fun f => f.2.testBit i.val)

theorem adjacent_available (s : Complex) (filled : Nat) (i : EdgeIndex) :
    (adjacent.get i).filter (canUse s filled) =
      (availableMasks s filled).filter (fun f => f.2.testBit i.val) := by
  simp only [adjacent, availableMasks, Vector.get, Vector.ofFn, Array.getElem_ofFn, List.filter_filter]
  congr 1
  funext f
  exact Bool.and_comm _ _

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed
