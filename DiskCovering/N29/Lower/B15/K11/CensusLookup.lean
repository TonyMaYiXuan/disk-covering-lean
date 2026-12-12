module

public import DiskCovering.N29.Lower.B15.K11.CensusAtlas
public import DiskCovering.N29.Lower.Classification.CensusAddresses
public import Std.Data.TreeMap
meta import DiskCovering.N29.Lower.B15.K11.CensusAtlas
meta import DiskCovering.N29.Lower.Classification.CensusAddresses
meta import Std.Data.TreeMap

public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus

open DiskCovering.N29.Lower.Classification.CensusBits

private def anchorFace : Face := {0,1,2}

private def poseRanks (p : Pose) : Array Nat :=
  let identity := tables.get (0 : Pose)
  Catalog.triples.toArray.map fun f => identity[(mask (f.map (embedding p)))]?.getD 0

/-- Reuse the original atlas to index its poses that contain the leading shell ear. -/
@[noinline] private def anchoredPoses : Std.TreeMap Nat (Id × Pose) := Id.run do
  let input := codes.map Int.toNat
  let masks := input.map addresses
  let mut book : Std.TreeMap Nat (Id × Pose) := {}
  for p in List.finRange 132 do
    let weights := poseRanks p
    if let some seed := weights.findIdx? (· == 2^363) then
      for i in List.finRange 1296 do
        if (input[i.val]?.getD 0).testBit (363-seed) then
          let digits := masks[i.val]?.getD []
          let key := digits.foldl (fun total b => total + weights[363-b]?.getD 0) 0
          book := book.insert key (i,p)
  return book

def locationHint (s : Complex) : Option (Id × Pose) :=
  if anchorFace ∈ s then anchoredPoses.get? (fingerprint s (tables.get (0 : Pose))) else none

@[noinline] private def triangles : Array Face := Catalog.triples.toArray

private def triangleAt (position : Nat) : Option Face :=
  if position < 364 then triangles[363-position]? else none

def sourceSparse (i : Id) : Complex :=
  ((addresses (codes[i.val]?.getD 0).toNat).filterMap triangleAt).toFinset

private theorem countTriangles : Catalog.triples.length = 364 := by native_decide

attribute [local irreducible] codes Catalog.triples in
private theorem sourceSparse_eq (i : Id) : sourceSparse i = source i := by
  ext f
  simp only [sourceSparse, source, List.mem_toFinset, List.mem_filterMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨j,member,read⟩
    by_cases bound : j < 364
    · simp only [triangleAt, ite_eq_left bound, triangles, List.getElem?_toArray] at read
      refine ⟨(f,363-j), ⟨List.mk_mem_zipIdx_iff_getElem?.mpr read, ?_⟩, rfl⟩
      have index : 363-(363-j) = j := by omega
      simpa only [index] using (mem_addresses _ _).mp member
    · simp [triangleAt,bound] at read
  · rintro ⟨⟨face,j⟩,⟨member,bit⟩,same⟩
    dsimp only at same bit
    subst face
    have read := List.mk_mem_zipIdx_iff_getElem?.mp member
    have bound : j < 364 := by simpa only [countTriangles] using (List.getElem?_eq_some_iff.mp read).1
    have address : 363-j < 364 := by omega
    have roundTrip : 363-(363-j) = j := by omega
    exact ⟨363-j, (mem_addresses _ _).mpr bit, by
      simpa only [triangleAt, ite_eq_left address, triangles, List.getElem?_toArray, roundTrip] using read⟩

def checkHint (s : Complex) : Bool :=
  match locationHint s with
  | none => false
  | some (i,p) => decide ((sourceSparse i).image (fun f => f.map (embedding p)) = s)

@[expose] def located (s : Complex) : Bool := checkHint s || locatedRaw s

theorem located_eq (s : Complex) : located s = (checkHint s || locatedRaw s) := rfl

theorem located_sound {s : Complex} (ok : located s = true) : Matches s := by
  rcases Bool.or_eq_true_iff.mp ok with hint | ordinary
  · unfold checkHint at hint
    cases read : locationHint s with
    | none => simp [read] at hint
    | some h =>
      rcases h with ⟨i,p⟩
      rw [read] at hint
      refine ⟨i,p,?_⟩
      have exactShape := of_decide_eq_true hint
      simpa only [sourceSparse_eq, positioned] using exactShape
  · exact locatedRaw_sound ordinary

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
