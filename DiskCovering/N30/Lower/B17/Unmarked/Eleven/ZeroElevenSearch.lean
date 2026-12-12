module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFilter
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenCachedNecklaces
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFilter
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenCachedNecklaces

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNecklaces DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket Three.ZeroThreeElevenRoles

def key (v : List Nat) := first (digitCode (k:=11) v)

def sameKey (v : List Nat) (a : Motion 11) := decide (first (unfoldWord v a)=key v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem axes : ZeroElevenCachedNecklaces.cachedCandidates.all (fun v=>(rotations 11).all (sameKey v))=true:=by native_decide

def rowsArr : Array (Option Three.ZeroThreeRoles.Quote) :=
  Certificates.Eleven.ThreeRates.Zero11ThreeRates.rows.toArray
attribute [irreducible] rowsArr

def roleAvail (r : Option Three.ZeroThreeRoles.Quote) (b j : ℚ) : Bool :=
  r.any fun p => decide (Three.ZeroThreeRoles.threshold p ≤ Three.ZeroThreeRoles.saving p b j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem cachedRoles_match :
    (ZeroElevenCachedNecklaces.cachedCandidates.zip ZeroElevenCachedNecklaces.cachedRoleIdxs).all
      (fun (v, idx) =>
        (index.getD (signature (key v)) tableArr.size == idx) &&
          decide (idx < rowsArr.size) &&
          (tableArr[idx]?.map Prod.fst == some (key v))) = true := by
  native_decide

/-- Evaluate the shared annular price once per outer necklace and tax, before considering
the relative placements of its eleven shell sites on a particular true central disk. -/
def pricedNecklaces := ZeroElevenCachedNecklaces.cachedCandidates.map (fun v=>(v,key v))
attribute [irreducible] pricedNecklaces

def cachedEntries : List (List Nat × List Nat × Option Three.ZeroThreeRoles.Quote) :=
  let arr := rowsArr
  (ZeroElevenCachedNecklaces.cachedCandidates.zip ZeroElevenCachedNecklaces.cachedRoleIdxs).map
    fun (v, idx) => (v, key v, arr.getD idx none)
attribute [irreducible] cachedEntries

def scanWithTax (tax : ℚ × ℚ) (extra : List Nat→Bool) (test : Code 11→Bool) : Bool :=
  cachedEntries.all fun (v,k,r)=>
    roleAvail r tax.1 tax.2 || extra k || (rotations 11).all fun s=>test (unfoldWord v s)

def scanWith (m : Fin 664) (extra : List Nat→Bool) (test : Code 11→Bool) :=
  scanWithTax (fee m) extra test

def scan (m : Fin 664) (test : Code 11→Bool) := scanWith m (fun _=>false) test

private theorem addr_eq_of_mem {v : List Nat} {idx : Nat}
    (hmem : (v, idx) ∈ ZeroElevenCachedNecklaces.cachedCandidates.zip ZeroElevenCachedNecklaces.cachedRoleIdxs) :
    addr (key v) = some (key v, rowsArr.getD idx none) := by
  have hchk := List.all_eq_true.mp cachedRoles_match (v, idx) hmem
  dsimp only at hchk
  have h12 : ((index.getD (signature (key v)) tableArr.size == idx) &&
      decide (idx < rowsArr.size)) = true ∧
      (tableArr[idx]?.map Prod.fst == some (key v)) = true :=
    Bool.and_eq_true_iff.mp hchk
  have h1 : (index.getD (signature (key v)) tableArr.size == idx) = true ∧
      decide (idx < rowsArr.size) = true :=
    Bool.and_eq_true_iff.mp h12.1
  have hix : index.getD (signature (key v)) tableArr.size = idx := beq_iff_eq.mp h1.1
  have hfst : tableArr[idx]?.map Prod.fst = some (key v) := beq_iff_eq.mp h12.2
  cases htab : tableArr[idx]? with
  | none =>
    rw [htab] at hfst
    cases hfst
  | some entry =>
    obtain ⟨a, b⟩ := entry
    rw [htab] at hfst
    simp only [Option.map_some, Option.some.injEq] at hfst
    have htab0 : table[idx]? = some (a, b) := by simpa [tableArr] using htab
    have hzip' : (words.zip Certificates.Eleven.ThreeRates.Zero11ThreeRates.rows)[idx]? = some (a, b) := htab0
    have ⟨hltzip, hgetzip⟩ := List.getElem?_eq_some_iff.mp hzip'
    have hltr : idx < Certificates.Eleven.ThreeRates.Zero11ThreeRates.rows.length :=
      (Nat.lt_min.mp (by simpa [List.length_zip] using hltzip)).2
    have hb' : Certificates.Eleven.ThreeRates.Zero11ThreeRates.rows[idx] = b := by
      have := congrArg Prod.snd hgetzip
      simpa [List.getElem_zip] using this
    have hb : rowsArr.getD idx none = b := by
      simp [rowsArr, Array.getD, hltr, hb']
    unfold addr
    rw [hix, htab, hfst, hb]

theorem foundWith {m : Fin 664} {extra : List Nat→Bool} {test : Code 11→Bool} (all : scanWith m extra test=true)
    {v : List Nat} (vm:v∈candidates) {s:Motion 11} (sm:s∈rotations 11)
    {w : Code 11} (eq:unfoldWord v s=w)
    (no:DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests.annulus m w=false) (nothing : extra (first w)=false) : test w=true:=by
  have hvm : v ∈ ZeroElevenCachedNecklaces.cachedCandidates := ZeroElevenNecklaces.candidates_eq ▸ vm
  have same:=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp axes v hvm) s sm)
  change first (unfoldWord v s)=key v at same
  have ann : Three.ZeroThreeElevenRoles.available (key v) (fee m).1 (fee m).2 = false := by
    rw [←same,eq];exact no
  have unpaid:extra (key v)=false:=by rw [←same,eq];exact nothing
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hvm
  have hlen : ZeroElevenCachedNecklaces.cachedCandidates.length = ZeroElevenCachedNecklaces.cachedRoleIdxs.length := by
    rw [ZeroElevenCachedNecklaces.cachedCandidates_length, ZeroElevenCachedNecklaces.cachedRoleIdxs_length]
  have hi2 : i < ZeroElevenCachedNecklaces.cachedRoleIdxs.length := hlen ▸ hi
  let idx := ZeroElevenCachedNecklaces.cachedRoleIdxs[i]
  have hzip : (v, idx) ∈ ZeroElevenCachedNecklaces.cachedCandidates.zip ZeroElevenCachedNecklaces.cachedRoleIdxs :=
    List.mem_of_getElem? (i := i) (List.getElem?_eq_some_iff.mpr
      ⟨by simp [List.length_zip, hi, hi2], by simp [List.getElem_zip, hget, idx]⟩)
  have haddr := addr_eq_of_mem hzip
  have hav : roleAvail (rowsArr.getD idx none) (fee m).1 (fee m).2 = false := by
    have havail : Three.ZeroThreeElevenRoles.available (key v) (fee m).1 (fee m).2 =
        roleAvail (rowsArr.getD idx none) (fee m).1 (fee m).2 := by
      unfold Three.ZeroThreeElevenRoles.available roleAvail
      rw [haddr]
      simp
    rw [← havail]
    exact ann
  have here : (v, key v, rowsArr.getD idx none) ∈ cachedEntries := by
    unfold cachedEntries
    exact List.mem_map.mpr ⟨(v, idx), hzip, rfl⟩
  simp only [scanWith, scanWithTax] at all
  have got := List.all_eq_true.mp all (v, key v, rowsArr.getD idx none) here
  simp only [hav, unpaid, Bool.false_or] at got
  simpa only [eq] using List.all_eq_true.mp got s sm

theorem found {m : Fin 664} {test : Code 11→Bool} (all : scan m test=true)
    {v : List Nat} (vm:v∈candidates) {s:Motion 11} (sm:s∈rotations 11)
    {w : Code 11} (eq:unfoldWord v s=w)
    (no:DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests.annulus m w=false) : test w=true:=
  foundWith all vm sm eq no rfl

end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSearch
