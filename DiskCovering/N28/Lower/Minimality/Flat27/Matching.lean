module

public import DiskCovering.N28.Lower.Minimality.Flat27.Reversal
public import DiskCovering.N28.Lower.Classification.FaceRecognition
public import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.N28.Lower.Minimality.Flat27.Reversal
meta import DiskCovering.N28.Lower.Classification.FaceRecognition

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Flat27.Matching
open Root (upperRadius upperRadiusQ)

open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Classification.FaceRecognition

def index (f : Fin 36) (s : Fin 3) : Fin 108 := ⟨3*f.val+s.val,by omega⟩

def triangle (r : Row) (f : Fin 36) : Finset (Fin 27) :=
  Finset.univ.image (fun s : Fin 3 => member r (index f s))

theorem mem_triangle (r : Row) (k : Fin 108) : member r k ∈ triangle r (faceAt k) := by
  let s := Fin.ofNat 3 k.val
  have hk : index (faceAt k) s=k := by
    apply Fin.ext
    change 3*((k.val/3)%36)+k.val%3=k.val
    have hi := k.isLt
    rw [Nat.mod_eq_of_lt (show k.val/3<36 by omega)]
    omega
  exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,congrArg (member r) hk⟩

def edges (r : Row) : Exact.Certificate.FiniteTable.FiniteMatrix Bool 27 27 :=
  let faces := Vector.ofFn (triangle r)
  Exact.Certificate.FiniteTable.materialize fun a b => decide (edge faces.get a b)

/-- Check the triangles through each site's higher-index neighbors. The
edge bits and actual faces are shared throughout the row. -/
def cliqueCheck (r : Row) : Bool :=
  let ps := edges r
  let faces := Finset.univ.image (triangle r)
  (List.finRange 27).all fun a =>
    let neighbors := (List.finRange 27).filter fun b => decide (a < b) && ps.get a b
    neighbors.all fun b => neighbors.all fun c =>
      if decide (b < c) && ps.get b c then decide (({a,b,c} : Finset (Fin 27)) ∈ faces)
      else true

theorem cliqueCheck_sound {r : Row} (h : cliqueCheck r=true) : AllTriangles (triangle r) := by
  intro a b c hab hbc eab eac ebc
  have yes {u v : Fin 27} (hu : edge (triangle r) u v) : (edges r).get u v = true := by
    have rows : (Vector.ofFn (triangle r)).get = triangle r :=
      Exact.Certificate.FiniteTable.vector_get_ofFn (triangle r)
    unfold edges
    rw [Exact.Certificate.FiniteTable.materialize_get, rows]
    exact decide_eq_true hu
  unfold cliqueCheck at h
  let neighbors := (List.finRange 27).filter fun j => decide (a < j) && (edges r).get a j
  have mem {j : Fin 27} (hu : a < j) (he : edge (triangle r) a j) : j ∈ neighbors := by
    exact List.mem_filter.mpr ⟨List.mem_finRange j, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hu, yes he⟩⟩
  have afterA := List.all_eq_true.mp h a (List.mem_finRange a)
  have afterB := List.all_eq_true.mp afterA b (mem hab eab)
  have afterC := List.all_eq_true.mp afterB c (mem (hab.trans hbc) eac)
  have face : ({a,b,c} : Finset (Fin 27)) ∈ Finset.univ.image (triangle r) := by
    apply of_decide_eq_true
    simpa only [decide_eq_true hbc, yes ebc, Bool.true_and, ite_true] using afterC
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp face
  exact ⟨k,hk⟩

def blockCheck (b : Exact.Certificate.CompactData.Payload × List Nat) := (decode b.1).any (fun rs => rs.all cliqueCheck)

private theorem all_deep : twoDeepBlocks.all blockCheck=true := by native_decide

theorem triangles {b} (hb : b∈twoDeepBlocks) {rs} (hd : decode b.1=some rs)
    {r : Row} (hr : r ∈ rs) : AllTriangles (triangle r) := by
  have h := List.all_eq_true.mp all_deep b hb
  have hx : rs.all cliqueCheck=true := by simpa [blockCheck,hd] using h
  exact cliqueCheck_sound (List.all_eq_true.mp hx r hr)

/-- A cyclically ordered graph inclusion. An unoriented disk identification
may read every boundary edge in reverse. -/
structure Chart (r : Row) {d : Fin 27 → Point} (C : BoundaryCycle d) where
  labels : Equiv.Perm (Fin 27)
  order : Fin 16 ≃ Fin C.count
  owner : ∀ i, labels (onRim i)=C.owner (order i)
  direction : (∀ i,order (nextOwner i)=C.next (order i)) ∨
    (∀ i,C.next (order (nextOwner i))=order i)
  edges : EdgesMatch (d:=d) (triangle r) labels

/-- Recognition uses the Euler count of this same cover, then transports its
actual witnesses and angular order into the checked graph in either reading. -/
theorem Chart.excluded {d : Fin 27 → Point} {C : BoundaryCycle d} (hn : NormalizedCover d upperRadius)
    {b} (hb : b∈twoDeepBlocks) {rs} (hd : decode b.1=some rs) {r} (hr : r∈rs)
    (M : Chart r C) : False := by
  have hc : C.count=16 := by simpa using (Fintype.card_congr M.order).symm
  have hF := Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num [upperRadius,upperRadiusQ])
  obtain ⟨fe,hfe⟩ := recognize (triangle r) (triangles hb hd hr) M.labels M.edges (by omega)
  have hinc (k : Fin 108) : M.labels (member r k) ∈ (fe (faceAt k)).val := by
    rw [hfe]
    exact Finset.mem_map_of_mem _ (mem_triangle r k)
  rcases M.direction with hf|hrv
  · let P : Placement r C := ⟨M.labels,M.order,fe,M.owner,
        fun i => (M.owner (nextOwner i)).trans (congrArg C.owner (hf i)),hinc⟩
    exact exclude_placement hn hb hd hr P
  · let P : ReversePlacement r C := ⟨M.labels,M.order,fe,M.owner,hrv,hinc⟩
    exact P.excluded hn hb hd hr

end DiskCovering.N28.Lower.Minimality.Flat27.Matching
