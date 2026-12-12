module

public import DiskCovering.N27.Lower.B16.OneDeep.Data.Clauses

@[expose] public section

namespace DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepMaps
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepFinite Data.Classification.B16OneDeepData DiskCovering.N27.Lower.Residual DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval

abbrev Arms := List (Hub × Nat)
def required (d : DiskCovering.N27.Lower.Residual.Data) : Bool × Arms :=
  (d.check,(d.geometry.rods.zipIdx.filter (fun p =>
    decide (d.positiveScope=false ∨ 0<d.weights.getD p.2 0))).map Prod.fst)

def plain : Array (Bool × Arms) := Array.ofFn (fun i : Fin 626 => required (Source.plain i).data)
def paths : Array (Bool × Arms) := Array.ofFn (fun i : Fin 5 => required (Source.path i).data)
def farkas : Array (Bool × Arms) := Array.ofFn (fun i : Fin 1752 => required (Source.farkas i).data)

def cached : Source → Bool × Arms
  | .plain i => plain[i.val]?.getD (false,[])
  | .path i => paths[i.val]?.getD (false,[])
  | .farkas i => farkas[i.val]?.getD (false,[])

private theorem read_table {n : Nat} (rows : Fin n → Bool × Arms) (i : Fin n) :
    ((Array.ofFn rows)[i.val]?).getD (false, []) = rows i := by
  rw [Array.getElem?_eq_getElem (by simpa only [Array.size_ofFn] using i.isLt)]
  simp only [Option.getD_some, Array.getElem_ofFn]

theorem cached_eq (s : Source) : cached s = required s.data := by
  cases s with
  | plain i => exact read_table (fun j : Fin 626 => required (Source.plain j).data) i
  | path i => exact read_table (fun j : Fin 5 => required (Source.path j).data) i
  | farkas i => exact read_table (fun j : Fin 1752 => required (Source.farkas j).data) i

def shape (s : Clause) := decide (s.centers.length=s.source.data.geometry.N ∧
    s.images.length=s.source.data.geometry.faces.length ∧
    (∀ v∈s.centers,v<27) ∧ (∀ p∈s.need,p.1<p.2))

def check (s : Clause) : Bool :=
  let row := cached s.source
  (shape s && row.1) && row.2.all (rodCheck s.mapping (canonical (DiskCovering.N27.Lower.Exact.BoundaryDihedral.owner s.relative) s.faces))

theorem original (s : Clause) (h : check s=true) : s.check=true := by
  unfold check at h
  rw [cached_eq] at h
  obtain ⟨head,arms⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨dims,valid⟩ := Bool.and_eq_true_iff.mp head
  refine Bool.and_eq_true_iff.mpr ⟨dims,Bool.and_eq_true_iff.mpr ⟨valid,?_⟩⟩
  apply List.all_eq_true.mpr
  intro p hp
  by_cases req : s.source.data.positiveScope=false ∨ 0<s.source.data.weights.getD p.2 0
  · rw [ite_eq_left req]
    apply List.all_eq_true.mp arms
    exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true req⟩,rfl⟩
  · rw [ite_eq_right req]

def atMap (i : Fin 7417) := check (clauses i)
def atWord (w : Fin 3522) := (domains w).all (fun i => decide ((clauses i).word=w))

end DiskCovering.N27.Lower.B16.OneDeep.Classification.B16OneDeepMaps
