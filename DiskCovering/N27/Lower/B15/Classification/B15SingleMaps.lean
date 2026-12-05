module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleColumns

@[expose] public section

namespace DiskCovering.N27.Classification.B15SingleMaps

open B15OneDeepFinite Residual B15B16FramedMapChecks DiskCovering.Exact

abbrev Arms := List (Hub × Nat)
def required (d : Residual.Data) : Bool × Arms :=
  (d.check,(d.geometry.rods.zipIdx.filter (fun p =>
    decide (d.positiveScope=false ∨ 0<d.weights.getD p.2 0))).map Prod.fst)

@[irreducible] def ordinaryArms : Array (Bool × Arms) := Array.ofFn (fun i : Fin 523 => required (Source.ordinary i).data)
@[irreducible] def pathArms : Array (Bool × Arms) := Array.ofFn (fun i : Fin 2549 => required (Source.path i).data)

def cached : Source → Bool × Arms
  | .ordinary i => ordinaryArms[i.val]?.getD (false,[])
  | .path i => pathArms[i.val]?.getD (false,[])

private theorem ofFn_getD {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (fallback : α) :
    ((Array.ofFn f)[i.val]?).getD fallback = f i := by
  rw [Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

theorem cached_eq (s : Source) : cached s=required s.data := by
  cases s with
  | ordinary i =>
    change ordinaryArms[i.val]?.getD (false,[]) = _
    unfold ordinaryArms
    exact ofFn_getD (fun j => required (Source.ordinary j).data) i (false,[])
  | path i =>
    change pathArms[i.val]?.getD (false,[]) = _
    unfold pathArms
    exact ofFn_getD (fun j => required (Source.path j).data) i (false,[])

def indexedGraph (relative : Fin 15 → Fin 15) (F : Finset (Finset Nat)) : SourceGraphMap.Graph 15 27 :=
  let A := B15SingleColumns.outerTable F
  { canonical relative F with adjacency := fun a b => decide (b.val∈B15SingleColumns.neighborsOf A a) }

theorem indexedGraph_eq (relative : Fin 15 → Fin 15) (F : Finset (Finset Nat)) :
    indexedGraph relative F=canonical relative F := by
  have adj : (fun a b : Fin 27 => decide (b.val∈B15SingleColumns.neighborsOf
        (B15SingleColumns.outerTable F) a))=(canonical relative F).adjacency := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    simp only [canonical,Finset.checkAny_eq_true,decide_eq_true_eq,B15SingleColumns.outer_mem]
  change SourceGraphMap.Graph.mk (canonical relative F).owner
    (fun a b => decide (b.val ∈ B15SingleColumns.neighborsOf
      (B15SingleColumns.outerTable F) a)) = canonical relative F
  rw [adj]

def energy (s : Energy) (need : List Pair) : Bool :=
  let r := cached s.source
  (decide (s.centers.length=s.source.data.geometry.N ∧
    s.images.length=s.source.data.geometry.faces.length ∧ ∀ v∈s.centers,v<27) && r.1) &&
    r.2.all (rodCheck s.mapping (indexedGraph (BoundaryDihedral.owner s.relative) (pairFaces need)))

theorem energy_sound (s : Energy) (need : List Pair) (h : energy s need=true) : s.check need=true := by
  unfold energy at h
  rw [cached_eq,indexedGraph_eq] at h
  obtain ⟨head,arms⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨dims,valid⟩ := Bool.and_eq_true_iff.mp head
  have hc : s.source.check=true := by cases s.source <;> rfl
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨hc,dims⟩,Bool.and_eq_true_iff.mpr ⟨valid,?_⟩⟩
  apply List.all_eq_true.mpr
  intro p hp
  by_cases req : s.source.data.positiveScope=false ∨ 0<s.source.data.weights.getD p.2 0
  · rw [ite_eq_left req]
    apply List.all_eq_true.mp arms
    exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true req⟩,rfl⟩
  · rw [ite_eq_right req]

def check (c : Clause) : Bool :=
  c.need.all (fun p => decide (p.1<p.2)) &&
    match c.reason with
    | .energy s => energy s c.need
    | .«local» cert => cert.check && cert.supported (pairGraph c.need)

theorem sound (c : Clause) (h : check c=true) : c.check=true := by
  obtain ⟨need,reason⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (fun p hp => of_decide_eq_true (List.all_eq_true.mp need p hp)),?_⟩
  cases e : c.reason with
  | energy s =>
    rw [e] at reason
    exact energy_sound s c.need reason
  | «local» cert =>
    rw [e] at reason
    exact reason

end DiskCovering.N27.Classification.B15SingleMaps
