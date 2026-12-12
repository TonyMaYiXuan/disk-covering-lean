module

public import DiskCovering.N28.Lower.B16.OuterEar
public import DiskCovering.N28.Lower.B16.CentralRuns
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame

@[expose] public section

/-! Read the original shell stars on the positive owner cycle with its sole
all-owner ear tip omitted. Every retained owner and every advancing face
keeps its original labels. -/
namespace DiskCovering.N28.Lower.B16.OuterEarReading
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open Geometry.CentralPatch.CentralPatchEuler Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.Radial.BoundaryFaceOrientation
open DiskCovering.N28.Lower.B16.CentralRuns Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section

/-- The retained owner at slot `j` after the ear tip in slot `p+1` is omitted. -/
def kept (p j : Fin 15) : Fin 16 := ⟨if j.val ≤ p.val then j.val else j.val+1, by split <;> omega⟩

def hole (p : Fin 15) : Fin 16 := ⟨p.val+1, by omega⟩

def pref (i : Fin 9) := ((List.ofFn CentralRuns.Run.minimal).take i.val).sum

private theorem kept_inj (p : Fin 15) : Function.Injective (kept p) := by
  intro x y h
  have hh := congrArg Fin.val h
  apply Fin.ext
  dsimp [kept] at hh
  split_ifs at hh <;> omega

private theorem kept_zero (p : Fin 15) : kept p 0 = 0 := Fin.ext (by simp [kept])

private theorem first_hole (p : Fin 15) : finRotate 16 (kept p p) = hole p := by
  apply Fin.ext
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change ((if p.val ≤ p.val then p.val else p.val+1)+1)%16 = p.val+1
  rw [ite_eq_left le_rfl, Nat.mod_eq_of_lt (by omega)]

private theorem kept_next (p j : Fin 15) : kept p (finRotate 15 j) =
    if j = p then finRotate 16 (finRotate 16 (kept p j)) else finRotate 16 (kept p j) := by
  by_cases he : j = p
  · subst j
    rw [ite_eq_left rfl, first_hole]
    apply Fin.ext
    simp only [kept, hole, Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    split <;> omega
  · rw [ite_eq_right he]
    have hne : j.val ≠ p.val := fun h => he (Fin.ext h)
    apply Fin.ext
    simp only [kept, Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    split_ifs <;> omega

variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (F : Frame d σ C)

private theorem next_rotate (a : Fin C.count) : C.next a = finRotate C.count a :=
  Fin.ext (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val a).symm

private theorem on_cycle {u v : Fin C.count} (hne : u ≠ v)
    (he : ({C.owner u, C.owner v} : Finset (Fin n)) ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)) :
    C.next u = v ∨ C.next v = u := by
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp he
  have hu : C.owner u ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a := ha.symm ▸ (by simp)
  have hv : C.owner v ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a := ha.symm ▸ (by simp)
  simp only [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge, Finset.mem_insert, Finset.mem_singleton,
    C.owner_injective.eq_iff] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all

private theorem middle_side (hQ : originalBlock F.root = interiorSites d)
    (i : Fin F.rim.size) (j : Fin (F.advance i)) :
    (C.owner (F.ownerAt hQ i j.castSucc), C.owner (F.ownerAt hQ i j.succ)) ∈
      directedEdges (positiveTriangle (F.middleFace i j)) := by
  let P := F.star i
  let k : Fin (P.length-1) := ⟨j.val+1, by
    have hj := j.isLt
    change j.val < (F.star i).length-3 at hj
    change j.val+1 < (F.star i).length-1
    omega⟩
  rw [F.ownerAt_eq, F.ownerAt_eq]
  have hv : P.vertex (F.slot i j.succ) ∈ (positiveTriangle (P.face k)).vertices := by
    rw [positiveTriangle_vertices, P.face_vertices]
    simp [DiskCovering.N28.Lower.Classification.ActualCentral.Frame.slot, k]
  have hne : P.vertex (F.slot i j.succ) ≠ P.vertex ⟨k.val, by have := k.isLt; omega⟩ := by
    intro he
    have h := congrArg Fin.val (P.vertex.injective he)
    dsimp [DiskCovering.N28.Lower.Classification.ActualCentral.Frame.slot, k] at h
    omega
  exact (Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid F.diagram.normalized _)
    (P.face_direction k) hv (P.vertex_ne _) hne).1

include F in
private theorem owner_edge {f : VoronoiFace d} {x y : Fin C.count}
    (he : (C.owner x, C.owner y) ∈ directedEdges (positiveTriangle f)) :
    ({C.owner x, C.owner y} : Finset (Fin n)) ∈ edges d (unitBoundaryCells d) := by
  obtain ⟨_, _, hx, hy, hn, _, _, _⟩ := directed_edge_owners F.diagram.normalized f he
  exact Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff d _ _).mpr
    ⟨hn, f.witness, f.witness_mem F.diagram.normalized.no_three_collinear _ hx,
      f.witness_mem F.diagram.normalized.no_three_collinear _ hy⟩,
    Finset.insert_subset_iff.mpr ⟨C.owner_boundary _, Finset.singleton_subset_iff.mpr (C.owner_boundary _)⟩⟩

/-- An advancing original face has the regular positive successor, or crosses
exactly the long side of the original ear in the positive direction. -/
theorem skip (hQ : originalBlock F.root = interiorSites d) (f : OwnerFace d) (a : Fin C.count)
    (hf : f.val.val = {C.owner a, C.owner (C.next a), C.owner (C.next (C.next a))})
    (hc : edges d (unitBoundaryCells d) \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) = {{C.owner a, C.owner (C.next (C.next a))}})
    (i : Fin F.rim.size) (j : Fin (F.advance i)) :
    let x := F.ownerAt hQ i j.castSucc
    let y := F.ownerAt hQ i j.succ
    x ≠ C.next a ∧ y ≠ C.next a ∧ y = (if x = a then C.next (C.next a) else C.next x) := by
  let x := F.ownerAt hQ i j.castSucc
  let y := F.ownerAt hQ i j.succ
  let b := C.next a
  let c := C.next b
  let g := F.middleFace i j
  change x ≠ b ∧ y ≠ b ∧ y = (if x = a then c else C.next x)
  have hxy : (C.owner x, C.owner y) ∈ directedEdges (positiveTriangle g) :=
    middle_side F hQ i j
  obtain ⟨_, _, _, _, hneq, _, _, _⟩ := directed_edge_owners F.diagram.normalized g hxy
  have xy : x ≠ y := fun e => hneq (congrArg C.owner e)
  have size := C.seven_le_count F.diagram.normalized F.diagram.radius_lt_half
  have ab_ne : a ≠ b := fun e => C.neighbor_labels_ne (by omega) a (congrArg C.owner e)
  have bc_ne : b ≠ c := fun e => C.neighbor_labels_ne (by omega) b (congrArg C.owner e)
  have ac_ne : a ≠ c := by
    intro he
    have h := f.val.card
    rw [hf] at h
    change ({C.owner a, C.owner b, C.owner c} : Finset (Fin n)).card = 3 at h
    rw [← he] at h
    have hs : ({C.owner a, C.owner b, C.owner a} : Finset (Fin n)) = {C.owner a, C.owner b} := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hs, Finset.card_pair (C.owner_injective.ne ab_ne)] at h
    omega
  have ab : (C.owner a, C.owner b) ∈ directedEdges (positiveTriangle f.val) :=
    boundary_face_directed C F.diagram.normalized F.diagram.radius_lt_half a f.val
      (by rw [hf]; simp) (by rw [hf]; simp)
  have bc : (C.owner b, C.owner c) ∈ directedEdges (positiveTriangle f.val) :=
    boundary_face_directed C F.diagram.normalized F.diagram.radius_lt_half b f.val
      (by rw [hf]; simp [b]) (by rw [hf]; simp [b])
  have ca := (Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid F.diagram.normalized _) ab
    (b := C.owner c) (by rw [positiveTriangle_vertices, hf]; simp [c, b])
    (C.owner_injective.ne ac_ne.symm) (C.owner_injective.ne bc_ne.symm)).2
  have ne_ear : g ≠ f.val := by
    intro e
    have hs := F.middle_one_shell hQ i j
    have hi : F.rim.vertex i ∈ g.val ∩ interiorSites d := by rw [hs]; simp
    exact (mem_interiorSites.mp (Finset.mem_inter.mp hi).2) (f.prop (e ▸ (Finset.mem_inter.mp hi).1))
  have conflict {u v : Fin C.count} (he : (C.owner u, C.owner v) ∈ directedEdges (positiveTriangle f.val))
      (hx : x = u) (hy : y = v) : False := by
    rw [← hx, ← hy] at he
    exact ne_ear (directed_edge_unique F.diagram.normalized _ _ _ hxy he)
  have inj : Function.Injective C.next := fun u v e =>
    (finRotate _).injective (by simpa only [← next_rotate] using e)
  by_cases hboundary : ({C.owner x, C.owner y} : Finset (Fin n)) ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C)
  · have forward : C.next x = y := (on_cycle xy hboundary).resolve_right (fun he => by
      have wrong := Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.outer_no_incoming C F.diagram.normalized
        F.diagram.radius_lt_half y g
      exact wrong (by simpa only [he] using hxy))
    have xa : x ≠ a := fun e => conflict ab e (forward.symm.trans (congrArg C.next e))
    have xb : x ≠ b := fun e => conflict bc e (forward.symm.trans (congrArg C.next e))
    have yb : y ≠ b := fun e => xa (inj (forward.trans e))
    exact ⟨xb, yb, by rw [ite_eq_right xa, forward]⟩
  · have he : ({C.owner x, C.owner y} : Finset (Fin n)) ∈ edges d (unitBoundaryCells d) \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) :=
      Finset.mem_sdiff.mpr ⟨owner_edge F hxy, hboundary⟩
    rw [hc, Finset.mem_singleton] at he
    have hx : C.owner x ∈ ({C.owner a, C.owner c} : Finset _) := he ▸ Finset.mem_insert_self _ _
    have hy : C.owner y ∈ ({C.owner a, C.owner c} : Finset _) := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, C.owner_injective.eq_iff] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (xy (hx.trans hy.symm)).elim
    · exact ⟨fun e => ab_ne (hx.symm.trans e), fun e => bc_ne (e.symm.trans hy), by rw [ite_eq_left hx,hy]⟩
    · exact (conflict ca hx hy).elim
    · exact (xy (hx.trans hy.symm)).elim

section Reading

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {F : Frame d σ C}

/-- Number the sixteen original owners from the first fan slot. Deleting the
single ear tip identifies the fifteen retained slots with the nine real
shell stars, and the one omitted step keeps the real long-side incidence. -/
theorem read (R : Run F) (h16 : C.count = 16)
    (hQ : originalBlock F.root = interiorSites d) (h9 : F.rim.size = 9)
    (hd : ∀ x ∉ unitBoundaryCells d, 6 ≤ (neighbors d x).card)
    (one : Fintype.card (OwnerFace d) = 1)
    (hg : ∀ i, F.advance (R.read i) = CentralRuns.Run.minimal i) :
    ∃ p : Fin 15, ∃ owner : Fin 16 ≃ Fin C.count,
      (∀ j, owner (j+1) = C.next (owner j)) ∧
      (∀ i (j : Fin (F.advance (R.read i)+1)),
        F.ownerAt hQ (R.read i) j = owner (kept p (Fin.ofNat 15 (pref i+j.val)))) ∧
      VoronoiAdjacent d (C.owner (owner (kept p p))) (C.owner (owner (kept p (finRotate 15 p)))) := by
  obtain ⟨f⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (OwnerFace d) by omega)
  obtain ⟨start, hface, hchord⟩ := DiskCovering.N28.Lower.B16.FlatLayers.ear_of_nine F h16 hQ h9 hd f
  let port := finCongr h16.symm
  have port_next (j : Fin 16) : port (j+1) = C.next (port j) := by
    apply Fin.ext
    change (j.val+1)%16 = (j.val+1)%C.count
    rw [h16]
  let a := port start
  have ha₁ : port (start+1) = C.next a := port_next start
  have ha₂ : port (start+2) = C.next (C.next a) := by
    rw [show start+2=(start+1)+1 by omega, port_next,ha₁]
  have hf : f.val.val = {C.owner a,C.owner (C.next a),C.owner (C.next (C.next a))} := by
    change f.val.val = {C.owner a,C.owner (port (start+1)),C.owner (port (start+2))} at hface
    rwa [ha₁, ha₂] at hface
  have hc : edges d (unitBoundaryCells d) \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) =
      {{C.owner a,C.owner (C.next (C.next a))}} := by
    simpa only [a, ←ha₂] using hchord
  have mem : ({C.owner a,C.owner (C.next (C.next a))} : Finset _) ∈
      edges d (unitBoundaryCells d) \ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) := by rw [hc]; simp
  have hpair := Finset.mem_sdiff.mp mem
  have hadj := (pair_mem_voronoiEdges_iff d _ _).mp (Finset.mem_filter.mp hpair.1).1
  have cut_shell : ∃ i j, ({C.owner a,C.owner (C.next (C.next a))} : Finset _) ⊆ (F.middleFace i j).val := by
    exact DiskCovering.N28.Lower.B16.FlatLayers.ear_chord_has_shell F hQ one f (by rw [hf]; simp) (by rw [hf]; simp)
      hadj.1 hpair.2
  let base := F.ownerAt hQ (R.read 0) 0
  have pos : 0 < F.advance (R.read 0) := by rw [hg]; decide
  let z : Fin (F.advance (R.read 0)) := ⟨0,pos⟩
  have hb0 : base ≠ C.next a := (skip F hQ f a hf hc (R.read 0) z).1
  have : NeZero C.count := ⟨by omega⟩
  let owner := port.trans (finCycle base)
  have hzero : owner 0 = base := by
    change finCycle base (port 0) = base
    simp [finCycle_apply,port]
  have hn (j : Fin 16) : owner (finRotate 16 j) = C.next (owner j) := by
    change finCycle base (port (finRotate 16 j)) = C.next (finCycle base (port j))
    rw [show finRotate 16 j=j+1 from finRotate_apply j, port_next, next_rotate (port j), next_rotate]
    simp only [finCycle_apply,finRotate_apply]
    abel
  let v := owner.symm (C.next a)
  have hv : v.val ≠ 0 := by
    intro hz
    have h := congrArg owner (show v = 0 from Fin.ext hz)
    rw [hzero] at h
    exact hb0 ((owner.apply_symm_apply (C.next a)).symm.trans h).symm
  let p : Fin 15 := ⟨v.val-1,by have := v.isLt; omega⟩
  have hp : hole p = v := Fin.ext (by change v.val-1+1=v.val; omega)
  have parent : owner (kept p p) = a := by
    apply (finRotate C.count).injective
    rw [← next_rotate, ← hn, first_hole, hp, ← next_rotate]
    exact owner.apply_symm_apply _
  let site (t : ℕ) := owner (kept p (Fin.ofNat 15 t))
  have cut_step (t : ℕ) : site (t+1) = (if site t=a then C.next (C.next a) else C.next (site t)) := by
    let j := Fin.ofNat 15 t
    have nx : Fin.ofNat 15 (t+1) = finRotate 15 j := by
      apply Fin.ext
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      change (t+1)%15 = (t%15+1)%15
      omega
    have hja : (site t=a) ↔ j=p := by
      change owner (kept p j)=a ↔ _
      rw [←parent,owner.injective.eq_iff,(kept_inj p).eq_iff]
    change owner (kept p (Fin.ofNat 15 (t+1))) = _
    rw [nx,kept_next]
    by_cases he : j=p
    · rw [ite_eq_left he, ite_eq_left (hja.mpr he), hn, hn, he, parent]
    · simp only [ite_eq_right he, ite_eq_right (fun h => he (hja.mp h)), hn]
      rfl
  have fan (i : Fin 9) (t : ℕ) (first : F.ownerAt hQ (R.read i) 0 = site t)
      (j : Fin (F.advance (R.read i)+1)) : F.ownerAt hQ (R.read i) j = site (t+j.val) := by
    induction j using Fin.induction with
    | zero => exact first
    | succ j ih =>
      have hh := (skip F hQ f a hf hc (R.read i) j).2.2
      change F.ownerAt hQ (R.read i) j.succ = site ((t+j.val)+1)
      rw [hh,ih,cut_step]
      rfl
  have hpref (j : Fin 9) (hx : j.val+1<9) : pref ⟨j.val+1,hx⟩ = pref j+CentralRuns.Run.minimal j := by
    unfold pref
    rw [List.take_succ_eq_append_getElem (by simp : j.val<(List.ofFn CentralRuns.Run.minimal).length),
      List.sum_append,List.sum_singleton,List.getElem_ofFn]
  have first (t : ℕ) (ht : t<9) : F.ownerAt hQ (R.read ⟨t,ht⟩) 0 = site (pref ⟨t,ht⟩) := by
    induction t with
    | zero =>
      change base=owner (kept p 0)
      rw [kept_zero,hzero]
    | succ t ih =>
      let j : Fin 9 := ⟨t,by omega⟩
      have hj : finRotate 9 j = ⟨t+1,ht⟩ :=
        Fin.ext (by rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]; exact Nat.mod_eq_of_lt ht)
      have prev : Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous F.rim (R.read ⟨t+1,ht⟩) = R.read j := by
        rw [←hj,←R.next]
        exact (finRotate _).symm_apply_apply _
      rw [F.ownerAt_first,prev,←F.ownerAt_last hQ _]
      change _ = site (pref ⟨j.val+1,ht⟩)
      rw [hpref j ht]
      simpa only [Fin.val_last,hg] using fan j (pref j) (ih j.isLt) (Fin.last _)
  refine ⟨p, owner, fun j => by simpa only [finRotate_apply] using hn j,
    fun i j => fan i (pref i) (first i.val i.isLt) j,?_⟩
  rw [kept_next,ite_eq_left rfl,hn,hn,parent]
  obtain ⟨i,j,hm⟩ := cut_shell
  let g := F.middleFace i j
  exact ⟨hadj.1,g.witness,g.witness_mem F.diagram.normalized.no_three_collinear _ (hm (by simp)),
    g.witness_mem F.diagram.normalized.no_three_collinear _ (hm (by simp))⟩

end Reading
end
end DiskCovering.N28.Lower.B16.OuterEarReading
