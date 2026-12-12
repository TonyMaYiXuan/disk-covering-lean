module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B15.CapSeparation
public import DiskCovering.N28.Lower.B15.OwnerChords

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ExteriorLeaves
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Classification.ActualCentral B16.Classification.ActualCentral
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.N28.Lower.B15.BoundaryBand
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {h15 : C.count=15}

private def reached (p : Fin 28) : Prop := p∈originalBlock A.root ∨
  ∃ z∈originalBlock A.root,VoronoiAdjacent d z p

private theorem across (hn : NormalizedCover d upperRadius) (h15 : C.count=15)
    {p q : Fin 28} (hp : p∉unitBoundaryCells d) (hq : q∉unitBoundaryCells d)
    (pq : VoronoiAdjacent d p q) (hr : reached A p) : reached A q := by
  by_cases bp : p∈originalBlock A.root
  · exact Or.inr ⟨p,bp,pq⟩
  obtain ⟨z,hz,zp⟩ := hr.resolve_left bp
  exact Or.inl ((DiskCovering.N28.Lower.B15.CapSeparation.attached A h15 hn hz bp hp zp hq pq).symm ▸ hz)

private theorem along_owner (hn : NormalizedCover d upperRadius) (h15 : C.count=15)
    (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) (i : Fin C.count) {p q : Fin 28}
    (hp : p∉unitBoundaryCells d) (hq : q∉unitBoundaryCells d)
    (ap : VoronoiAdjacent d (C.owner i) p) (aq : VoronoiAdjacent d (C.owner i) q) :
    reached A p → reached A q := by
  let h := A.diagram.normalized
  let hhalf := A.diagram.radius_lt_half
  let L := Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.outerPath C h hhalf i
  let t (k : Fin L.length) := (L.vertex k).val
  have order {j : Fin C.count} (f : VoronoiFace d) (mi : C.owner i∈f.val) (mj : C.owner j∈f.val) (ne : i≠j) :
      j=C.next i ∨ j=Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev C i := by
    let e := finCongr h15
    have plus (a : Fin C.count) : e (C.next a)=e a+1 := by
      apply Fin.ext
      have size := congrArg (fun n : Nat => (a.val+1)%n) h15
      exact size
    have first := DiskCovering.N28.Lower.B15.OwnerChords.chord_step h15 free f (e.injective.ne ne)
      (by simpa [e] using mi) (by simpa [e] using mj)
    rcases first with fwd|rev
    · exact Or.inl (e.injective (fwd.trans (plus _).symm))
    · exact Or.inr (Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.eq_prev_of_next C (e.injective ((plus _).trans rev.symm)))
  have interior (k : Fin L.length) (k0 : 0<k.val) (kl : k.val+1<L.length) :
      t k∉unitBoundaryCells d := by
    intro ho
    obtain ⟨j,hj⟩ := (C.owner_range _).mp ho
    let l : Fin L.length := ⟨k.val+1,kl⟩
    obtain ⟨_,f,mi,mk,_⟩ := (activeLink_adj_iff _ _).mp ((L.adjacent k l).mpr (Or.inl rfl))
    have ni : i≠j := fun eq => (L.vertex k).prop.1 ((congrArg C.owner eq).trans hj)
    rcases order f mi (hj.symm ▸ mk) ni with en|ep
    · have eq : L.vertex k=Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.nextNeighbor C h hhalf i := Subtype.ext (hj.symm.trans (congrArg C.owner en))
      have pos := congrArg Fin.val (L.vertex.injective (eq.trans L.first_eq.symm))
      change k.val=0 at pos
      omega
    · have eq : L.vertex k=Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prevNeighbor C h hhalf i := Subtype.ext (hj.symm.trans (congrArg C.owner ep))
      have pos := congrArg Fin.val (L.vertex.injective (eq.trans L.last_eq.symm))
      change k.val=L.length-1 at pos
      omega
  have inside {k : Fin L.length} (notOwner : t k∉unitBoundaryCells d) : 0<k.val ∧ k.val+1<L.length := by
    have first : t ⟨0,by have := L.length_ge_two; omega⟩=C.owner (C.next i) := congrArg Subtype.val L.first_eq
    have last : t ⟨L.length-1,by have := L.length_ge_two; omega⟩=C.owner (Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev C i) :=
      congrArg Subtype.val L.last_eq
    have n0 : k.val≠0 := fun eq => notOwner ((congrArg t (Fin.ext eq) |>.trans first).symm ▸ C.owner_boundary _)
    have nL : k.val≠L.length-1 := fun eq => notOwner ((congrArg t (Fin.ext eq) |>.trans last).symm ▸ C.owner_boundary _)
    omega
  have both {a b : Fin L.length} (ab : a.val≤b.val) (a0 : 0<a.val) (bl : b.val+1<L.length) :
      reached A (t a) ↔ reached A (t b) := by
    have step (k : Nat) (lo : a.val≤k) (up : k+1≤b.val) :
        reached A (t ⟨k,by omega⟩) ↔ reached A (t ⟨k+1,by omega⟩) := by
      let j : Fin L.length := ⟨k,by omega⟩
      let l : Fin L.length := ⟨k+1,by omega⟩
      have ne := (activeLink_edge_sites h ((L.adjacent j l).mpr (Or.inl rfl))).2.2
      have z := interior j (by dsimp [j]; omega) (by dsimp [j]; omega)
      have w := interior l (by dsimp [l]; omega) (by dsimp [l]; omega)
      exact ⟨across A hn h15 z w ne,across A hn h15 w z ne.symm⟩
    have follow (k : Nat) (lo : a.val≤k) (up : k≤b.val) : reached A (t a) ↔ reached A (t ⟨k,by omega⟩) := by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases eq : a.val=k+1
        · exact (congrArg (fun v => reached A (t v)) (Fin.ext eq)).to_iff
        exact (ih (by omega) (by omega)).trans (step k (by omega) up)
    exact follow b.val ab le_rfl
  let jp := L.vertex.symm ⟨p,ap⟩
  let jq := L.vertex.symm ⟨q,aq⟩
  have px : t jp=p := congrArg Subtype.val (L.vertex.apply_symm_apply _)
  have qx : t jq=q := congrArg Subtype.val (L.vertex.apply_symm_apply _)
  obtain ⟨xp,xl⟩ := inside (px.symm ▸ hp)
  obtain ⟨yp,yl⟩ := inside (qx.symm ▸ hq)
  rw [←px,←qx]
  rcases le_total jp.val jq.val with le|le
  · exact (both le xp yl).mp
  · exact (both le yp xl).mpr

/-- Chordlessness connects the true interior portion of each boundary-owner
link. Consecutive such links share the original third label of their actual
boundary triangle. Consequently every site outside the central block is an
actual leaf attached to it. -/
theorem original (h15 : C.count=15) (hn : NormalizedCover d upperRadius)
    (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) (p : Fin 28) (hp : p∈interiorSites d)
    (outside : p∉originalBlock A.root) :
    ∃ z∈originalBlock A.root,VoronoiAdjacent d z p ∧
      ∀ w∈interiorSites d,VoronoiAdjacent d p w → w=z := by
  let O := unitBoundaryCells d
  have share (i : Fin C.count) : ∃ t,t∉O ∧ VoronoiAdjacent d (C.owner i) t ∧ VoronoiAdjacent d (C.owner (C.next i)) t := by
    let f := ordinary A i
    let t := tip A i
    have spec : t∈f.val ∧ t≠C.owner i ∧ t≠C.owner (C.next i) :=
      (exists_tip A i).choose_spec
    have first := ordinary_pair A i (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge] : C.owner i∈(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) i)
    have last := ordinary_pair A i (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge] : C.owner (C.next i)∈(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) i)
    refine ⟨t,?_,⟨spec.2.1.symm,f.witness,f.witness_mem hn.no_three_collinear _ first,
      f.witness_mem hn.no_three_collinear _ spec.1⟩,⟨spec.2.2.symm,f.witness,f.witness_mem hn.no_three_collinear _ last,
      f.witness_mem hn.no_three_collinear _ spec.1⟩⟩
    intro member
    apply (DiskCovering.N28.Lower.B15.OwnerChords.no_outer_triangle h15 free).false ⟨f,?_⟩
    rw [show f.val={C.owner i,C.owner (C.next i),t} from vertices A i]
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro (C.owner_boundary i) ⟨C.owner_boundary _,member⟩
  let Good (i : Fin C.count) := ∀ q,q∉O → VoronoiAdjacent d (C.owner i) q → reached A q
  have move {i} (good : Good i) : Good (C.next i) := by
    obtain ⟨t,ti,at0,at1⟩ := share i
    exact fun q qi aq => along_owner A hn h15 free _ ti qi at1 aq (good t ti at0)
  let s : Fin A.rim.size := ⟨0,by have := A.eight; omega⟩
  let v := A.rim.vertex s
  have vs : v∈shellSites d := (Finset.mem_inter.mp (A.rim.vertex_mem s)).2
  obtain ⟨vI,b,bo,near⟩ := Finset.mem_filter.mp vs
  obtain ⟨i,hi⟩ := (C.owner_range b).mp bo
  have initial : Good i := fun q qi aq => along_owner A hn h15 free i (mem_interiorSites.mp vI) qi
    (hi.symm ▸ near.symm) aq (Or.inl (Finset.mem_inter.mp (A.rim.vertex_mem s)).1)
  have advance (k : Nat) : Good (C.next^[k] i) := by
    induction k with
    | zero => exact initial
    | succ k ih => rw [Function.iterate_succ_apply']; exact move ih
  have allgood (j : Fin C.count) : Good j := by
    let m := j.val+C.count-i.val
    have eq : C.next^[m] i=j := by
      rw [show C.next=⇑(finRotate C.count) from funext (boundary_next_eq_finRotate C)]
      apply Fin.ext
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
      rw [show i.val+m=j.val+C.count by dsimp [m]; have := i.isLt; omega]
      simp [Nat.mod_eq_of_lt j.isLt]
    exact eq ▸ advance m
  have shell : p∈shellSites d := by
    by_contra h
    exact outside (A.deep (Finset.mem_sdiff.mpr ⟨hp,h⟩))
  obtain ⟨_,a,ao,ap⟩ := Finset.mem_filter.mp shell
  obtain ⟨j,jp⟩ := (C.owner_range a).mp ao
  obtain ⟨z,zQ,zp⟩ := (allgood j p (mem_interiorSites.mp hp) (jp.symm ▸ ap.symm)).resolve_left outside
  exact ⟨z,zQ,zp,fun w wi => DiskCovering.N28.Lower.B15.CapSeparation.attached A h15 hn zQ outside (mem_interiorSites.mp hp) zp (mem_interiorSites.mp wi)⟩

end
end DiskCovering.N28.Lower.B15.ExteriorLeaves
