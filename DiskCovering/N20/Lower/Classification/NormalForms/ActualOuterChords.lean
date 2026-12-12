module

public import DiskCovering.N20.Lower.Classification.NormalForms.CapGeometry
public import DiskCovering.N20.Lower.Classification.ActualOrdered
public import DiskCovering.N20.Lower.Classification.SupportedCycle.ActualCoreState

@[expose] public section

/-! Actual outer chords have the short index spans used in cap extraction.
The four rods are made from the two true responsibility endpoints and one
common original Voronoi face witness. No cap or fan presentation is assumed.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms.ActualOuterChords
open Geometry.Basic (length length_le_of_sq_le sqNorm vsub)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.LiteralTransport DiskCovering.N20.Lower.Classification.AngularGeometry DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry Residual.Forest DiskCovering.N20.Lower.Classification.SupportedCycle
noncomputable section

theorem network_chord_four_rods {n F : ℕ} {G : Network 20 (n+1) F} {r : ℝ}
    (x : OrderedRealization G r) (hn : 11 ≤ n ∧ n ≤ 13) (hr : 0 ≤ r)
    (i j : Fin (n+1)) (d : ℕ) (hj : j.val=(i.val+d)%(n+1))
    (f : Fin F) (s t : Fin 3)
    (hleft : G.face f s=G.owner i) (hright : G.face f t=G.owner j) :
    length (vsub (boundaryPoint (lift x.angles ((i.val : ℤ)-1)))
      (boundaryPoint (lift x.angles ((i.val : ℤ)+(d : ℤ))))) ≤ 4*r := by
  let previous : Fin (n+1) := ⟨(((i.val : ℤ)-1)%(n+1 : ℕ)).toNat,
    residue_lt hn ((i.val : ℤ)-1)⟩
  have hp : finRotate (n+1) previous=i := by
    apply Fin.ext
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    have hi := i.isLt
    change ((((i.val : ℤ)-1)%(n+1 : ℕ)).toNat+1)%(n+1)=i.val
    rcases hn with ⟨hl,hh⟩
    interval_cases n <;> omega
  have hq : ((((i.val : ℤ)+(d : ℤ))%(n+1 : ℕ)).toNat)=j.val := by
    have hi := i.isLt
    rcases hn with ⟨hl,hh⟩
    interval_cases n <;> omega
  have hanchorLeft : boundaryPoint (lift x.angles ((i.val : ℤ)-1))=
      x.realization.anchor previous := by
    rw [boundary_lift]
    change boundaryPoint (phase x.angles previous.val)=_
    rw [phase_fin,← x.anchors]
  have hanchorRight : boundaryPoint (lift x.angles ((i.val : ℤ)+(d : ℤ)))=
      x.realization.anchor j := by
    rw [boundary_lift,hq,phase_fin,← x.anchors]
  rw [hanchorLeft,hanchorRight]
  have hlen {p q : Point} (h : sqDist p q ≤ r^2) : length (vsub p q) ≤ r :=
    length_le_of_sq_le hr (show sqNorm (vsub p q) ≤ r^2 from h)
  have h1 := hlen (x.realization.right_rod previous)
  rw [hp] at h1
  have h2 := hlen (x.realization.face_rod f s)
  have h3 := hlen (x.realization.face_rod f t)
  rw [hleft] at h2
  rw [hright] at h3
  have h4 := hlen (x.realization.left_rod j)
  have ht1 := point_distance_triangle (x.realization.anchor previous)
    (x.realization.center (G.owner i)) (x.realization.anchor j)
  have ht2 := point_distance_triangle (x.realization.center (G.owner i))
    (x.realization.witness f) (x.realization.anchor j)
  have ht3 := point_distance_triangle (x.realization.witness f)
    (x.realization.center (G.owner j)) (x.realization.anchor j)
  rw [point_distance_comm (x.realization.center (G.owner i)) (x.realization.witness f)] at ht2
  rw [point_distance_comm (x.realization.center (G.owner j)) (x.realization.anchor j)] at ht3
  linarith

theorem network_chord_span {n F : ℕ} {G : Network 20 (n+1) F} {r : ℝ}
    (x : OrderedRealization G r) (hn : 11 ≤ n ∧ n ≤ 13)
    (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (i j : Fin (n+1)) (d : ℕ) (hj : j.val=(i.val+d)%(n+1)) (hd : 2*d ≤ n+1)
    (hface : ∃ f : Fin F,∃ s t : Fin 3,G.face f s=G.owner i ∧ G.face f t=G.owner j) :
    d ≤ (n+1)-11 := by
  obtain ⟨f,s,t,hs,ht⟩ := hface
  have hpath := network_chord_four_rods x hn hr i j d hj f s t hs ht
  exact (outer_chord_span x.angles hn x.ordered (i.val : ℤ) d hd hr hrU hpath).1

private theorem exists_slot {m : ℕ} {center : Fin m → Point}
    (f : ActualFace center) (v : Fin m) (hv : v ∈ f.val) : ∃ s : Fin 3,f.labels s=v := by
  rcases (f.mem_iff_labels v).1 hv with h | h | h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩

theorem actual_network_chord_face {R : ℝ} (D : Data R) (hRU : R ≤ radiusUpper)
    {n : ℕ} (h20 : D.prepared.m=20) (hB : D.cycle.count=n+1)
    (i j : Fin (n+1))
    (hadj : VoronoiAdjacent D.prepared.center
      (D.cycle.owner (LiteralTransport.Actual.ownerIndex D hB i))
      (D.cycle.owner (LiteralTransport.Actual.ownerIndex D hB j))) :
    ∃ f : Fin D.prepared.toPreparedCover.faces.card,∃ s t : Fin 3,
      (LiteralTransport.Actual.networkAt D h20 hB).face f s=(LiteralTransport.Actual.networkAt D h20 hB).owner i ∧
      (LiteralTransport.Actual.networkAt D h20 hB).face f t=(LiteralTransport.Actual.networkAt D h20 hB).owner j := by
  let M := D.boundaryModel hRU
  obtain ⟨q,hiq,hjq⟩ := M.actualLink_edge_has_face
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three _ _ hadj
  rw [q.linkTriangle_vertices] at hiq hjq
  obtain ⟨s,hs⟩ := exists_slot q _ hiq
  obtain ⟨t,ht⟩ := exists_slot q _ hjq
  obtain ⟨f,hf⟩ := (LiteralTransport.Actual.faceIndex_bijective D).2 q
  refine ⟨f,s,t,?_,?_⟩
  · change Fin.cast h20 ((LiteralTransport.Actual.faceIndex D f).labels s)=
      Fin.cast h20 (D.cycle.owner (LiteralTransport.Actual.ownerIndex D hB i))
    rw [hf,hs]
  · change Fin.cast h20 ((LiteralTransport.Actual.faceIndex D f).labels t)=
      Fin.cast h20 (D.cycle.owner (LiteralTransport.Actual.ownerIndex D hB j))
    rw [hf,ht]

/-- The needed cap bound for the literal actual boundary owner labels. -/
theorem actual_outer_chord_span {R : ℝ} {D : Data R} (E : GuardedCycle D)
    (hRU : R ≤ radiusUpper) (i j : Fin D.cycle.count)
    (hadj : VoronoiAdjacent D.prepared.center (D.cycle.owner i) (D.cycle.owner j))
    (d : ℕ) (hj : j.val=(i.val+d)%D.cycle.count) (hd : 2*d ≤ D.cycle.count) :
    d ≤ D.cycle.count-11 := by
  let n := D.cycle.count-1
  have hn : 11 ≤ n ∧ n ≤ 13 := by
    have := D.owners_lower
    have := D.owners_upper
    dsimp [n]
    omega
  have hB : D.cycle.count=n+1 := by have := D.owners_lower; dsimp [n]; omega
  have h20 : D.prepared.m=20 := (E.count_twenty hRU).1
  let i' : Fin (n+1) := Fin.cast hB i
  let j' : Fin (n+1) := Fin.cast hB j
  have hiCast : LiteralTransport.Actual.ownerIndex D hB i'=i := Fin.ext rfl
  have hjCast : LiteralTransport.Actual.ownerIndex D hB j'=j := Fin.ext rfl
  have ha : VoronoiAdjacent D.prepared.center
      (D.cycle.owner (LiteralTransport.Actual.ownerIndex D hB i'))
      (D.cycle.owner (LiteralTransport.Actual.ownerIndex D hB j')) := by rwa [hiCast,hjCast]
  let x := LiteralTransport.Actual.orderedRealizationAt D hRU h20 hB
  have hface := actual_network_chord_face D hRU h20 hB i' j' ha
  have hspan := network_chord_span x hn D.workingRadius_pos.le
    (D.below_ceiling.trans_le hRU).le i' j' d (by simpa [i',j',hB] using hj)
    (by simpa [hB] using hd) hface
  simpa [hB] using hspan

theorem shorter_index_orientation {B : ℕ} (hB : 12 ≤ B ∧ B ≤ 14)
    (i j : Fin B) (hij : i ≠ j) :
    ∃ p q : Fin B,∃ d : ℕ,
      ((p=i ∧ q=j) ∨ (p=j ∧ q=i)) ∧
      1 ≤ d ∧ 2*d ≤ B ∧ q.val=(p.val+d)%B := by
  have modular {m a b : ℕ} (hm : 12 ≤ m ∧ m ≤ 14) (ha : a < m) (hb : b < m)
      (hne : a ≠ b) :
      let d := (b+m-a)%m
      1 ≤ d ∧ b=(a+d)%m ∧ a=(b+(m-d))%m := by
    dsimp
    obtain ⟨hl,hu⟩ := hm
    interval_cases m <;> omega
  let d := (j.val+B-i.val)%B
  obtain ⟨hpositive,hforward,hback⟩ := modular hB i.isLt j.isLt (fun h => hij (Fin.ext h))
  have hsmall : d < B := Nat.mod_lt _ (by omega)
  by_cases hh : 2*d ≤ B
  · exact ⟨i,j,d,Or.inl ⟨rfl,rfl⟩,hpositive,hh,hforward⟩
  · exact ⟨j,i,B-d,Or.inr ⟨rfl,rfl⟩,by omega,by omega,hback⟩

/-- Every genuine nonboundary BB chord cuts off at most two intermediate
owners. Its orientation is the actual shorter cyclic owner path. -/
theorem actual_outer_chord_short {R : ℝ} {D : Data R} (E : GuardedCycle D)
    (hRU : R ≤ radiusUpper) (i j : Fin D.cycle.count) (hij : i ≠ j)
    (hadj : VoronoiAdjacent D.prepared.center (D.cycle.owner i) (D.cycle.owner j)) :
    ∃ p q : Fin D.cycle.count,∃ d : ℕ,
      ((p=i ∧ q=j) ∨ (p=j ∧ q=i)) ∧
      1 ≤ d ∧ d ≤ D.cycle.count-11 ∧ q.val=(p.val+d)%D.cycle.count := by
  obtain ⟨p,q,d,hpq,hd,hhalf,hq⟩ := shorter_index_orientation
    ⟨D.owners_lower,D.owners_upper⟩ i j hij
  have ha : VoronoiAdjacent D.prepared.center (D.cycle.owner p) (D.cycle.owner q) := by
    rcases hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hadj
    · exact ⟨hadj.1.symm,hadj.2.choose,hadj.2.choose_spec.2,hadj.2.choose_spec.1⟩
  exact ⟨p,q,d,hpq,hd,actual_outer_chord_span E hRU p q ha d hq hhalf,hq⟩

end
end DiskCovering.N20.Lower.Classification.NormalForms.ActualOuterChords
