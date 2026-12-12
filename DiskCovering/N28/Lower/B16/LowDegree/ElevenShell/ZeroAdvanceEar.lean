module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus

@[expose] public section

/-! A consecutive original shell ear with zero owner advance would give a
closed triangle in the actual link of its tip. -/
namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.CentralPatch.CentralPatchBoundary Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.InteriorVoronoiDegree

noncomputable section

private theorem triangle_link_degree {n : Nat} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {x a b d : Fin n}
    (hx : x ∉ unitBoundaryCells c) (hxa : x ≠ a) (hxb : x ≠ b) (hxd : x ≠ d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (f g k : VoronoiFace c)
    (hf : f.val = {x,a,b}) (hg : g.val = {x,a,d}) (hk : k.val = {x,b,d}) :
    (neighbors c x).card = 3 := by
  classical
  have edge (p : VoronoiFace c) {u v : Fin n} (hdiff : u ≠ v) (hu : u ∈ p.val) (hv : v ∈ p.val) :
      VoronoiAdjacent c u v := ⟨hdiff, p.witness, p.witness_mem h.no_three_collinear _ hu,
        p.witness_mem h.no_three_collinear _ hv⟩
  let G := activeLink c x
  let A : Neighbor c x := ⟨a, edge f hxa (by simp [hf]) (by simp [hf])⟩
  let B : Neighbor c x := ⟨b, edge f hxb (by simp [hf]) (by simp [hf])⟩
  let D : Neighbor c x := ⟨d, edge g hxd (by simp [hg]) (by simp [hg])⟩
  have hAB : A ≠ B := fun he => hab (congrArg Subtype.val he)
  have hAD : A ≠ D := fun he => had (congrArg Subtype.val he)
  have hBD : B ≠ D := fun he => hbd (congrArg Subtype.val he)
  have link (u v : Neighbor c x) (p : VoronoiFace c) (hne : u ≠ v)
      (hv : p.val = {x,u.val,v.val}) : G.Adj u v :=
    (activeLink_adj_iff u v).mpr ⟨hne,p,by simp [hv],by simp [hv],by simp [hv]⟩
  have ab := link A B f hAB hf
  have ad := link A D g hAD hg
  have bd := link B D k hBD hk
  have exact_neighbors {u v w : Neighbor c x} (uv : G.Adj u v) (uw : G.Adj u w) (vw : v ≠ w) :
      G.neighborFinset u = {v,w} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (G.mem_neighborFinset _ _).mpr uv
      · rw [Finset.mem_singleton.mp hi]
        exact (G.mem_neighborFinset _ _).mpr uw
    · rw [G.card_neighborFinset_eq_degree, activeLink_degree_two h hx u]
      simp [vw]
  let S : Finset (Neighbor c x) := {A,B,D}
  have closed {u v : Neighbor c x} (hu : u ∈ S) (uv : G.Adj u v) : v ∈ S := by
    have hm := (G.mem_neighborFinset _ _).mpr uv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · rw [exact_neighbors ab ad hBD] at hm
      exact Or.inr (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hm)
    · rw [exact_neighbors ab.symm bd hAD] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.imp_right Or.inr
    · rw [exact_neighbors ad.symm bd.symm hAB] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.imp_right Or.inl
  have walk {u v : Neighbor c x} (p : G.Walk u v) (hu : u ∈ S) : v ∈ S := by
    induction p with
    | nil => exact hu
    | cons edge _ ih => exact ih (closed hu edge)
  have all (v : Neighbor c x) : v ∈ S := by
    obtain ⟨p⟩ := (activeLink_connected h hx).preconnected A v
    exact walk p (by simp [S])
  have exact_sites : neighbors c x = {a,b,d} := by
    ext i
    constructor
    · intro hi
      let I : Neighbor c x := ⟨i, mem_neighbors.mp hi⟩
      have hI := all I
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hI ⊢
      exact hI.imp (congrArg Subtype.val) (Or.imp (congrArg Subtype.val) (congrArg Subtype.val))
    · intro hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      apply mem_neighbors.mpr
      rcases hi with rfl | rfl | rfl
      · exact A.property
      · exact B.property
      · exact D.property
  rw [exact_sites]
  simp [hab,had,hbd]

private theorem consecutive_fin {i : Fin 11} : (i+1)+1 = i+2 := by rw [add_assoc]; rfl

private theorem same_support_of_zero (i : Fin 11) (hzero : OriginalAnnulus.advance (i+1) = 0) :
    OriginalAnnulus.outgoing (i+1) = OriginalAnnulus.outgoing i := by
  exact (show ∀ j : Fin 11, OriginalAnnulus.advance (j+1) = 0 →
    OriginalAnnulus.outgoing (j+1) = OriginalAnnulus.outgoing j from by decide +kernel) i hzero

/-- A zero-advance ear would leave the tip with exactly three actual neighbors. -/
theorem zero_advance_ear_degree {n : Nat} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} {C : BoundaryCycle c} {D : Data c Q}
    {ownerPos : Fin 16 ≃ Fin C.count} {rimPos : Fin 11 ≃ Fin D.size}
    (L : OriginalAnnulus.Layout ownerPos rimPos) (i : Fin 11)
    (hzero : OriginalAnnulus.advance (i+1) = 0) (f : VoronoiFace c)
    (hf : f.val = {D.vertex (rimPos i), D.vertex (rimPos (i+1)), D.vertex (rimPos (i+2))}) :
    (neighbors c (D.vertex (rimPos (i+1)))).card = 3 := by
  let a := D.vertex (rimPos i)
  let x := D.vertex (rimPos (i+1))
  let b := D.vertex (rimPos (i+2))
  let d := C.owner (ownerPos (OriginalAnnulus.outgoing i))
  let g := D.outsideFace (rimPos i)
  let k := D.outsideFace (rimPos (i+1))
  have hidx {j l : Fin 11} (hne : j ≠ l) : D.vertex (rimPos j) ≠ D.vertex (rimPos l) :=
    D.vertex.injective.ne (rimPos.injective.ne hne)
  have hnot {j : Fin 11} : D.vertex (rimPos j) ≠ d := by
    intro he
    exact OriginalAnnulus.rim_not_boundary D (rimPos j) (he.symm ▸ C.owner_boundary _)
  have hxa : x ≠ a := hidx (by intro e; have hv := congrArg Fin.val e; simp [Fin.val_add] at hv; omega)
  have hxb : x ≠ b := hidx (by intro e; have hv := congrArg Fin.val e; simp [Fin.val_add] at hv; omega)
  have hab : a ≠ b := hidx (by intro e; have hv := congrArg Fin.val e; simp [Fin.val_add] at hv; omega)
  have left : g.val = {a,d,x} := OriginalAnnulus.shellFace L i
  have right : k.val = {x,d,b} := by
    simpa only [k,x,d,b,consecutive_fin,same_support_of_zero i hzero] using OriginalAnnulus.shellFace L (i+1)
  have reord (u v w : Fin n) : ({u,v,w} : Finset (Fin n)) = {v,u,w} := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  apply triangle_link_degree h (OriginalAnnulus.rim_not_boundary D _) hxa hxb hnot hab hnot hnot f g k
  · exact hf.trans (reord a x b)
  · rw [left]
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [right]
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- The degree lower bound from actual private witnesses rules out the ear. -/
theorem no_zero_advance_ear {n : Nat} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (hp : PrivateWitnesses c r)
    {Q : Finset (Fin n)} {C : BoundaryCycle c} {D : Data c Q}
    {ownerPos : Fin 16 ≃ Fin C.count} {rimPos : Fin 11 ≃ Fin D.size}
    (L : OriginalAnnulus.Layout ownerPos rimPos) (i : Fin 11)
    (hzero : OriginalAnnulus.advance (i+1) = 0) (f : VoronoiFace c)
    (hf : f.val = {D.vertex (rimPos i), D.vertex (rimPos (i+1)), D.vertex (rimPos (i+2))}) :
    False := by
  have hl := interior_degree_at_least_four h hp (D.vertex (rimPos (i+1)))
    (OriginalAnnulus.rim_not_boundary D _)
  have hu := zero_advance_ear_degree h L i hzero f hf
  omega

end
end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell
