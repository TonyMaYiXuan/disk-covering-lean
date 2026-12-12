module

public import DiskCovering.N28.Lower.Minimality.OneLinkPrice16
meta import DiskCovering.N28.Lower.Minimality.OneLinkPrice16

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.FiveStar.Shallow16
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation DiskCovering.N28.Lower.Minimality.TwoSideCapacity DiskCovering.N28.Lower.Minimality.OwnerEdgeTax Classification.OwnerCycleRotation Classification.ActualCentral B16.Classification.ActualCentral
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Minimality.ThreeFan (Perimeter)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {σ : ℝ} {C : BoundaryCycle d}

private theorem outside_indices : ∀ k∈unused, k≠0 ∧ k≠1 ∧ k+1≠0 ∧ k+1≠1 := by native_decide
private theorem thirteen : unused.card=13 := by decide +kernel

/-- At a once-advancing actual shell vertex, the unique marked link side
has consecutive owner endpoints. Its opposite-side neighbors cannot meet
any of the thirteen perimeter edges disjoint from those two endpoints. -/
theorem zero_of_five (A : Frame d σ C) (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ)
    (hp : PrivateWitnesses d σ) (h16 : C.count=16) (no : IsEmpty (OwnerFace d))
    (hQ : originalBlock A.root=interiorSites d) (s : Fin A.rim.size)
    (h5 : (neighbors d (A.rim.vertex s)).card=5) : A.advance s=0 := by
  by_contra ne
  let x := A.rim.vertex s
  have hi : x∉unitBoundaryCells d :=
    mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem s)).1)
  let R := DiskCovering.N28.Lower.Minimality.ThreeFan.perimeter A hn h16 no
  obtain ⟨S⟩ := exists_star_of_count hn hi h5
  have bound := at_most_one S hn hs hp hi h5 h16 R
  have n := advance_le_marked A hn hs hp h16 R no hQ s h5 S
  have g1 : A.advance s=1 := by omega
  obtain ⟨b,marked⟩ := Finset.card_eq_one.mp (show (S.marked C).card=1 by omega)
  have bm : b∈S.marked C := by simp [marked]
  obtain ⟨a,ha⟩ := marked_owner (hB:=h16) S ⟨b,bm⟩
  let e := shifted h16 a
  let q := finCongr h16.symm
  let p := e.trans q.symm
  let o (j : Fin 16) := C.owner (e j)
  have e0 : e 0=q a := by simp [e,q,shifted]
  have next (j : Fin 16) : C.next (e j)=e (j+1) := next_shift h16 a j
  have pair : (o 0,o 1)=S.side b := by
    change (C.owner (e 0),C.owner (e 1))=_
    rw [show e 1=C.next (e 0) by simpa using (next 0).symm,e0]
    exact ha
  have u0 : o 0=S.vertex b := congrArg Prod.fst pair
  have u1 : o 1=S.vertex (b+1) := congrArg Prod.snd pair
  let near := Finset.univ.image (A.ownerAt hQ s)
  have ncard : near.card≤2 := by
    have h := Finset.card_image_le (s:=Finset.univ) (f:=A.ownerAt hQ s)
    simpa [near,g1] using h
  have inN {j : Fin C.count} {z : Fin 5} (hv : C.owner j=S.vertex z) : j∈near := by
    have near : C.owner j ∈ neighbors d (A.rim.vertex s) ∩ unitBoundaryCells d :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr (hv.symm ▸ (S.actual.link z).property),C.owner_boundary _⟩
    rw [(B16.Classification.ActualCentral.Frame.owner_neighbors A) hQ s] at near
    obtain ⟨l,_,e⟩ := Finset.mem_image.mp near
    exact Finset.mem_image.mpr ⟨l,Finset.mem_univ _,C.owner_injective e⟩
  have distinct : e 0≠e 1 := e.injective.ne (by decide)
  have whole : near={e 0,e 1} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact inN u0
      · exact inN u1
    · simpa [distinct] using ncard
  have avoid (j : Fin 16) (h0 : j≠0) (h1 : j≠1) (l : Fin 5) : o j≠S.vertex l := by
    intro eq
    have ov := inN (j:=e j) eq
    rw [whole] at ov
    simp only [Finset.mem_insert,Finset.mem_singleton] at ov
    exact ov.elim (fun h => h0 (e.injective h)) (fun h => h1 (e.injective h))
  let T := unused.map p.toEmbedding
  have atP (j : Fin 16) : q (p j)=e j := q.apply_symm_apply _
  have normal (j : Fin 16) : (o j,o (j+1))∈sides (R.face (p j)) := by
    have h := R.edge (p j)
    change (C.owner (q (p j)),C.owner (C.next (q (p j))))∈_ at h
    rwa [atP,next] at h
  have free (j : Fin 16) (hj : j∈unused) : Free S hn R (p j) := by
    obtain ⟨h0,h1,h2,h3⟩ := outside_indices j hj
    obtain ⟨v,K⟩ := corner_of_edge hn (R.face (p j)) (normal j)
    have nv (l : Fin 5) (hl : S.vertex l∈(R.face (p j)).val) : S.vertex l=v := by
      rw [K.vertices] at hl
      simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      exact (hl.resolve_left (avoid j h0 h1 l).symm).resolve_left (avoid (j+1) h2 h3 l).symm
    constructor
    · intro hf
      obtain ⟨z,_,eq⟩ := Finset.mem_map.mp hf
      have h := normal j
      rw [←eq,(S.corner z).edges] at h
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
      have nx (k : Fin 16) : o k≠x := fun eq => hi (eq ▸ C.owner_boundary _)
      rcases h with h|h|h
      · exact nx _ h.1
      · exact avoid j h0 h1 z h.1
      · exact nx _ h.2
    · intro z eq
      have edge := S.back_edge C hn z
      rw [←eq] at edge
      obtain ⟨w,W⟩ := corner_of_edge hn _ edge
      have hT : S.vertex z.val∈(R.face (p j)).val := by
        simp only [W.vertices,Finset.mem_insert,Finset.mem_singleton]
        exact Or.inr (Or.inl rfl)
      have hS : S.vertex (z.val+1)∈(R.face (p j)).val := by
        simp only [W.vertices,Finset.mem_insert,Finset.mem_singleton]
        exact Or.inl rfl
      exact (S.corner z.val).ab ((nv _ hT).trans (nv _ hS).symm)
  have sumT : (∑ j∈T,ownerZ C (q j))=∑ j∈unused,ownerZ C (e j) := by
    rw [Finset.sum_map]
    simp only [Equiv.coe_toEmbedding,atP]
  have zB : S.z b=ownerZ C (e 0) := by
    change sqDist (point (d (S.vertex b))) (point (d (S.vertex (b+1))))=
      sqDist (point (d (o 0))) (point (d (C.owner (C.next (e 0)))))
    rw [next]
    simp only [zero_add,←u0,←u1,o]
  have cf := face_count C hn (by norm_num [upperRadius,upperRadiusQ])
  have f36 : (voronoiFaces d).card=36 := by omega
  have core : (∑ j,value (S.face j))≤0+κ*∑ j,S.z j := by
    have h := S.weighted hn (m:=3441/10000) (by norm_num) le_rfl
    norm_num [κ] at h ⊢
    exact h
  have budget := general_budget S hn hs hp hi h5 f36 R T (fun j hj => by
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
      exact free k hk) κ μ fee oneCap 0 core (fun he => one_side hn he)
  have cardT : T.card=13 := by simpa [T] using thirteen
  change (∑ a,ownerCost C a)+(T.card:ℝ)*fee-μ*(∑ a∈T,ownerZ C (q a))-
      κ*(∑ j∈S.marked C,S.z j)≤_ at budget
  rw [marked,Finset.card_singleton,Finset.sum_singleton,zB,sumT,cardT] at budget
  have strict := one_link_price hn h16 a
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at budget
  dsimp only [e] at budget
  linarith only [budget,strict]

end
end DiskCovering.N28.Lower.Minimality.FiveStar.Shallow16
