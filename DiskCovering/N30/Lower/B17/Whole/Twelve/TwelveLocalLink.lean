module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOrder
public import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkMaxDegree

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLocalLink
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

/-- Consecutive sites of an actual wheel span the entire true link. Three-cycles
are real faces, all link vertices have degree two, and the link is connected. -/
theorem wheel_degree {v : Fin ((D).m)} (inside : v∈((D).interiorSites)) {k : ℕ} (start : Fin k)
    (p : Fin k→Fin ((D).m)) (inject : Function.Injective p)
    (opposite : ∀j : Fin k,(finRotate k).symm j≠finRotate k j)
    (spokes : ∀j,VoronoiAdjacent ((D).center) v (p j))
    (rim : ∀j,VoronoiAdjacent ((D).center) (p j) (p (finRotate k j))) :
    (neighbors ((D).center) v).card=k := by
  let V:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor ((D).center) v
  let G:=activeLink ((D).center) v
  let pt (j : Fin k) : V:=⟨p j,spokes j⟩
  let S:=Finset.univ.image pt
  let rot:=finRotate k
  have inj : Function.Injective pt := fun x y eq=>inject (congrArg Subtype.val eq)
  have edge (j : Fin k) : G.Adj (pt j) (pt (rot j)) := by
    obtain ⟨f,ff⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face ((D).normalizedCover)
      ((D).prepared.private_points) (spokes j) (rim j) (spokes (rot j)).symm
    refine (activeLink_adj_iff _ _).mpr ⟨fun eq=>(rim j).1 (congrArg Subtype.val eq),f,?_,?_,?_⟩ <;>
      rw [ff] <;> simp [pt, rot]
  have localNbr (j : Fin k) : G.neighborFinset (pt j)={pt (rot.symm j),pt (rot j)} := by
    have backward : G.Adj (pt j) (pt (rot.symm j)) := by
      simpa only [Equiv.apply_symm_apply] using (edge (rot.symm j)).symm
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u h
      rcases Finset.mem_insert.mp h with eq|mem
      · rw [eq];exact (G.mem_neighborFinset _ _).mpr backward
      · rw [Finset.mem_singleton.mp mem];exact (G.mem_neighborFinset _ _).mpr (edge j)
    · rw [G.card_neighborFinset_eq_degree,activeLink_degree_two ((D).normalizedCover) (mem_interiorSites.mp inside),
        Finset.card_pair (inj.ne (opposite j))]
  have includes (j : Fin k) : pt j∈S := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have complete (y : V) : y∈S := by
    by_contra outside
    obtain ⟨x,hx,w,hw,xw⟩:=DiskCovering.Geometry.FiniteComplex.FiniteLinkMaxDegree.exists_cross_edge G
      (activeLink_connected ((D).normalizedCover) (mem_interiorSites.mp inside)) S (includes start) outside
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx
    have nbr:=(G.mem_neighborFinset _ _).mpr xw
    rw [localNbr] at nbr
    rcases Finset.mem_insert.mp nbr with eq|mem
    · exact hw (eq.symm ▸ includes _)
    · exact hw ((Finset.mem_singleton.mp mem).symm ▸ includes _)
  have original : neighbors ((D).center) v=Finset.univ.image p := by
    ext u
    constructor
    · intro h
      obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (complete ⟨u,mem_neighbors.mp h⟩)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val eq⟩
    · intro h
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
      exact mem_neighbors.mpr (spokes j)
  rw [original,Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_fin]

theorem triangle_impossible {v : Fin ((D).m)} (inside : v∈((D).interiorSites))
    (p : Fin 3→Fin ((D).m)) (inject : Function.Injective p)
    (spokes : ∀j,VoronoiAdjacent ((D).center) v (p j))
    (rim : ∀j,VoronoiAdjacent ((D).center) (p j) (p (finRotate 3 j))) : False := by
  have three:=wheel_degree M inside 0 p inject (by decide) spokes rim
  have four:=interior_degree_at_least_four ((D).normalizedCover) ((D).prepared.private_points) v
    (mem_interiorSites.mp inside)
  omega

theorem two_wheels_impossible {u v : Fin ((D).m)} (ui : u∈((D).interiorSites)) (vi : v∈((D).interiorSites))
    (uv : VoronoiAdjacent ((D).center) u v) (p q : Fin 4→Fin ((D).m))
    (ip : Function.Injective p) (iq : Function.Injective q)
    (up : ∀j,VoronoiAdjacent ((D).center) u (p j))
    (p4 : ∀j,VoronoiAdjacent ((D).center) (p j) (p (finRotate 4 j)))
    (vq : ∀j,VoronoiAdjacent ((D).center) v (q j))
    (q4 : ∀j,VoronoiAdjacent ((D).center) (q j) (q (finRotate 4 j))) : False :=
  Classification.Quadrilateral.no_adjacent_four M ui vi
    (wheel_degree M ui 0 p ip (by decide) up p4)
    (wheel_degree M vi 0 q iq (by decide) vq q4) uv

variable (P : Data M.diagram.center (originalBlock M.root))

private theorem inside (i : Fin P.size) : P.vertex i∈((D).interiorSites) :=
  originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1

/-- These three rods belong to the actual outgoing SSO face. -/
theorem rim_triangle (i : Fin P.size) :
    VoronoiAdjacent ((D).center) (P.vertex i) (P.vertex (finRotate P.size i)) ∧
    VoronoiAdjacent ((D).center) (P.vertex i) (P.support i) ∧
    VoronoiAdjacent ((D).center) (P.vertex (finRotate P.size i)) (P.support i) := by
  have outside (j : Fin P.size) : P.vertex j≠P.support i := by
    intro eq
    exact mem_interiorSites.mp (inside M P j) (eq.symm ▸ P.support_outer i)
  have v := P.outside_vertices i
  have first : P.vertex i∈(P.outsideFace i).val := by rw [v];simp
  have second : P.vertex (finRotate P.size i)∈(P.outsideFace i).val := by rw [v];simp
  have third : P.support i∈(P.outsideFace i).val := by rw [v];simp
  exact ⟨Classification.ShortCaps.original_pair D (P.consecutive_ne ((D).normalizedCover) i) first second,
    Classification.ShortCaps.original_pair D (outside i) first third,Classification.ShortCaps.original_pair D (outside _) second third⟩

/-- The two flanks of a pure shell ear have distinct true support owners.
Otherwise its two SSO faces close the three-neighbor cycle at the ear tip. -/
theorem tip_switch (i : Fin P.size)
    (bridge : VoronoiAdjacent ((D).center)
      (P.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)) (P.vertex (finRotate P.size i))) :
    P.support (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)≠P.support i := by
  intro fixed
  let l:=P.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)
  let r:=P.vertex (finRotate P.size i)
  let o:=P.support i
  have before:=rim_triangle M P (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous,fixed] at before
  have after:=rim_triangle M P i
  have lr : l≠r:=bridge.1
  have lo : l≠o:=before.2.1.1
  have ro : r≠o:=after.2.2.1
  let p : Fin 3→Fin ((D).m):=![l,r,o]
  have inject : Function.Injective p := by
    intro a b eq
    fin_cases a <;> fin_cases b <;> simp_all [p]
  apply triangle_impossible M (inside M P i) p inject
  · intro a
    fin_cases a
    · exact before.1.symm
    · exact after.1
    · exact after.2.1
  · intro a
    fin_cases a
    · exact bridge
    · exact after.2.2
    · exact before.2.1.symm

theorem middle_four {z : Fin ((D).m)} (deep : z∈deepSites ((D).center)) (i : Fin P.size)
    (left : VoronoiAdjacent ((D).center) z (P.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)))
    (middle : VoronoiAdjacent ((D).center) z (P.vertex i))
    (right : VoronoiAdjacent ((D).center) z (P.vertex (finRotate P.size i)))
    (held : P.support (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)=P.support i) :
    (neighbors ((D).center) (P.vertex i)).card=4 := by
  let l:=P.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)
  let r:=P.vertex (finRotate P.size i)
  let o:=P.support i
  have before:=rim_triangle M P (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous,held] at before
  have after:=rim_triangle M P i
  have lr : l≠r:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous_ne_next P i
  have lo : l≠o:=before.2.1.1
  have ro : r≠o:=after.2.2.1
  have zo : z≠o := by
    intro eq
    exact mem_interiorSites.mp (Finset.mem_sdiff.mp deep).1 (eq.symm ▸ P.support_outer i)
  have zl : z≠l := left.1
  have zr : z≠r := right.1
  let p : Fin 4→Fin ((D).m):=![l,z,r,o]
  have inject : Function.Injective p := by
    intro a b eq
    fin_cases a <;> fin_cases b <;> simp_all [p]
  apply wheel_degree M (inside M P i) 0 p inject (by decide)
  · intro a
    fin_cases a
    · exact before.1.symm
    · exact middle.symm
    · exact after.1
    · exact after.2.1
  · intro a
    fin_cases a
    · exact left.symm
    · exact right
    · exact after.2.2
    · exact before.2.1.symm

/-- Four consecutive deep-neighbor shells cannot have all three intervening rim
edges supported by one owner. Both interior shells would have degree four. -/
theorem no_four_near {z : Fin ((D).m)} (deep : z∈deepSites ((D).center)) (i : Fin P.size)
    (a : VoronoiAdjacent ((D).center) z (P.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)))
    (b : VoronoiAdjacent ((D).center) z (P.vertex i))
    (c : VoronoiAdjacent ((D).center) z (P.vertex (finRotate P.size i)))
    (d : VoronoiAdjacent ((D).center) z (P.vertex (finRotate P.size (finRotate P.size i))))
    (first : P.support (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)=P.support i)
    (second : P.support i=P.support (finRotate P.size i)) : False := by
  have one:=middle_four M P deep i a b c first
  let j:=finRotate P.size i
  have prev : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P j=i := (finRotate P.size).symm_apply_apply i
  have two:=middle_four M P deep j (by rw [prev];exact b) c d (by rw [prev];exact second)
  exact Classification.Quadrilateral.no_adjacent_four M (inside M P i) (inside M P j) one two (rim_triangle M P i).1

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLocalLink
