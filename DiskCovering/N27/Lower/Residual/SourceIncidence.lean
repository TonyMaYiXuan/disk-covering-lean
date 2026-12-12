module

public import DiskCovering.N27.Lower.Residual.CompetitorGeometry
public import DiskCovering.N27.Lower.Residual.Transport
public import DiskCovering.N27.Lower.Classification.Bundle00

@[expose] public section

/-!
# Actual graph maps, including two-site and one-site hub images

Only equality of physical labels and actual Voronoi adjacency are assumed by
`GeneralIncidence`. The minimum-cover three-cycle theorem constructs a common
point when three distinct sites occur. Repeated labels use an actual old cell
or an actual two-cell intersection. The point is chosen once per source hub.

The existing pure `PhysicalMap.check` is also supported. Its usual midpoint
placement supplies the rod bounds. For clique augmentation we additionally
use a common nearest-cell point on the SAME pair of physical labels: a
midpoint need not itself lie in both nearest cells, so it cannot be substituted
into the actual three-cycle argument.
-/
namespace DiskCovering.N27.Lower.Residual.SourceIncidence
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Residual.CompetitorGeometry
noncomputable section
variable {R : ℝ} {n : ℕ} (C : ActualCompetitor R)

def Related (a b : Fin C.siteCount) : Prop :=
  a = b ∨ VoronoiAdjacent C.centers a b

theorem related_self (a : Fin C.siteCount) : Related C a a := Or.inl rfl

theorem related_symm {a b : Fin C.siteCount} (h : Related C a b) : Related C b a := by
  rcases h with h | ⟨hne,p,ha,hb⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨hne.symm,p,hb,ha⟩

theorem own_cell (a : Fin C.siteCount) : VoronoiCell C.centers a (C.centers a) := by
  refine ⟨C.prepared.normalized a, ?_⟩
  intro b
  simp [sqDist]
  positivity

theorem pair_common_cell {a b : Fin C.siteCount} (h : Related C a b) :
    ∃ p, VoronoiCell C.centers a p ∧ VoronoiCell C.centers b p := by
  rcases h with h | ⟨_,p,ha,hb⟩
  · subst b
    exact ⟨C.centers a,own_cell C a,own_cell C a⟩
  · exact ⟨p,ha,hb⟩

/-- Actual adjacency, not three unrelated short edges, supplies the common
cell. The two equality branches are essential for coalesced source labels. -/
theorem triple_common_cell {a b c : Fin C.siteCount}
    (hab : Related C a b) (hbc : Related C b c) (hca : Related C c a) :
    ∃ p, VoronoiCell C.centers a p ∧ VoronoiCell C.centers b p ∧
      VoronoiCell C.centers c p := by
  by_cases eab : a = b
  · obtain ⟨p,hb,hc⟩ := pair_common_cell C hbc
    exact ⟨p,by simpa only [eab] using hb,hb,hc⟩
  by_cases ebc : b = c
  · obtain ⟨p,ha,hb⟩ := pair_common_cell C hab
    exact ⟨p,ha,hb,by simpa only [← ebc] using hb⟩
  by_cases eca : c = a
  · obtain ⟨p,ha,hb⟩ := pair_common_cell C hab
    exact ⟨p,ha,hb,by simpa only [eca] using ha⟩
  obtain ⟨f,hf⟩ := C.clique_has_actual_face
    (hab.resolve_left eab) (hbc.resolve_left ebc) (hca.resolve_left eca)
  refine ⟨C.faceWitness f,C.faceWitness_nearest f ?_,
    C.faceWitness_nearest f ?_,C.faceWitness_nearest f ?_⟩ <;> simp [hf]

theorem image_common_cell (image : Fin 3 → Fin C.siteCount)
    (h : ∀ a b, Related C (image a) (image b)) :
    ∃ p, ∀ j, VoronoiCell C.centers (image j) p := by
  obtain ⟨p,h0,h1,h2⟩ := triple_common_cell C (h 0 1) (h 1 2) (h 2 0)
  refine ⟨p,?_⟩
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- A finite graph realization may identify source labels. It must bind
each required arm and each hub's complete image on the SAME actual sites.
No real angle, distance, energy, or library-coverage assertion is a field. -/
structure GeneralIncidence (hcount : C.ownerCycle.count = n+1) (d : Data) where
  center : ℕ → Fin C.siteCount
  image : ℕ → Fin 3 → Fin C.siteCount
  clique : ∀ f a b, Related C (image f a) (image f b)
  arm_binding : ∀ e : d.Rod, d.Required e →
    match d.geometry.rods.get e with
    | (.anchor i,v) => ∃ j : Fin (n+1), i=j.val ∧
        (center v=owner C hcount j ∨ center v=owner C hcount (SourcePathDomain.Cyclic.next j))
    | (.face f,v) => ∃ j : Fin 3, center v=image f j

namespace GeneralIncidence
variable {C} {hcount : C.ownerCycle.count = n+1} {d : Data}

def witness (I : GeneralIncidence C hcount d) (f : ℕ) : Point :=
  Classical.choose (image_common_cell C (I.image f) (I.clique f))

theorem witness_cells (I : GeneralIncidence C hcount d) (f : ℕ) (j : Fin 3) :
    VoronoiCell C.centers (I.image f j) (I.witness f) :=
  Classical.choose_spec (image_common_cell C (I.image f) (I.clique f)) j

def toIncidence (I : GeneralIncidence C hcount d) : DiskCovering.N27.Lower.Residual.CompetitorGeometry.Incidence C hcount d where
  center := I.center
  witness := I.witness
  arm_binding := by
    intro e he
    have hb := I.arm_binding e he
    rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
    cases hub with
    | anchor i => simpa only [hr] using hb
    | face f =>
        have hv : ∃ j : Fin 3, I.center v=I.image f j := by simpa only [hr] using hb
        obtain ⟨j,hj⟩ := hv
        simpa only [hr,hj] using I.witness_cells f j

@[simp] theorem center_preserved (I : GeneralIncidence C hcount d) :
    I.toIncidence.center = I.center := rfl

end GeneralIncidence

/-- A target graph is realized on actual physical labels. Its edge field is
interpreted by actual adjacency and its triangles by genuine clique incidence.
These are the discrete inputs needed by the finite physical-map checker. -/
structure TargetRealization {T : ℕ} (hcount : C.ownerCycle.count = n+1)
    (target : Target (n+1) T C.siteCount) : Prop where
  owner : ∀ i, target.owner i 0=DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hcount i ∧
    target.owner i 1=DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hcount (SourcePathDomain.Cyclic.next i)
  edge : ∀ a b, target.edge a b=true → VoronoiAdjacent C.centers a b
  face : ∀ f a b, Related C (target.face f a) (target.face f b)

namespace TargetRealization
variable {C} {T : ℕ} {hcount : C.ownerCycle.count = n+1}
    {target : Target (n+1) T C.siteCount}

def facePoint (realized : TargetRealization C hcount target) (f : Fin T) : Point :=
  Classical.choose (image_common_cell C (target.face f) (realized.face f))

theorem facePoint_cells (realized : TargetRealization C hcount target)
    (f : Fin T) (j : Fin 3) :
    VoronoiCell C.centers (target.face f j) (realized.facePoint f) :=
  Classical.choose_spec (image_common_cell C (target.face f) (realized.face f)) j

theorem edge_sqDist {a b : Fin C.siteCount} (edge : VoronoiAdjacent C.centers a b) :
    sqDist (C.centers a) (C.centers b) ≤ 4*C.coveringRadius^2 := by
  obtain ⟨_,p,ha,hb⟩ := edge
  have ha := cell_distance_le C.covers_actual ha
  have hb := cell_distance_le C.covers_actual hb
  dsimp [sqDist] at ha hb ⊢
  nlinarith [sq_nonneg ((p.1-(C.centers a).1)+(p.1-(C.centers b).1)),
    sq_nonneg ((p.2-(C.centers a).2)+(p.2-(C.centers b).2))]

/-- The original point/midpoint/triangle physical-map checker is interpreted
on this one actual target. Every bound is derived here from real cells. -/
theorem actualPremises (realized : TargetRealization C hcount target) :
    target.ActualPremises C.centers (anchor C hcount) realized.facePoint
      C.coveringRadius := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    fin_cases j
    · change sqDist (anchor C hcount i) (C.centers (target.owner i 0)) ≤ C.coveringRadius ^ 2
      rw [(realized.owner i).1]
      exact (anchor_rods C hcount i).1
    · change sqDist (anchor C hcount i) (C.centers (target.owner i 1)) ≤ C.coveringRadius ^ 2
      rw [(realized.owner i).2]
      exact (anchor_rods C hcount i).2
  · intro a b hab
    exact edge_sqDist (realized.edge a b hab)
  · intro f j
    exact cell_distance_le C.covers_actual (realized.facePoint_cells f j)

theorem transportedPremises (realized : TargetRealization C hcount target)
    (d : Data) (mapping : PhysicalMap (n+1) T C.siteCount)
    (checked : mapping.check target d=true) :
    (mapping.placement C.centers (anchor C hcount) realized.facePoint).Premises
      d C.centers C.coveringRadius :=
  mapping.check_sound target d checked C.centers (anchor C hcount)
    realized.facePoint C.coveringRadius realized.actualPremises

end TargetRealization

def mappedImage {T : ℕ} (target : Target (n+1) T C.siteCount)
    (mapping : PhysicalMap (n+1) T C.siteCount) (f : ℕ) : Fin 3 → Fin C.siteCount :=
  match mapping.face f with
  | .point a => fun _ => a
  | .midpoint a b => ![a,b,b]
  | .triangle t => target.face t

/-- The source's anchor indexing is fixed here. Dihedral relabellings are
handled separately by the pure cyclic-angle transport; no independent angle
vector is accepted at this interface. -/
def fromPhysicalMap {T : ℕ} {hcount : C.ownerCycle.count = n+1}
    {target : Target (n+1) T C.siteCount} (realized : TargetRealization C hcount target)
    (d : Data) (mapping : PhysicalMap (n+1) T C.siteCount)
    (boundary : d.geometry.B=n+1)
    (checked : mapping.check target d=true)
    (anchors : ∀ i : Fin (n+1), mapping.anchor i.val=i)
    (faceEdges : ∀ f, match mapping.face f with
      | .midpoint a b => target.edge a b=true
      | _ => True) : GeneralIncidence C hcount d where
  center := mapping.center
  image := mappedImage C target mapping
  clique := by
    intro f i j
    cases hf : mapping.face f with
    | point a => simpa only [mappedImage,hf] using related_self C a
    | midpoint a b =>
        have hedge : target.edge a b=true := by simpa only [hf] using faceEdges f
        have hab : Related C a b := Or.inr (realized.edge a b hedge)
        have hba := related_symm C hab
        fin_cases i <;> fin_cases j <;>
          simp [mappedImage,hf,Related] <;> first | exact hab | exact hba
    | triangle t => simpa only [mappedImage,hf] using realized.face t i j
  arm_binding := by
    have h : ∀ e : d.Rod, d.Required e →
        mapping.armCheck target (d.geometry.rods.get e)=true := by
      simpa only [DiskCovering.N27.Lower.Residual.PhysicalMap.check,decide_eq_true_eq] using checked
    intro e he
    have hb := h e he
    rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
    cases hub with
    | anchor i =>
        have ho : mapping.center v=target.owner (mapping.anchor i) 0 ∨
            mapping.center v=target.owner (mapping.anchor i) 1 := by
          simpa only [hr,DiskCovering.N27.Lower.Residual.PhysicalMap.armCheck,decide_eq_true_eq] using hb
        have hi : i<n+1 := by
          have hmem : d.geometry.rods.get e ∈ d.geometry.rods := List.get_mem _ _
          rw [hr] at hmem
          change (.anchor i,v) ∈
            (d.geometry.faces.zipIdx.flatMap fun fi =>
              fi.1.map fun w => (Hub.face fi.2,w)) ++
            ((List.range d.geometry.B).flatMap fun j =>
              [(Hub.anchor j,j),(Hub.anchor j,(j+1)%d.geometry.B)]) at hmem
          rcases List.mem_append.mp hmem with hfaces | hanchors
          · obtain ⟨fi,_,hv⟩ := List.mem_flatMap.mp hfaces
            obtain ⟨w,_,hw⟩ := List.mem_map.mp hv
            have hh := congrArg Prod.fst hw
            cases hh
          · obtain ⟨j,hj,hjrod⟩ := List.mem_flatMap.mp hanchors
            have hjB : j<n+1 := by simpa only [boundary] using List.mem_range.mp hj
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hjrod
            rcases hjrod with h | h <;>
              have hindex : i = j := by simpa [eq_comm] using congrArg Prod.fst h
            all_goals exact hindex.symm ▸ hjB
        let j : Fin (n+1) := ⟨i,hi⟩
        refine ⟨j,rfl,?_⟩
        have hanchor : mapping.anchor i = j := anchors j
        rwa [hanchor,(realized.owner j).1,(realized.owner j).2] at ho
    | face f =>
        cases hf : mapping.face f with
        | point a =>
            have hv : mapping.center v=a := by
              simpa only [hr,DiskCovering.N27.Lower.Residual.PhysicalMap.armCheck,hf,decide_eq_true_eq] using hb
            exact ⟨0,by simpa only [mappedImage,hf] using hv⟩
        | midpoint a b =>
            have hv : mapping.center v=a ∨ mapping.center v=b := by
              exact ((by simpa only [hr,DiskCovering.N27.Lower.Residual.PhysicalMap.armCheck,hf,Bool.and_eq_true,
                decide_eq_true_eq] using hb) : target.edge a b=true ∧
                  (mapping.center v=a ∨ mapping.center v=b)).2
            rcases hv with hv | hv
            · exact ⟨0,by simpa [mappedImage,hf] using hv⟩
            · exact ⟨1,by simpa [mappedImage,hf] using hv⟩
        | triangle t =>
            simpa only [hr,DiskCovering.N27.Lower.Residual.PhysicalMap.armCheck,hf,decide_eq_true_eq,mappedImage] using hb




end
end DiskCovering.N27.Lower.Residual.SourceIncidence
