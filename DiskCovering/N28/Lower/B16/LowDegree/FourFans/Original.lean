module

public import DiskCovering.N28.Lower.B16.LowDegree.FourFans.Block000
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingExclusion
meta import DiskCovering.N28.Lower.B16.LowDegree.FourFans.Block000
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingExclusion

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.FourFans
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.B16.LowDegree.ElevenShell ElevenShell.RingBoundary ElevenShell.RingExclusion
open ElevenShell.StarExclusion (triangleCap)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators

/-- Ordered labels of the third vertex of each outer face. Consecutive
entries agree precisely in the four specified three-step fans. -/
def receive : Fin 8 → Fin 16 → Fin 12 := fun i j => (#v[
  #v[0,0,0,1,1,1,2,2,2,3,3,3,4,5,6,7],
  #v[0,0,0,1,1,1,2,2,2,3,4,4,4,5,6,7],
  #v[0,0,0,1,1,1,2,2,2,3,4,5,5,5,6,7],
  #v[0,0,0,1,1,1,2,3,3,3,4,4,4,5,6,7],
  #v[0,0,0,1,1,1,2,3,3,3,4,5,5,5,6,7],
  #v[0,0,0,1,1,1,2,3,3,3,4,5,6,6,6,7],
  #v[0,0,0,1,1,1,2,3,4,4,4,5,5,5,6,7],
  #v[0,0,0,1,2,2,2,3,4,4,4,5,6,6,6,7]].get i).get j

def key : Fin 8 → Nat := ![13559397178813497,3471205677776253232,3471205677776253233,3471205677793030448,3471205677793030449,3471205677793030450,3471205677809807665,3471206777321435442]
def triple (j : Fin 8) (i : Fin 16) : Site × Site × Site :=
  (ownerSite i,ownerSite (i+1),shellSite (receive j i))

def removed (j : Fin 8) : List Arc := (List.ofFn (triple j)).flatMap fun (a,b,c) =>
  [⟨a,b,-1⟩, ⟨b,c,-1⟩, ⟨c,a,-1⟩]

private def geometry (j : Fin 8) : Charge → Bool
  | .equalPair a b c .. => decide (∃ i : Fin 16,(a,b,c)=(anchorSite i,ownerSite i,ownerSite (i+1)))
  | .diagonal a .. => decide (∃ i : Fin 16,a=anchorSite i)
  | .face a b c .. => decide (∃ i : Fin 16,(a,b,c)=triple j i)
  | .winding arcs .. => decide (arcs=anchorArcs)
  | .upperArea arcs _ cap => decide ((arcs=ownerArcs ∧ 38*triangleCap≤cap) ∨
      (arcs=ownerArcs++removed j ∧ 22*triangleCap≤cap))
  | _ => false

private theorem rows (j : Fin 8) : key j ∈ Block000.keys ∧
    Block000.certified.rows.all (fun row=>decide (row.key≠key j) || row.charges.all (geometry j))=true := by
  revert j; native_decide

noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} (C : BoundaryCycle d)

structure Layout (j : Fin 8) where
  order : Fin 16 ≃ Fin C.count
  step : ∀ i,order (i+1)=C.next (order i)
  label : Fin 12 → Fin 28
  inner : ∀ i,label (receive j i)∉unitBoundaryCells d
  faces : ∀ i, ∃ f : VoronoiFace d,
    f.val={C.owner (order i),C.owner (order (i+1)),label (receive j i)}

private def point {j : Fin 8} (L : Layout C j) (s : Site) : Point :=
  if h : s.val<16 then C.switch (L.order ⟨s.val,h⟩)
  else if h : s.val<32 then d (C.owner (L.order ⟨s.val-16,by omega⟩))
  else d (L.label (Fin.ofNat 12 (s.val-32)))

private theorem anchor_point {j : Fin 8} (L : Layout C j) (i : Fin 16) :
    point C L (anchorSite i)=C.switch (L.order i) := by simp [point,anchorSite,i.isLt]
private theorem owner_point {j : Fin 8} (L : Layout C j) (i : Fin 16) :
    point C L (ownerSite i)=d (C.owner (L.order i)) := by
  have lo : ¬16+i.val<16:=by omega
  have hi : 16+i.val<32:=by have:=i.isLt;omega
  simp [point,ownerSite,lo,hi]
private theorem shell_point {j : Fin 8} (L : Layout C j) (i : Fin 12) :
    point C L (shellSite i)=d (L.label i) := by
  simp [point,shellSite,show ¬32+i.val<16 by omega,show ¬32+i.val<32 by omega,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]

private theorem area_cycle {n : Nat} (site : Fin n → Site) (next : Fin n → Fin n)
    (z : Site → Point) :
    area (List.ofFn fun i => ⟨site i, site (next i), 1⟩) z =
      (∑ i, cross (z (site i)) (z (site (next i)))) / 2 := by
  simp [area, List.map_ofFn, List.sum_ofFn]

private theorem area_removed (j : Fin 8) (z : Site → Point) : area (removed j) z =
    -(∑ i : Fin 16, (cross (z (ownerSite i)) (z (ownerSite (i+1))) +
      cross (z (ownerSite (i+1))) (z (shellSite (receive j i))) +
      cross (z (shellSite (receive j i))) (z (ownerSite i)))) / 2 := by
  unfold removed area
  simp only [List.flatMap_def, List.map_flatten, List.sum_flatten,
    Function.comp_def, List.map_ofFn, List.sum_ofFn]
  have e (i : Fin 16) : (([⟨ownerSite i, ownerSite (i+1), -1⟩,
      ⟨ownerSite (i+1), shellSite (receive j i), -1⟩,
      ⟨shellSite (receive j i), ownerSite i, -1⟩] : List Arc).map
        (fun a => (a.sign : ℝ) * cross (z a.i) (z a.j))).sum =
    -(cross (z (ownerSite i)) (z (ownerSite (i+1))) +
      cross (z (ownerSite (i+1))) (z (shellSite (receive j i))) +
      cross (z (shellSite (receive j i))) (z (ownerSite i))) := by simp; ring
  simp only [triple, e, Finset.sum_neg_distrib]

theorem excludes {j : Fin 8} (h : NormalizedCover d σ) (hr : σ≤upperRadius) (h16 : C.count=16)
    (L : Layout C j) : False := by
  let z:=point C L
  have ha (i : Fin 16) : z (anchorSite i)=C.switch (L.order i):=anchor_point C L i
  have ho (i : Fin 16) : z (ownerSite i)=d (C.owner (L.order i)):= owner_point C L i
  have hs (i : Fin 12) : z (shellSite i)=d (L.label i):= shell_point C L i
  choose f hf using L.faces
  obtain ⟨p1,p2⟩:=reindexed_owner_budgets h C h16 (hr.trans_lt (by norm_num [upperRadius,upperRadiusQ]))
    L.order L.step f (fun i=>L.label (receive j i)) L.inner hf
  have ownerArea : area ownerArcs z ≤ ((38*triangleCap:ℚ):ℝ)*(U:ℝ)^2 := by
    rw [ownerArcs,area_cycle]
    simp_rw [ho]
    exact compare_area h.covering.1 hr (m:=38) p1
  have restArea : area (ownerArcs++removed j) z ≤ ((22*triangleCap:ℚ):ℝ)*(U:ℝ)^2 := by
    have sum : area (ownerArcs++removed j) z=area ownerArcs z+area (removed j) z := by
      simp only [area,List.map_append,List.sum_append]; ring
    rw [sum,ownerArcs,area_cycle,area_removed]
    simp_rw [ho,hs]
    linarith only [compare_area h.covering.1 hr (m:=22) p2]
  have hk: key j∈Block000.keys:=(rows j).1
  rw [←Block000.certified.keys_eq] at hk
  obtain ⟨row,hrw,eq⟩:=List.mem_map.mp hk
  apply DiskCovering.N28.Lower.Energy.Area.Network.excludes row (Block000.certified.checked_rows row hrw) z
  intro q hq
  have all:=List.all_eq_true.mp (rows j).2 row hrw
  simp [eq] at all
  have ok:=all q hq
  cases q with
  | equalPair a b c x y w =>
    obtain ⟨i,he⟩:=of_decide_eq_true (p:=∃ i:Fin 16,(a,b,c)=(anchorSite i,ownerSite i,ownerSite (i+1))) ok
    simp only [Prod.mk.injEq] at he; rcases he with ⟨rfl,rfl,rfl⟩
    exact equal_pair h hr C L.order L.step z ha ho i x y w
  | diagonal a w =>
    obtain ⟨i,rfl⟩:=of_decide_eq_true (p:=∃i:Fin 16,a=anchorSite i) ok
    exact unit_anchor C L.order z ha i w
  | winding as w =>
    obtain rfl:=of_decide_eq_true (p:=as=anchorArcs) ok
    exact winding h hr C L.order L.step z ha
  | face a b c x y w factor =>
    obtain ⟨i,he⟩:=of_decide_eq_true (p:=∃i:Fin 16,(a,b,c)=triple j i) ok
    simp only [triple,Prod.mk.injEq] at he; rcases he with ⟨rfl,rfl,rfl⟩
    have hw:=face_witness h (f i) (hf i)
    change ∃ p,sqDist p (z _) = sqDist p (z _) ∧ sqDist p (z _) = sqDist p (z _) ∧ sqDist p (z _) ≤ (U:ℝ)^2
    simp only [z,owner_point,shell_point]
    exact ⟨(f i).witness,hw.1,hw.2.1,hw.2.2.trans (pow_le_pow_left₀ h.covering.1 hr 2)⟩
  | upperArea arcs w cap =>
    rcases of_decide_eq_true (p:=(arcs=ownerArcs ∧ 38*triangleCap≤cap) ∨
      (arcs=ownerArcs++removed j ∧ 22*triangleCap≤cap)) ok with ⟨rfl,bound⟩|⟨rfl,bound⟩
    · exact ownerArea.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (sq_nonneg _))
    · exact restArea.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (sq_nonneg _))
  | _ => simp only [geometry,Bool.false_eq_true] at ok
end
end DiskCovering.N28.Lower.B16.LowDegree.FourFans
