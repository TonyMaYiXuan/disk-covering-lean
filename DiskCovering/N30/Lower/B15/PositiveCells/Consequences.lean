module

public import DiskCovering.N30.Lower.B15.PositiveCells.BandLabels
public import DiskCovering.N30.Lower.B15.PositiveCells.HighInstall
public import DiskCovering.N30.Lower.B15.TwoDeep
public import DiskCovering.N30.Lower.B15.K13.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (InTriangle cross dot length vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights Classification.LocalBalance
open scoped BigOperators Classical
noncomputable section

/-- All fields use one multiplier on the physical incidence labels at the
minimum. The switch injection has an independent lower chord proof. -/
structure PhysicalStress {ρ : ℝ} (M : StrictModel ρ)
    (w : Leg (Classification.MinimumStress.original M).val → ℝ) : Prop extends Resolved M w where
  injective : Function.Injective (Classification.MinimumStress.scaled M).q
  unit_rods : ∀ l, 0<w l → sqDist (tip (Classification.MinimumStress.scaled M) l)
    ((Classification.MinimumStress.scaled M).c (site l))=1
  bracket_site : ∀ i normal, (∃ e,site e=i ∧ 0<w e) →
    (∃ e,site e=i ∧ 0<w e ∧ dot normal (vsub (tip (Classification.MinimumStress.scaled M) e)
      ((Classification.MinimumStress.scaled M).c i))≤0) ∧
    (∃ e,site e=i ∧ 0<w e ∧ 0≤dot normal (vsub (tip (Classification.MinimumStress.scaled M) e)
      ((Classification.MinimumStress.scaled M).c i)))
  bracket_face : ∀ f normal, (∃ v : Vertex f,0<faceWeight w f v) →
    (∃ v : Vertex f,0<faceWeight w f v ∧
      dot normal (vsub ((Classification.MinimumStress.scaled M).w f) ((Classification.MinimumStress.scaled M).c v.val))≤0) ∧
    (∃ v : Vertex f,0<faceWeight w f v ∧
      0≤dot normal (vsub ((Classification.MinimumStress.scaled M).w f) ((Classification.MinimumStress.scaled M).c v.val)))
  switch_balance : ∀ i, let S := Classification.MinimumStress.scaled M
    w (.inr (i,false))*cross (S.q i) (vsub (S.q i) (S.c (site (.inr (i,false))))) +
      w (.inr (i,true))*cross (S.q i) (vsub (S.q i) (S.c (site (.inr (i,true)))))=0

  embedded_sites : ∀ l k : Leg (Classification.MinimumStress.original M).val, site l≠site k →
    ∀ t u : ℝ, 0≤t → t<1 → 0≤u → u<1 →
      legPoint (Classification.MinimumStress.scaled M) l t ≠ legPoint (Classification.MinimumStress.scaled M) k u
  embedded_tips : ∀ l k, 0<w l → 0<w k → ∀ u : ℝ, 0≤u → u<1 →
    tip (Classification.MinimumStress.scaled M) l ≠ legPoint (Classification.MinimumStress.scaled M) k u
  embedded_at_site : ∀ l k, 0<w l → 0<w k → site l=site k →
    ∀ t u : ℝ, 0<t → 0≤u → legPoint (Classification.MinimumStress.scaled M) l t = legPoint (Classification.MinimumStress.scaled M) k u →
      tip (Classification.MinimumStress.scaled M) l = tip (Classification.MinimumStress.scaled M) k
  branch_has_pin : ∀ (A : Set Point) (p : Point),
    (∀ l, 0<w l → (tip (Classification.MinimumStress.scaled M) l∈A →
        (Classification.MinimumStress.scaled M).c (site l)∈A ∨ (Classification.MinimumStress.scaled M).c (site l)=p) ∧
      ((Classification.MinimumStress.scaled M).c (site l)∈A → tip (Classification.MinimumStress.scaled M) l∈A ∨ tip (Classification.MinimumStress.scaled M) l=p)) →
    (∃ l,0<w l ∧ (tip (Classification.MinimumStress.scaled M) l∈A ∨ (Classification.MinimumStress.scaled M).c (site l)∈A)) →
    ∃ i,(Classification.MinimumStress.scaled M).q i∈A ∧ (Classification.MinimumStress.scaled M).q i≠p ∧
      0<radialWeight (Classification.MinimumStress.scaled M) w i
  loaded_ends : ∀ i, 0<radialWeight (Classification.MinimumStress.scaled M) w i →
    let S:=Classification.MinimumStress.scaled M
    let a:=S.c (site (.inr (i,false)))
    let b:=S.c (site (.inr (i,true)))
    sqDist (S.q i) a=1 ∧ sqDist (S.q i) b=1 ∧ cross (S.q i) a<0 ∧ 0<cross (S.q i) b ∧
      0<w (.inr (i,false)) ∧ 0<w (.inr (i,true))
  assigned : (∑ i,assignedArc M i)=Real.pi ∧ ∀ i, 0≤assignedArc M i ∧
    assignedArc M i≤Real.arcsin (optimalRadius M.count)
  end_angles : ∀ i, 0<radialWeight (Classification.MinimumStress.scaled M) w i →
    let s:=Classification.MinimumStress.scaled M
    let p:=s.q i
    ∃ u v, 0<u ∧ u<Real.pi/2 ∧ 0<v ∧ v<Real.pi/2 ∧
      endFrame s.Q (-1) p (s.c (site (.inr (i,false))))=(s.Q-Real.cos u,Real.sin u) ∧
      endFrame s.Q 1 p (s.c (site (.inr (i,true))))=(s.Q-Real.cos v,Real.sin v) ∧
      assignedArc M (previous M i)≤DiskCovering.N30.Lower.B15.Endpoint.beta s.Q u ∧ assignedArc M i≤DiskCovering.N30.Lower.B15.Endpoint.beta s.Q v
  paid_ends : ∀ i j, 0<radialWeight (Classification.MinimumStress.scaled M) w i → 0<radialWeight (Classification.MinimumStress.scaled M) w j →
    ∀ A : Finset (Fin (Classification.MinimumStress.original M).val.B), i∈A → previous M j∈A → i≠previous M j →
    let s:=Classification.MinimumStress.scaled M
    let θ:=∑ k∈A,assignedArc M k
    let α:=Real.arcsin (optimalRadius M.count)
    ∃ u v, 0<u ∧ u<Real.pi/2 ∧ 0<v ∧ v<Real.pi/2 ∧
      endFrame s.Q 1 (s.q i) (s.c (site (.inr (i,true))))=(s.Q-Real.cos u,Real.sin u) ∧
      endFrame s.Q (-1) (s.q j) (s.c (site (.inr (j,false))))=(s.Q-Real.cos v,Real.sin v) ∧
      θ≤2*DiskCovering.N30.Lower.B15.Endpoint.beta s.Q ((u+v)/2) + (A.card-2:ℕ)*α ∧
      Real.pi≤θ+(15-A.card:ℕ)*α
  long_cone : ∀ (i : Fin (Classification.MinimumStress.original M).val.B) (k m : ℕ), k+2≤15 → 2≤m →
    0<radialWeight (Classification.MinimumStress.scaled M) w i →
    0<radialWeight (Classification.MinimumStress.scaled M) w (afterPin M i (k+2)) →
    sweep M i (k+2)≤Real.pi/2 →
    ∀ z : Fin (2*m+1) → Point,
      (z 0=(Classification.MinimumStress.scaled M).q i ∧ z (Fin.last (2*m))=(Classification.MinimumStress.scaled M).q (afterPin M i (k+2))) →
      (∀ e : Fin (2*m),LoadedStep (Classification.MinimumStress.scaled M) w (z e.castSucc) (z e.succ)) →
      (let s:=Classification.MinimumStress.scaled M
       let j:=afterPin M i (k+2)
       let U:=vsub (s.c (site (.inr (i,true)))) (s.q i)
       let V:=vsub (s.q j) (s.c (site (.inr (j,false))))
       0≤cross V U ∧ ∀ e : Fin (2*m),InRodCone U V (vsub (z e.succ) (z e.castSucc))) → False
  pin_reaction : ∀ i, let S := Classification.MinimumStress.scaled M
    let a := radialWeight S w i
    reaction S w i = vsmul a (S.q i) ∧ 0≤a ∧
      (0<a ↔ 0<w (.inr (i,false)) ∨ 0<w (.inr (i,true)))
  short_gap : ∀ (i : Fin (Classification.MinimumStress.original M).val.B) (k : ℕ), k≤15 →
    (∀ t : ℕ, 0<t → t<k → radialWeight (Classification.MinimumStress.scaled M) w (afterPin M i t)≤0) →
    sweep M i k<Real.pi/2
  original_face_cells : ∀ f : (Classification.MinimumStress.original M).val.Face, (∃ j : Vertex f,0<faceWeight w f j) →
    let s:=Classification.MinimumStress.scaled M
    let a:=s.c (f.labels 0)
    let b:=s.c (f.labels 1)
    let c:=s.c (f.labels 2)
    let z:=s.w f
    InTriangle a b c z ∧ ∃ t : Fin 3 → ℝ,
      (∀ k,0≤t k ∧ (0<t k ↔ 0<faceWeight w f (vertexLabel f k))) ∧
      orient b c z=t 0*orient a b c ∧ orient c a z=t 1*orient a b c ∧
      orient a b z=t 2*orient a b c
  supporting_chord : ∀ (i : Fin (Classification.MinimumStress.original M).val.B) (k : ℕ), k≤15 →
    (∀ t : ℕ, 0<t → t<k → radialWeight (Classification.MinimumStress.scaled M) w (afterPin M i t)≤0) →
    ∀ l,0<w l →
    let s:=Classification.MinimumStress.scaled M
    let θ:=sweep M i k
    let p:=s.q i
    let n:Point:=(Real.cos θ*p.1-Real.sin θ*p.2,Real.cos θ*p.2+Real.sin θ*p.1)
    dot n (tip s l)≤s.Q^2*Real.cos θ ∧ dot n (s.c (site l))≤s.Q^2*Real.cos θ
  empty_gap : ∀ (i : Fin (Classification.MinimumStress.original M).val.B) (k m : ℕ), k+2≤15 → 2≤m →
    0<radialWeight (Classification.MinimumStress.scaled M) w i →
    0<radialWeight (Classification.MinimumStress.scaled M) w (afterPin M i (k+2)) →
    (∀ t : ℕ,0<t → t<k+2 → radialWeight (Classification.MinimumStress.scaled M) w (afterPin M i t)≤0) →
    ∀ z : Fin (2*m+1) → Point,
      (z 0=(Classification.MinimumStress.scaled M).q i ∧ z (Fin.last (2*m))=(Classification.MinimumStress.scaled M).q (afterPin M i (k+2))) →
      (∀ e : Fin (2*m),LoadedStep (Classification.MinimumStress.scaled M) w (z e.castSucc) (z e.succ)) →
      (let s:=Classification.MinimumStress.scaled M
       let j:=afterPin M i (k+2)
       ∀ e : Fin (2*m),InRodCone (vsub (s.c (site (.inr (i,true)))) (s.q i))
        (vsub (s.q j) (s.c (site (.inr (j,false))))) (vsub (z e.succ) (z e.castSucc))) → False
  no_route : ∀ (i : Fin (Classification.MinimumStress.original M).val.B) (t : ℕ), 2≤t → t≤15 →
    0<radialWeight (Classification.MinimumStress.scaled M) w i →
    0<radialWeight (Classification.MinimumStress.scaled M) w (afterPin M i t) →
    (∀ k : ℕ,0<k → k<t → radialWeight (Classification.MinimumStress.scaled M) w (afterPin M i k)≤0) →
    ¬Nonempty (GapRoute M w i t)
  all_pins_of_routes : (∀ (i : Fin (Classification.MinimumStress.original M).val.B) (t : ℕ),2≤t → t≤7 →
    0<radialWeight (Classification.MinimumStress.scaled M) w i →
    0<radialWeight (Classification.MinimumStress.scaled M) w (afterPin M i t) →
    (∀ k : ℕ,0<k → k<t → radialWeight (Classification.MinimumStress.scaled M) w (afterPin M i k)≤0) →
    Nonempty (GapRoute M w i t)) → ∀ i,0<radialWeight (Classification.MinimumStress.scaled M) w i
  all_pins : ∀ i,0<radialWeight (Classification.MinimumStress.scaled M) w i
  original_pins : ∀ i,
    let s:=Classification.MinimumStress.scaled M
    let a:=s.c (site (.inr (i,false)))
    let b:=s.c (site (.inr (i,true)))
    sqDist (s.q i) a=1 ∧ sqDist (s.q i) b=1 ∧ cross (s.q i) a<0 ∧ 0<cross (s.q i) b ∧
      0<w (.inr (i,false)) ∧ 0<w (.inr (i,true))
  original_anchor_area : (DiskCovering.N30.Lower.B15.Annulus.floorArea:ℝ)≤(1/2)*∑ i,cross (originalPin M i)
    (originalPin M ((Classification.MinimumStress.original M).val.boundary.next i))
  original_annuli : ∀ (i : Fin 176) (S : OriginalRows.Source M (DiskCovering.N30.Lower.B15.Annulus.entry i)),OriginalRows.Filling M S.name DiskCovering.N30.Lower.B15.Annulus.outerCycle 43 →
      OriginalRows.Filling M S.name (DiskCovering.N30.Lower.B15.Annulus.cutCycle (DiskCovering.N30.Lower.B15.Annulus.entry i).word)
        (LooseRows.remaining (DiskCovering.N30.Lower.B15.Annulus.entry i).word) → False
  original_high : ∀ (i : Fin 99) (S : OriginalRows.Source M (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical),
    (∀ f∈OriginalRows.band (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical.word++OriginalRows.inside (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical.faces,
      OriginalRows.OriginalTriangle M S.name f) → False
  high_placements : ∀ i : Fin 99,¬Nonempty (HighLabels.Placement M (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical)
  original_band : M.count≤30 → ∀ (i : Fin 176) (S : OriginalRows.Source M (DiskCovering.N30.Lower.B15.Annulus.entry i)),
    OriginalRows.OwnerTags M S → OriginalRows.BandFaces M S.reversed S.name (DiskCovering.N30.Lower.B15.Annulus.entry i).word → False
  band_placements : M.count≤30 → ∀ i : Fin 176,¬Nonempty (BandLabels.Placement M (DiskCovering.N30.Lower.B15.Annulus.entry i))
  original_word : M.diagram.m≤30 → ∀ P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root),
    P.size=11 ∨ P.size=12 →
    ∃ full : DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites M.diagram.center,
      DiskCovering.N30.Lower.B15.Annulus.Resolved (ShellFan.word M P full)
  deep_pair_adjacent : ∀ {x y : Fin M.diagram.m},DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center={x,y} →
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent M.diagram.center x y ∧
      length (vsub (M.diagram.center x) (M.diagram.center y))≤2*M.diagram.rho
  thirteen_shells_excluded : M.count≤30 →
    ∀ P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root),P.size≠13
  fourteen_shells_excluded : M.count≤30 →
    ∀ P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root),P.size≠14
  at_most_ten_shells_excluded : M.count≤30 →
    ∀ P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root),P.size≤10 → False
  eleven_shells_excluded : M.count=30 →
    ∀ P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root),P.size≠11
  twelve_shells_excluded : M.count≤30 →
    ∀ P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root),P.size≠12
  remaining_word : M.count≤30 → ∀ P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root),
    ∀ full : DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites M.diagram.center, P.size=11 →
    ∃ b r,DiskCovering.N30.Lower.B15.Annulus.Fits (ShellFan.word M P full) DiskCovering.N30.Lower.B15.Annulus.secondResidual b r
  remaining_deep : M.count≤30 → ∀ P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root),
    P.size=11 → ∀ z∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center,6≤(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center z).card
  four_deep_census : M.count=30 → ∀ P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root),
    P.size=11 → ∃ v : Fin 4 ↪ Fin M.diagram.m,∃ _A : FourCensus.MotherProfile M.diagram v, (FourCensus.shellEdges M.diagram v).card=11+FourCensus.count M.diagram v 0
  shell_skeleton : ∀ _hn : M.count=30,
    ∀ (P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root))
      (size : P.size=11) (b : ℕ) (rev : Bool),
    ∃ (v : Fin 4 ↪ Fin M.diagram.m) (A : FourCensus.MotherProfile M.diagram v)
      (full : DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites M.diagram.center),
      let X:=DiskCovering.N30.Lower.B15.HighCore.frame M P size b rev full A
      (FourCensus.count M.diagram v 0=0 ∧ DiskCovering.N30.Lower.B15.HighCore.shellGraph X=DiskCovering.N30.Lower.B15.HighCore.perimeter) ∨
      (FourCensus.count M.diagram v 0=1 ∧ ∃ tip,DiskCovering.N30.Lower.B15.HighCore.shellGraph X=insert (DiskCovering.N30.Lower.B15.HighCore.chord tip) DiskCovering.N30.Lower.B15.HighCore.perimeter)
  high_seed_excluded : ∀ {s : Fin 16} {j : Fin 22},HighInstall.Shared M s j → False
  residual_phases : ∀ {I : DiskCovering.N30.Lower.B15.Annulus.Site→OriginalRows.N M} {rev : Bool},OriginalRows.Pins M I rev →
    ∃ t : Fin 16→ℝ,
      (∀ i,OriginalRows.Z M rev I (DiskCovering.N30.Lower.B15.Phases.toSite i)=(Real.cos (t i.castSucc),Real.sin (t i.castSucc))) ∧
      t (Fin.last 15)-t 0=2*Real.pi ∧ ∀ i : Fin 15,t i.succ-t i.castSucc≤(DiskCovering.N30.Lower.B15.Phases.cap:ℝ)
  strict_surrounds : ∀ normal : Point, normal≠(0,0) → ∃ i, 0<radialWeight (Classification.MinimumStress.scaled M) w i ∧
    dot normal ((Classification.MinimumStress.scaled M).q i)<0
  surrounds : ∀ normal, ∃ i, 0<radialWeight (Classification.MinimumStress.scaled M) w i ∧
    dot normal ((Classification.MinimumStress.scaled M).q i)≤0

theorem minimum_physical {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15) :
    ∃ w, PhysicalStress M w := by
  obtain ⟨w,H⟩ := minimum_resolved M
  exact ⟨w,⟨H,positive_switch_injective M hB,unit_of_positive H.toBalanced,
    site_bracket H.toBalanced,face_bracket H.toBalanced,two_switch_forces M hB H.toBalanced,
    (fun l k h t u => disjoint_sites M l k h (t:=t) (u:=u)),
    (fun l k hl hk u => tip_not_interior M H.toBalanced l k hl hk (u:=u)),
    (fun l k hl hk h t u => common_site_intersection M H.toBalanced l k hl hk h (t:=t) (u:=u)),
    positive_branch_has_pin M hB H.toBalanced,positive_end_sides M hB H.toBalanced,
    assigned_budget M,actual_end_angles M hB H.toBalanced,paid_actual_ends M hB H.toBalanced,
    actual_window_absurd M hB H.toBalanced,radial_reaction M hB H.toBalanced,
    short_positive_gap M hB H.toBalanced,same_face_subdivision _ H.toBalanced,
    chord_support M hB H.toBalanced,no_consecutive_gap_path M hB H.toBalanced,
    no_gap_route M hB H.toBalanced,all_switches_of_routes M hB H.toBalanced,
    Sweep.all_pins M hB H.toBalanced,Sweep.all_original_endpoints M hB H.toBalanced,
    common_anchor_floor M hB,OriginalRows.annulus_excluded M hB H.toBalanced,
    OriginalRows.high_excluded M hB H.toBalanced,HighLabels.placement_excluded M hB H.toBalanced,
    (fun n=>OriginalRows.actual_annulus_excluded M hB n H.toBalanced),
    (fun n=>BandLabels.placement_excluded M hB n H.toBalanced),
    (fun hN P hk=>⟨Classification.ShortCaps.fifteen_block M hB hN,ShellFan.resolved M P _ hB hk⟩),
    (fun h=>⟨DiskCovering.N30.Lower.B15.TwoDeep.two_are_adjacent M hB h,DiskCovering.N30.Lower.B15.TwoDeep.disks_meet M hB h⟩),
    (fun hN=>K13.Thirteen.excluded M hB hN),
    (fun hN=>DiskCovering.N30.Lower.B15.OneDeep.fourteen_excluded M hN hB),
    (fun hn P=>ShellFan.short_excluded M P hB hn),
    HighInstall.eleven_excluded M hB,
    (fun hN P=>ShellFan.twelve_excluded M P hB hN),
    (fun hN P full size=>ResidualRows.only_second M P full hB hN size),
    (fun hN P size=>by
      have full:=Classification.ShortCaps.fifteen_block M hB (M.same_count.symm ▸ hN)
      have high : ∀ z∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites (Classification.MinimumStress.original M).val.center,
          6≤(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors (Classification.MinimumStress.original M).val.center z).card:=
        fun _ hz=>ResidualRows.high_deep M P full hB hN size hz
      rw [M.trace_initial] at high
      exact high),
    (fun hN P size=>by
      obtain ⟨v,⟨A⟩⟩:=FourCensus.mothers M hB hN P size
      exact ⟨v,A,FourCensus.original_shell_count M hB hN P size A⟩),
    (fun hn P size b rev=>by
      obtain ⟨v,⟨A⟩⟩:=FourCensus.mothers M hB hn P size
      exact ⟨v,A,Classification.ShortCaps.fifteen_block M hB (M.same_count.trans hn).le,DiskCovering.N30.Lower.B15.HighCore.prepared M hB hn P size b rev A⟩),
    (fun C=>HighInstall.excluded M hB C),
    OriginalRows.lifted M hB,no_closed_semicircle M hB H.toBalanced,no_open_semicircle M hB H.toBalanced⟩⟩

/-- Starting from the actual strict model, fix one original main block.
Its root is deep, its entire interior has fifteen sites, and every size
other than thirteen is already excluded on this same boundary. -/
theorem thirteen_boundary {ρ : ℝ} (M : StrictModel ρ) (hb : M.diagram.B=15) (hn : M.count≤30) :
    ∃ P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root),
      P.size=13 := by
  let D:=M.diagram
  have hm : D.m≤30:=M.same_count.trans_le hn
  have exactN : M.count=30:=Nat.le_antisymm hn
    ((thirty_le_of_fifteen D (D.rho_lt.trans radius_lt_upperRadius) hb).trans_eq M.same_count)
  have whole:=Classification.ShortCaps.fifteen_block M hb hm
  have deep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center⊆DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root:=by
    rw [whole]
    exact Finset.sdiff_subset
  obtain ⟨P⟩:=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.exists_data D.normalizedCover M.root M.deep deep
    ((by decide : 3≤11).trans M.block_size)
  have count:=owner_partition D
  rw [show DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center=M.diagram.interiorSites from rfl,←whole] at count
  have ledger:=Classification.TwoFanAttachments.internal_deep_count D M.root deep P
  have root : M.root.val∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center:=Finset.mem_sdiff.mpr ⟨M.root.property,M.deep⟩
  have pos:=Finset.card_pos.mpr ⟨M.root.val,root⟩
  have hb' : D.B=15:=hb
  have bound : P.size≤14:=by omega
  obtain ⟨w,S⟩:=minimum_physical M hb
  have ten : ¬P.size≤10:=S.at_most_ten_shells_excluded hn P
  have eleven:=S.eleven_shells_excluded exactN P
  have twelve:=S.twelve_shells_excluded hn P
  have fourteen:=S.fourteen_shells_excluded hn P
  exact ⟨P,by omega⟩

/-- An ordered long chain is tested in its single common frame. Its two end
disk tests keep the original responsibility arcs, and the chord comes from
the actual sequence of rod endpoints. -/
structure OrderedCell {n b : ℕ} (D : RadialStrictVoronoiCover n radius) (hB : D.B=b) where
  lengthBand : Classification.OwnerWindows.LengthBand
  first : Fin b
  last : Fin b
  inside : ℕ
  halfSteps : ℕ
  inside_pos : 0< inside
  half_pos : 0<halfSteps
  steps_eq : lengthBand.steps=2*halfSteps
  owner_count : Classification.PinRodWindow.steps first last=inside+2
  short_arc : Classification.PinRodWindow.delta D first last≤1/2
  physical_path : Classification.PinRodWindow.Joins D hB lengthBand first last
  theta : ℝ
  theta_eq : theta=Real.pi*Classification.PinRodWindow.delta D first last
  theta_nonnegative : 0≤theta
  theta_half : theta≤Real.pi/2
  leftAngle : ℝ
  rightAngle : ℝ
  left_range : leftAngle∈Set.Icc (0:ℝ) (Real.pi/2)
  right_range : rightAngle∈Set.Icc (0:ℝ) (Real.pi/2)
  leftArc : ℝ
  rightArc : ℝ
  leftArc_range : 0≤leftArc ∧ leftArc<Real.pi/2
  rightArc_range : 0≤rightArc ∧ rightArc<Real.pi/2
  left_rod : let q:=1/D.rho
    sqDist (q*Real.cos (2*leftArc),q*Real.sin (2*leftArc))
      (q-Real.cos leftAngle,Real.sin leftAngle)≤1
  right_rod : let q:=1/D.rho
    sqDist (q*Real.cos (2*rightArc),q*Real.sin (2*rightArc))
      (q-Real.cos rightAngle,Real.sin rightAngle)≤1
  remainder : Fin inside → ℝ
  responsibility : theta=leftArc+rightArc+∑ i,remainder i
  individual_cap : ∀ i,remainder i≤Real.arcsin D.rho
  position : Fin (2*halfSteps+1) → Point
  endpoints : position 0=((1/D.rho)*Real.cos theta,-(1/D.rho)*Real.sin theta) ∧
    position (Fin.last (2*halfSteps))=((1/D.rho)*Real.cos theta,(1/D.rho)*Real.sin theta)
  angle : Fin (2*halfSteps) → ℝ
  directions : ∀ e, vsub (position e.succ) (position e.castSucc)=(Real.cos (angle e),Real.sin (angle e))
  ordered : ∀ e, theta+rightAngle≤angle e ∧ angle e≤Real.pi-theta-leftAngle

private theorem total {n : ℕ} (f : Fin (n+1) → ℝ) :
    (∑ i : Fin n,(f i.succ-f i.castSucc)) = f (Fin.last n)-f 0 := by
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [Finset.sum_sub_distrib]
  linarith

theorem OrderedCell.direction_sums {n b : ℕ} {D : RadialStrictVoronoiCover n radius} {hB : D.B=b}
    (C : OrderedCell D hB) : (∑ e,Real.cos (C.angle e))=0 ∧
      (∑ e,Real.sin (C.angle e))=2*(1/D.rho)*Real.sin C.theta := by
  have xc : ∑ e,Real.cos (C.angle e) = 0 := by
    have hr (e : Fin (2*C.halfSteps)) : Real.cos (C.angle e) =
        (C.position e.succ).1-(C.position e.castSucc).1 := (congrArg Prod.fst (C.directions e)).symm
    rw [Finset.sum_congr rfl (fun e _ => hr e),total (fun i => (C.position i).1),C.endpoints.1,C.endpoints.2]
    ring
  have yc : ∑ e,Real.sin (C.angle e)=2*(1/D.rho)*Real.sin C.theta := by
    have hr (e : Fin (2*C.halfSteps)) : Real.sin (C.angle e) =
        (C.position e.succ).2-(C.position e.castSucc).2 := (congrArg Prod.snd (C.directions e)).symm
    rw [Finset.sum_congr rfl (fun e _ => hr e),total (fun i => (C.position i).2),C.endpoints.1,C.endpoints.2]
    ring
  exact ⟨xc,yc⟩

theorem no_ordered_cell {n : ℕ} (D : RadialStrictVoronoiCover n radius) (hB : D.B=15) :
    ¬Nonempty (OrderedCell D hB) := by
  rintro ⟨C⟩
  obtain ⟨xc,yc⟩:=C.direction_sums
  exact physical_common_end_exit D hB C.lengthBand C.first C.last C.inside C.halfSteps
    C.inside_pos C.half_pos C.steps_eq C.owner_count C.short_arc C.physical_path
    C.theta _ rfl C.theta_eq C.theta_nonnegative C.theta_half C.leftAngle C.rightAngle
    C.leftArc C.rightArc C.left_range C.right_range C.leftArc_range.1 C.leftArc_range.2
    C.rightArc_range.1 C.rightArc_range.2 C.left_rod C.right_rod C.remainder
    C.responsibility C.individual_cap C.angle C.ordered xc yc

end
end DiskCovering.N30.Lower.B15.PositiveCells

namespace DiskCovering.N30.Lower.B15.PositiveCells

/-- A strict competitor with at most thirty centers cannot have fifteen
actual boundary owners. Both counts and the complete labelled annulus
are recovered from the competitor itself. -/
theorem excluded {ρ : ℝ} (M : DiskCovering.N30.Lower.Classification.StrictModel ρ) (hB : M.diagram.B=15)
    (hN : M.count≤30) : False := by
  obtain ⟨P,size⟩:=PositiveCells.thirteen_boundary M hB hN
  exact K13.Thirteen.excluded M hB hN P size

end DiskCovering.N30.Lower.B15.PositiveCells
