module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.N25.Lower.B15.K8.Annulus.CentralChart
public import DiskCovering.N25.Lower.B15.DoubleFan.BalancedSupport

@[expose] public section

/-! A complete 25-site embedding with the true outer frame, the reindexed
eight-site rim and both genuine deep sites. -/
namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Placement
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout
open DiskCovering.N25.Lower.B15.DoubleFan
open DoubleFan.Balanced (Shell Anchor Site)
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.CentralChart (sh deepLabel)
open scoped Classical
noncomputable section

def tagged : Vertex → Site
  | .outside a => out a
  | .shell i => DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.shellCode i
  | .deep t => if t then 24 else 23

private theorem retag : ∀ v : Site,tagged (decode v)=v := by decide +kernel

private theorem detag : ∀ v : Vertex,decode (tagged v)=v := by
  intro v
  cases v with
  | outside a => exact DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.decode_out a
  | shell i => exact DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.decode_shell i
  | deep t => cases t <;> rfl

def slide (m : CyclicMap 8) (v : Site) : Site :=
  tagged (match decode v with
    | .shell i => .shell (sh m i)
    | x => x)

def unslide (m : CyclicMap 8) (v : Site) : Site :=
  tagged (match decode v with
    | .shell i => .shell (if m.reversed then m.shift-(i-1) else (i-1)-m.shift)
    | x => x)

theorem slide_inj (m : CyclicMap 8) : Function.Injective (slide m) := by
  have inv (v : Site) : unslide m (slide m v)=v := by
    rw [←retag v]
    cases hv : decode v with
    | outside a => simp only [unslide,slide,detag]
    | deep t => simp only [unslide,slide,detag]
    | shell i =>
      have := i.isLt; have := m.shift.isLt
      simp only [slide,unslide,detag]
      congr 2
      apply Fin.ext
      cases hr : m.reversed <;> simp [sh,DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Enumeration.rim,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr,Fin.val_sub] <;> omega
  exact fun a b he=>(inv a).symm.trans ((congrArg (unslide m) he).trans (inv b))

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15) (hd : (deepSites C.center).card=2)

def sites (m : CyclicMap 8) (M : CyclicMap 15) (first : Bool) : Site ↪ Fin C.m :=
  (⟨slide m,slide_inj m⟩ : Site ↪ Site).trans
    (DoubleFan.Balanced.sites C hB hd (K9.Exterior.NineExterior.NormalizedWindows.switches M) 0 first)

theorem outside (m : CyclicMap 8) (M : CyclicMap 15) (first : Bool) (a : Anchor) :
    sites C hB hd m M first (tagged (.outside a)) = C.boundary.owner (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.ownerAt C hB M a) := by
  have t : DoubleFan.Balanced.ownerCode (K9.Exterior.NineExterior.NormalizedWindows.switches M) a=
      ⟨M.index a.val,M.index_lt _⟩ := by
    apply Fin.ext
    have := M.shift.isLt; have := a.isLt
    cases hr : M.reversed <;>
      simp [DoubleFan.Balanced.ownerCode,K9.Exterior.NineExterior.NormalizedWindows.switches,hr,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index]; omega
  change DoubleFan.Balanced.siteRaw C hB hd (K9.Exterior.NineExterior.NormalizedWindows.switches M) 0 first
    (slide m (tagged (.outside a))) = _
  have relabel : slide m (tagged (.outside a)) = out a := by
    simp only [slide,detag]; rfl
  rw [relabel]
  simp only [DoubleFan.Balanced.siteRaw,out,Fin.val_mk,dite_eq_left a.isLt,t]; rfl

theorem shell (m : CyclicMap 8) (M : CyclicMap 15) (first : Bool) (i : Shell) :
    sites C hB hd m M first (tagged (.shell i)) = DoubleFan.Central.site C hB hd (DoubleFan.Central.shell (sh m i)) := by
  change DoubleFan.Balanced.siteRaw C hB hd (K9.Exterior.NineExterior.NormalizedWindows.switches M) 0 first
    (slide m (tagged (.shell i))) = _
  simp only [slide,detag]
  exact (DoubleFan.Balanced.site_shell C hB hd _ 0 (sh m i) first).trans (by rw [zero_add])

theorem deep (m : CyclicMap 8) (M : CyclicMap 15) (first t : Bool) :
    sites C hB hd m M first (tagged (.deep t)) = DoubleFan.Central.site C hB hd (deepLabel first t) := by
  cases first <;> cases t <;> rfl

theorem rimSite (m : CyclicMap 8) (i : Shell) :
    DoubleFan.Central.site C hB hd (DoubleFan.Central.shell (sh m i))=DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.rimSite C hB hd m i :=
  Classification.GeneralCentralCoreActual.label_shell C C.centralBoundary (DoubleFan.Central.parameters C hB hd) _

theorem adjacentStep (M : CyclicMap 15) (a : Anchor) :
    (if M.reversed then C.boundary.next (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.ownerAt C hB M (a+1))=DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.ownerAt C hB M a
    else C.boundary.next (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.ownerAt C hB M a)=DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.ownerAt C hB M (a+1)) := by
  have := a.isLt; have := M.shift.isLt
  cases hr : M.reversed <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
    apply Fin.ext <;> simp [DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.ownerAt,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,
      DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr,hB,Fin.val_add] <;> omega

theorem neighbors (M : CyclicMap 15) (a : Anchor) : VoronoiAdjacent C.center
    (C.boundary.owner (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.ownerAt C hB M a)) (C.boundary.owner (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.ownerAt C hB M (a+1))) := by
  have step := adjacentStep C hB M a
  have side (i : Fin C.boundary.count) := C.boundary_step_adjacent i
  cases h : M.reversed <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at step
  · rw [←step]; exact side _
  · rw [←step]; exact (side _).symm

theorem across (M : CyclicMap 15) (a : Anchor)
    (ear : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Ordered.Ear C (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.ownerAt C hB M (a+1))) : VoronoiAdjacent C.center
    (C.boundary.owner (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.ownerAt C hB M a)) (C.boundary.owner (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.ownerAt C hB M (a+2))) := by
  have x := adjacentStep C hB M a
  have y := adjacentStep C hB M (a+1)
  rw [show (a+1)+1=a+2 by abel] at y
  change VoronoiAdjacent C.center _ _ at ear
  simp only [C.boundary_next_eq_rotate] at x y ear
  cases h : M.reversed <;> simp only [h,Bool.false_eq_true,ite_true,ite_false] at x y
  · rw [←x,Equiv.symm_apply_apply] at ear
    simpa only [x,y] using ear
  · rw [←y,Equiv.symm_apply_apply] at ear
    simpa only [y,x] using ear.symm

variable (P : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.prof C hB) (m : CyclicMap 8)
    (Q : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.Marks C hB hd P m) (hn : ¬DoubleFan.Central.Chord C hB hd)
abbrev G := DoubleFan.Central.chordless C hB hd hn
variable (A : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.CentralChart.Arrangement (G C hB hd hn) m)

def pattern : Pattern := ⟨DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.w C hB hd P m,Q.tip,A.base,A.width⟩

theorem edge (u v : Site) (test : (pattern C hB hd P m Q hn A).edge u v=true) :
    Touch C (sites C hB hd m (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.frame C hB hd P m) A.first u)
      (sites C hB hd m (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.frame C hB hd P m) A.first v) := by
  let H := pattern C hB hd P m Q hn A
  let M := DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.frame C hB hd P m
  let s := sites C hB hd m M A.first
  have ofs (a b : Anchor) (h : H.ownerEdge a b=true) : Touch C (s (tagged (.outside a))) (s (tagged (.outside b))) := by
    have t : b=a+1 ∨ a=b+1 ∨ (Q.tip=some (a+1) ∧ b=a+2) ∨ (Q.tip=some (b+1) ∧ a=b+2) := of_decide_eq_true h
    dsimp only [s]; rw [outside,outside]; right
    rcases t with rfl | rfl | ⟨ear,rfl⟩ | ⟨ear,rfl⟩
    · exact neighbors C hB M a
    · exact (neighbors C hB M b).symm
    · exact across C hB M a (Q.trueEar _ ear)
    · exact (across C hB M b (Q.trueEar _ ear)).symm
  have rim (i j : Shell) (h : j=i+1 ∨ i=j+1) : Touch C (s (tagged (.shell i))) (s (tagged (.shell j))) := by
    dsimp only [s]; rw [shell,shell]; right
    rcases h with rfl|rfl
    · exact DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.CentralChart.rim_touch (G C hB hd hn) m i
    · exact (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.CentralChart.rim_touch (G C hB hd hn) m j).symm
  have fan (i : Shell) (a : Anchor) (h : H.onFan i a=true) :
      Touch C (s (tagged (.outside a))) (s (tagged (.shell i))) := by
    dsimp only [s]; rw [outside,shell,rimSite]; exact Or.inr (Q.trueFan i a h)
  have sp (i : Shell) (b : Bool) (h : H.side i=b ∨ H.side (i-1)=b) :
      Touch C (s (tagged (.shell i))) (s (tagged (.deep b))) := by
    dsimp only [s]; rw [shell,deep]; right
    rcases h with rfl | rfl
    · exact (A.core i).1
    · have core := (A.core (i-1)).2
      rw [sub_add_cancel] at core
      exact core
  have flip {a b : Fin C.m} : Touch C a b → Touch C b a := fun t=>t.elim (fun e=>Or.inl e.symm) (fun h=>Or.inr h.symm)
  rw [←retag u,←retag v] at test ⊢
  rcases Bool.or_eq_true_iff.mp test with eqn | paid
  · exact Or.inl (congrArg s (of_decide_eq_true eqn))
  cases hu : decode u with
  | outside a =>
    cases hv : decode v with
    | outside b => exact ofs a b (by simpa only [hu,hv,detag] using paid)
    | shell i => exact fan i a (by simpa only [hu,hv,detag] using paid)
    | deep _ => simp [hu,hv,detag] at paid
  | shell i =>
    cases hv : decode v with
    | outside a => exact flip (fan i a (by simpa only [hu,hv,detag] using paid))
    | shell j => exact rim i j (of_decide_eq_true (by simpa only [hu,hv,detag] using paid))
    | deep b => exact sp i b (of_decide_eq_true (by simpa only [hu,hv,detag] using paid))
  | deep b =>
    cases hv : decode v with
    | outside _ => simp [hu,hv,detag] at paid
    | shell i => exact flip (sp i b (of_decide_eq_true (by simpa only [hu,hv,detag] using paid)))
    | deep c =>
      by_cases same : b=c
      · subst c; exact Or.inl rfl
      right; rw [deep,deep]; exact DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.CentralChart.two_deep (G C hB hd hn) A.first b c same

def actual : Realized C hB (pattern C hB hd P m Q hn A) :=
  ⟨DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.frame C hB hd P m,sites C hB hd m (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.frame C hB hd P m) A.first,
    outside C hB hd m (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.OuterChart.frame C hB hd P m) A.first,edge C hB hd P m Q hn A⟩

end
end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Placement
