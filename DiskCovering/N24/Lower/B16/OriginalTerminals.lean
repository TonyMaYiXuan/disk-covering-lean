module

public import DiskCovering.N24.Lower.B16.StressRodWindows
public import DiskCovering.N24.Lower.B16.Stresses.Catalog
public import DiskCovering.N24.Lower.B16.Paths
meta import DiskCovering.N24.Lower.B16.StressRodWindows
meta import DiskCovering.N24.Lower.B16.Stresses.Catalog
meta import DiskCovering.N24.Lower.B16.Paths

@[expose] public section

namespace DiskCovering.N24.Lower.B16.OriginalTerminals
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.B16.OriginalRodLabels DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget DiskCovering.N24.Lower.B16.PathExclusion

def shape (r : DiskCovering.N24.Lower.B16.StressPacket.Row) : Bool :=
  (((rodList r).all legal && r.groups.all (fun g => !g.prices.isEmpty)) &&
    r.units.all (fun e => decide (24≤e.1.val ∧ e.1.val<40))) && DiskCovering.N24.Lower.B16.StressRodWindows.check r

theorem source_shapes : DiskCovering.N24.Lower.B16.Stresses.tables.all (fun block => block.val.all shape)=true := by native_decide
theorem path_shapes : Paths.Block000.rows.all (fun r => r.rods.all legal)=true := by native_decide

theorem stress_shape (i : Fin DiskCovering.N24.Lower.B16.Stresses.checkedRows.val.size) :
    shape (DiskCovering.N24.Lower.B16.Stresses.checkedRows.val.get i)=true := by
  have mem : DiskCovering.N24.Lower.B16.Stresses.checkedRows.val.get i∈(DiskCovering.N24.Lower.B16.Stresses.tables.map Subtype.val).flatten :=
    List.get_mem _ _
  obtain ⟨ls,member,inside⟩ := List.mem_flatten.mp mem
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp member
  exact List.all_eq_true.mp (List.all_eq_true.mp source_shapes b mb) _ inside

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (hb : D.B=16)

theorem stress_excludes (hu : D.rho≤comparisonRadius) (S : ActualAnnulus D)
    (r : DiskCovering.N24.Lower.B16.StressPacket.Row) (ok : DiskCovering.N24.Lower.B16.StressPacket.check r=true) (sh : shape r=true)
    (X : Match D hb (rodList r)) (deep : X.sites 23=S.root.val) : False := by
  obtain ⟨a,schur⟩ := DiskCovering.N24.Lower.B16.StressPacket.checked ok
  simp only [shape,Bool.and_eq_true] at sh
  obtain ⟨⟨⟨legalR,nonempty⟩,units⟩,windows⟩ := sh
  have bound : D.rho^2≤(comparisonQ:ℝ)^2 :=
    (sq_le_sq₀ D.radius_nonneg (by norm_num [comparisonQ])).mpr hu
  obtain ⟨m,hm,axes⟩ := DiskCovering.N24.Lower.B16.StressRodWindows.bounds D hb r X hu legalR windows
  apply DiskCovering.N24.Lower.Exact.Kernels.SignedBudget.sound r.stress schur X.place
  · intro g hg
    have mem : g∈r.groups := hg
    have non : g.prices≠[] := by
      have t := List.all_eq_true.mp nonempty g mem
      intro e
      simp [e] at t
    obtain ⟨t,ht,he⟩ := pins_have_one_radius D X.place g
      (group_pins D hb r X legalR g mem non)
    exact ⟨t,ht.trans bound,he⟩
  · intro e he
    have mem : e∈r.units := he
    obtain ⟨lo,hi⟩ := of_decide_eq_true (List.all_eq_true.mp units e mem)
    let k : Port := ⟨e.1.val-24,by omega⟩
    have eq : e.1=pin k := Fin.ext (by change e.1.val=24+(e.1.val-24);omega)
    rw [eq,X.at_pin]
    exact D.boundary.switch_unit _
  · intro e he
    have eq : e=(23,r.originPrice) := List.mem_singleton.mp he
    have H := cell_distance_le D.covering S.at_origin
    have site23 : (23:V)=siteNode 23 := rfl
    rw [eq]
    change sqNorm (X.place (23:V))≤_
    rw [site23,X.at_site,deep]
    apply le_trans _ bound
    convert H using 1
    dsimp [sqNorm,sqDist]
    ring
  · intro span hs
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp (show span∈r.axes.map StressPacket.Axis.span from hs)
    exact DiskCovering.N24.Lower.B16.StressRodWindows.projected D hb X hm v (a v mem) (axes v mem)
  · exact DiskCovering.N24.Lower.B16.OriginalSwitchEnergy.floor D hb hu X.place X.at_pin

/-- Physical refutation of every one of the 1,544 sparse original signed
forms. The caller supplies only a finite incidence map and the deep label. -/
theorem stress (hu : D.rho≤comparisonRadius) (S : ActualAnnulus D)
    (i : Fin DiskCovering.N24.Lower.B16.Stresses.checkedRows.val.size)
    (X : Match D hb (rodList (DiskCovering.N24.Lower.B16.Stresses.checkedRows.val.get i)))
    (deep : X.sites 23=S.root.val) : False :=
  stress_excludes D hb hu S _ (DiskCovering.N24.Lower.B16.Stresses.checkedRows.property i) (stress_shape i) X deep

/-- Physical refutation of each of the eleven short-walk terminals from the
same finite face/switch binding. -/
theorem path (hu : D.rho≤comparisonRadius) (i : Fin Paths.Block000.rows.length)
    (X : Match D hb (Paths.Block000.rows.get i).rods) : False :=
  path_excludes D hb hu (Paths.Block000.rows.get i)
    (List.all_eq_true.mp Paths.Block000.accepted _ (List.get_mem _ i))
    (List.all_eq_true.mp path_shapes _ (List.get_mem _ i)) X

end
end DiskCovering.N24.Lower.B16.OriginalTerminals
