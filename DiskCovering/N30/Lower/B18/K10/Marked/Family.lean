module

public import DiskCovering.N30.Lower.B18.K10.Marked.Words

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFamily
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedWords DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels
open scoped Classical

def families (b : Nat) := if b=3 then DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapFieldThree.bank else DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapFieldTwo.bank
def available (b : Nat) (C : Finset Tile) (wide : Bool) (s : Fin 10) :=
  (families b).toList.any fun item=>item.pattern.wide==wide && DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.centered item.pattern.center &&
    [false,true].any (fun rev=>decide (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.rendered item.pattern.center s rev=C))

/-- The central test is independent of all ten receiver counts. -/
def table (b : Nat) (C : Finset Tile) (wide : Bool) := Vector.ofFn (available b C wide)
def marked (b : Nat) (C : Finset Tile) (p : Profile) := match p.zeros with
  | [s]=>(p.narrow && (table b C false).get s) || (p.broad && (table b C true).get s)
  | _=>false

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem excluded (hm : M.diagram.m=30) (one : ears D=1) (C : Finset Tile)
    (src : C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (wide : Bool) (s : Fin 10) (only : zeroList (Fans.B18Actual.FanChart.word R)=[s])
    (domain : both R wide=true) (stock : (table T.b C wide).get s=true) : False:=by
  have raw:Stars.B18Actual.TenStarBudget.region C W=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y:=by
    rw [src]
    unfold Stars.B18Actual.TenStarBudget.region DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.annulus DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.raw
    simp only [DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter,Finset.union_assoc]
  obtain ⟨j,k,tag⟩ : ∃j k,T.tag=some (j,k):=by
    cases h:T.tag with
    | none=>have no:=T.tag_ear.mp h;omega
    | some p=>exact ⟨p.1,p.2,rfl⟩
  obtain ⟨t,i,number,off,skip⟩:=T.port j k tag
  have tag':((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).ear)=some (j,k):=tag
  have ti: Fin.ofNat 10 j=t:=by rw [number];apply Fin.ext;change _%10=_;exact Nat.mod_eq_of_lt t.isLt
  simp only [table,Exact.Certificate.FiniteTable.vector_get_ofFn,available,List.any_eq_true,Bool.and_eq_true] at stock
  obtain ⟨row,_,⟨width,centered⟩,rev,_,matching⟩:=stock
  have center:DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.rendered row.pattern.center s rev=C:=of_decide_eq_true matching
  have id:row.pattern.wide=wide:=eq_of_beq width
  let w:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.reading W s rev t i.val
  have read:w∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.words wide:=by
    apply enters
    simp only [both,only,tag'] at domain
    have chosen:=List.all_eq_true.mp domain rev (by cases rev <;> simp)
    simpa only [←T.read,ti,off,w] using chosen
  have real:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRead.realizes W s rev t i skip
  have fits:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus.mount row.pattern.center centered wide w read s rev
  rw [center,←real] at fits
  change DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits _ _ (Stars.B18Actual.TenStarBudget.region C W)=true at fits
  rw [raw] at fits
  have on:w∈DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapField.inputs row.pattern:=by
    unfold DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapField.inputs
    rw [id]
    cases wide <;> exact read
  exact DiskCovering.N30.Lower.B18.Caps.Fields.B18Actual.CapField.at_frame M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge row.pool row.pattern row.complete
    w on _ rev fits

include hb in
theorem physical (hm : M.diagram.m=30) (one : ears D=1) (C : Finset Tile)
    (src : C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) : marked T.b C (describe R)=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  unfold marked at yes
  split at yes
  next s h=>
    rcases Bool.or_eq_true_iff.mp yes with first|second
    · obtain ⟨p,q⟩:=Bool.and_eq_true_iff.mp first
      exact excluded M T hb hm one C src false s h p q
    · obtain ⟨p,q⟩:=Bool.and_eq_true_iff.mp second
      exact excluded M T hb hm one C src true s h p q
  next=>contradiction

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFamily
