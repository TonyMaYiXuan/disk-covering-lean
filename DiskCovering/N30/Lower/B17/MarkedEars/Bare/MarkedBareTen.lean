module

public import DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBarePlan
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Ten.BareBoxes.EarTenBareBoxes
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Ten.BareBoxes.EarTenBareRanges
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedBalancedSource
meta import DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBarePlan
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Ten.BareBoxes.EarTenBareBoxes
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Ten.BareBoxes.EarTenBareRanges
meta import DiskCovering.N30.Lower.B17.MarkedEars.MarkedBalancedSource

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareTen
open Unmarked.ZeroTaxAtlas Unmarked.ZeroTaxPhysical Unmarked.Model.ZeroBoxRows Rings.RingMesh Caps.MarkedCapMarket DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBarePlan
open DiskCovering.N30.Lower.B17.BareCollar Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier

def batch (m : Fin 1976) (fs : Cells) (ts : List Triangle) : List Box :=
  let key:=locator m fs ts
  let range:=Certificates.Ten.BareBoxes.EarTenBareRanges.ranges.find? (fun a=>a.1==key)
  match range with
  | none=>[]
  | some (_,i,n)=>(Certificates.Ten.BareBoxes.EarTenBareBoxes.rows.drop i).take n

def cover (m : Fin 1976) (fs : Cells) (s : Motion 10) (b h : ℚ) : Bool:=
  let ts:=fsAt fs s
  let boxes:=(batch m fs ts).filter (DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareBox.check ts)
  (domain 10).all fun v=>
    let w:=digits (k:=10) v
    (!decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.feasible fs s w)) ||
      Certificates.Ten.BareShort.EarTenBareShort.rows.any (short b h w) ||
      boxes.any (fun r=>Unmarked.ZeroBoxLookup.inBox r w && DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareBox.mounts ts v r)

def verified (m : Fin 1976) : Bool:=
  let fs:=Unmarked.ZeroTaxAtlas.ten m
  let i:=find 10 fs
  let b:=debit (bare i).val
  let h:=joint i
  if shellCaps 10 fs=∅ ∧ DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.licit 10 fs ∧ h<277/100 then
    (Unmarked.ZeroMarket.rotations 10).all (fun s=>cover m fs s b h)
  else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 350000 in
private theorem bills : ∀m : Fin 1976,verified m=true:=by native_decide

set_option maxRecDepth 300000 in
private theorem shorts : Certificates.Ten.BareShort.EarTenBareShort.rows.all
    (fun r=>DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.check 10 r && DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBarePlan.geometry r)=true:=by native_decide

private theorem fourteen : ∀m : Fin 1976,(Unmarked.ZeroTaxAtlas.ten m).card=14:=by native_decide

noncomputable section
open scoped BigOperators
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=10) (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb whole in
theorem excluded (three:(deepSites M.diagram.center).card=3) (S:Classification.OriginalShape.Shape M P) (ear:ears D=1)
    {m : Fin 1976} {p : Whole.Ten.TenContours.Frame} {v : Code 10}
    (A : Whole.Ten.TenLowMount.Installation M P hk three hb whole m p v)
    (bound : ∀j,advance v j≤2) (naked : shellCaps 10 (Unmarked.ZeroTaxAtlas.ten m)=∅) : False:=by
  let fs:=Unmarked.ZeroTaxAtlas.ten m
  let i:=find 10 fs
  let b:=debit (bare i).val
  let h:=joint i
  let u:=Whole.Ten.TenLowMount.motion p
  have small (j : Fin P.size) : B18.Planar.B18Actual.RunGeometry.steps M P whole j≤2:=by
    let z:=(rimOrder hk u).symm j
    have eq:receiver hk u z=j:=by rw [←order_apply];exact (rimOrder hk u).apply_symm_apply j
    rw [←eq,←A.word.steps];exact bound _
  obtain ⟨q,w,sync,tag,wide,two,normal⟩:=Caps.MarkedCapExit.normalize M P hk hm hb whole ear small
  let N:=Unmarked.ZeroTaxOriginal.ten_network M P whole hk three A
  let s:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative u q
  have sites:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relabel u q
  have taxes:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedJointLimit.eligible M P hk hm hb whole S ear u N (ten_atlas m) (by decide)
  have deg:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.deep_rules M P hk hm hb whole u N S (fourteen m) (Or.inl rfl) ear q s sites w sync
  have good:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.rules M P hk hm hb whole u N S (fourteen m) (by decide) q s sites w sync A.low
  have allFrames:(Unmarked.ZeroMarket.rotations 10).all (fun frame=>cover m fs frame b h)=true:=by
    have hbm := bills m
    unfold verified at hbm
    rwa [ite_eq_left ⟨naked, deg, taxes⟩] at hbm
  have ready:=List.all_eq_true.mp allFrames s (frames s)
  obtain ⟨mesh⟩ : Nonempty (Mesh M P hk hb q w):=⟨Rings.RingMesh.mesh M P hk hb q whole sync ear.le⟩
  let ws:=spelling w
  have wm:ws∈domain 10:=in_domain w tag sync.total wide two normal
  have eq:digits ws=w:=decode_spelling tag
  have pay:=List.all_eq_true.mp ready ws wm
  rcases Bool.or_eq_true_iff.mp pay with simple|boxes
  · rcases Bool.or_eq_true_iff.mp simple with invalid|cheap
    · have yes:decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.feasible fs s (digits ws))=true:=decide_eq_true (eq.symm ▸ good)
      simp only [yes,Bool.not_true] at invalid
      exact Bool.false_ne_true invalid
    · obtain ⟨r,rm,eligible⟩:=List.any_eq_true.mp cheap
      obtain ⟨paid,geom⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp shorts r rm)
      exact DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBarePlan.spent M P hk hm hb whole S ear A.low u q N (ten_atlas m) w mesh r paid geom (eq ▸ eligible)
  · obtain ⟨r,rm,hit⟩:=List.any_eq_true.mp boxes
    have checked:DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareBox.check (fsAt fs s) r=true:=(List.mem_filter.mp rm).2
    have mounted:DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareBox.mounts (fsAt fs s) ws r=true:=(Bool.and_eq_true_iff.mp hit).2
    let ds:=Caps.MarkedCapFrames.best fs s
    have core:=Caps.MarkedCapFrames.matched M P hk u N s ds
    have sh:=Caps.MarkedCapFrames.shallow M P hk u q s sites N ds (by decide)
    have mesh' : Mesh M P hk hb q (DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareBox.blank ws).word := by
      change Mesh M P hk hb q (digits ws); rwa [eq]
    exact DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareBox.original M P hk hm hb ear q ws mesh' _ sh _ core r checked mounted

include hm hb whole in
/-- Every ten-shell low-degree competitor having exactly one ear has a genuine three-step receiver. -/
theorem original (three:(deepSites M.diagram.center).card=3) (S:Classification.OriginalShape.Shape M P) (ear:ears D=1)
    (low:∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5) :
    ∃m : Fin 1976,∃p : Whole.Ten.TenContours.Frame,∃w : Code 10,Whole.Ten.TenLowMount.Installation M P hk three hb whole m p w ∧
      ∃j,advance w j=3:=by
  obtain ⟨m,p,w,A,branch⟩:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedBalancedSource.ten M P hm hb whole hk three S ear low
  refine ⟨m,p,w,A,?_⟩
  rcases branch with wide|naked
  · exact wide
  · by_contra no
    have small j : advance w j≤2:=by
      have lim:advance w j<4:=(w.step j).isLt
      by_contra h;exact no ⟨j,by omega⟩
    exact excluded M P hk hm hb whole three S ear A small naked

end
end DiskCovering.N30.Lower.B17.MarkedEars.Bare.MarkedBareTen
