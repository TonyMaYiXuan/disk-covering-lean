module

public import DiskCovering.N30.Lower.B17.Whole.Ten.TenHighMarks
public import DiskCovering.N30.Lower.B17.Rings.RingTurns
public import DiskCovering.N30.Lower.B17.Ordered.Arcs.ShortPaths
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenHighMarks
meta import DiskCovering.N30.Lower.B17.Ordered.Arcs.ShortPaths
meta import DiskCovering.N30.Lower.B17.Rings.RingTurns

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenHighOrdered
open Root (radius_lt_upperRadius upperRadiusQ)
open Rings.RingRows Rings.RingMesh DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch DiskCovering.N30.Lower.B17.Whole.Ten.TenHighPrice DiskCovering.N30.Lower.B17.Ordered Ordered.Arcs
open scoped Fin.NatCast

def tariff (triangle : Bool) := if triangle then triangleKey else pathKey
def mounting (triangle : Bool) : Address := if triangle then ⟨2,432746,none⟩ else ⟨3,435818,none⟩

def oldRows (t : Bool) := (DiskCovering.N30.Lower.B17.HighDegree.sourceEdges (tariff t)).getD []
def oldFace (t : Bool) (i : Fin 41) : Finset (Fin 30) :=
  ((oldRows t).filterMap fun e=>if e.1=47+i.val then some ((e.2-17:ℕ):Fin 30) else none).toFinset

def placeRow (t : Bool) (i : Fin 41) : Row 10 :=
  let a:=mounting t
  ((allRows a.code (source a.model)).find? fun r=>
    (Finset.univ.image (r.corners a.code))==oldFace t i).getD (.rim 0)

def «matches» (t : Bool) (e : Nat×Nat) : Prop :=
  (∃j : Fin 17,e=(j.val,17+j.val) ∨ e=(j.val,17+(j+1).val)) ∨
  ∃i : Fin 41,∃j : Fin 3,e=(47+i.val,17+((placeRow t i).corners (mounting t).code j).val)
instance (t e) : Decidable («matches» t e):=by unfold «matches»;infer_instance

theorem source_matches : ∀t : Bool,
    (∀i,(placeRow t i).good (mounting t).code (source (mounting t).model)=true) ∧
    ∀e∈oldRows t,«matches» t e := by native_decide

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Wheel.PolarChordDistance
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (deepSites M.diagram.center).card=3) (hm : M.diagram.m=30)
variable (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram) (p : Mount)
local notation "D" => M.diagram

private def position (inside : Fin 13→Fin M.diagram.m) (f : Fin 41→M.diagram.Face) (v : Fin 88) : Point :=
  if h:v.val<17 then pinPoint M P hk hb (motion p) ⟨v.val,h⟩
  else if h2:v.val<47 then Rings.RingRows.mirror (motion p).back (M.diagram.center (siteName M P hk hb (motion p) inside ⟨v.val-17,by omega⟩))
  else Rings.RingRows.mirror (motion p).back (M.diagram.witness (f ⟨v.val-47,by omega⟩))

private theorem at_pin (inside : Fin 13→Fin M.diagram.m) (f : Fin 41→M.diagram.Face) (j : Fin 17) :
    position M P hk hb p inside f (lab j.val)=pinPoint M P hk hb (motion p) j:=by
  have h:j.val<88:=by omega
  simp [position,lab,Nat.mod_eq_of_lt h,j.isLt]

private theorem at_center (inside : Fin 13→Fin M.diagram.m) (f : Fin 41→M.diagram.Face) (j : Fin 30) :
    position M P hk hb p inside f (lab (17+j.val))=
      Rings.RingRows.mirror (motion p).back (M.diagram.center (siteName M P hk hb (motion p) inside j)):=by
  have h:17+j.val<88:=by omega
  have h':17+j.val<47:=by omega
  simp [position,lab,Nat.mod_eq_of_lt h,h']
private theorem at_face (inside : Fin 13→Fin M.diagram.m) (f : Fin 41→M.diagram.Face) (j : Fin 41) :
    position M P hk hb p inside f (lab (47+j.val))=Rings.RingRows.mirror (motion p).back (M.diagram.witness (f j)):=by
  have h:47+j.val<88:=by omega
  have off:¬47+j.val<17:=by omega
  have off':¬47+j.val<47:=by omega
  simp [position,lab,Nat.mod_eq_of_lt h,off,off']

include hm whole in
theorem excluded (t : Bool) (shape : mountGraph p=raw M P hk three) (modelEq : (mounting t).model=model p)
    (w : Code 10) (same : (mounting t).code=w) (net : Mesh M P hk hb (motion p) w) : False := by
  let inside:=naming M P hk three p
  let a:=mounting t
  let real (i : Fin 41):=actual_face M P hk hb (motion p) inside (source a.model)
    (modelEq.symm ▸ installed_core M P hk three hm hb whole p shape) (shell_name M P hk three p)
    w net (placeRow t i) (same ▸ (source_matches t).1 i)
  let f (i : Fin 41):=(real i).choose
  let z:=position M P hk hb p inside f
  have upper:M.diagram.rho^2≤(DiskCovering.N30.Lower.B17.Ordered.radius:ℝ)^2:=by
    change M.diagram.rho^2≤(upperRadiusQ:ℝ)^2
    exact pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2
  have rods:RatedRods (tariff t) z:=by
    intro e he
    rcases (source_matches t).2 e he with ⟨i,h|h⟩|⟨i,j,h⟩
    · subst e;change sqDist (position M P hk hb p inside f (lab i.val)) (position M P hk hb p inside f (lab (17+i.val)))≤_
      rw [at_pin,show (17+i.val:ℕ)=17+(ownerId i).val from rfl,at_center M P hk hb p inside f (ownerId i),pinPoint,outer_name,Rings.RingRows.mirror_dist]
      exact (net.pins i).2.1.trans upper
    · subst e;change sqDist (position M P hk hb p inside f (lab i.val)) (position M P hk hb p inside f (lab (17+(i+1).val)))≤_
      rw [at_pin,show (17+(i+1).val:ℕ)=17+(ownerId (i+1)).val from rfl,at_center M P hk hb p inside f (ownerId (i+1)),pinPoint,outer_name,Rings.RingRows.mirror_dist]
      exact (net.pins i).2.2.trans upper
    · subst e;change sqDist (position M P hk hb p inside f (lab (47+i.val))) (position M P hk hb p inside f (lab (17+((placeRow t i).corners (mounting t).code j).val)))≤_
      rw [at_face,at_center,Rings.RingRows.mirror_dist,same]
      exact (M.diagram.witness_rods (f i) ((real i).choose_spec j)).trans upper
  obtain ⟨x,xp,xg⟩:=Rings.RingTurns.physical M P hk hb (motion p)
  have lifts:UnitLifts z x:=by
    intro i;rw [show z (lab i.val)=_ from at_pin M P hk hb p inside f i,xp]
    simp [polarPoint,boundaryPoint]
  have gaps: Allows gapLimits x:=by
    intro l hl;obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have h:=xg i
    rcases hi with rfl|rfl <;> by_cases cut:i+1 < i <;>
      norm_num [Classification.OwnerRealizations.gap,Ordered.Arcs.Limit.Holds,Ordered.Arcs.Limit.cost,Ordered.Arcs.turn,cut] at h ⊢ <;> linarith
  cases t
  · exact path_physical_exit z x rods lifts gaps
  · exact triangle_physical_exit z x rods lifts gaps
end
end DiskCovering.N30.Lower.B17.Whole.Ten.TenHighOrdered
