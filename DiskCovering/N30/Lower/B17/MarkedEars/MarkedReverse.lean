module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse
open Rings.RingMesh DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
variable {k : Nat} [NeZero k]

def flip (p : Motion k) : Motion k:=⟨p.start,!p.back⟩

theorem site_flip (p : Motion k) (i : Fin k) : (flip p).site i=p.site (-i):=by
  cases b:p.back <;> simp [flip,Rings.RingMesh.Motion.site,b,sub_eq_add_neg]

def reflect (w : Code k) : Code k:=⟨fun j=>w.step (-j),some (0,0)⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=k) (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm in
/-- A marked receiver taking exactly two owner steps has the same zero-offset ear in either orientation. -/
theorem original (one : ears D=1) (q : Motion k) (w : Code k) (tag : w.ear=some (0,0))
    (sync : Synchronized M P hk q whole w) (two : advance w 0=2) :
    Synchronized M P hk (flip q) whole (reflect w) ∧ Mesh M P hk hb (flip q) (reflect w):=by
  obtain ⟨v,V⟩:=Rings.RingMesh.physical M P hk (flip q) whole hm hb one.le
  have same (j : Fin k) : advance v j=advance w (-j):=by
    rw [V.steps,sync.steps];simp only [receiver,site_flip]
  have at0:advance v 0=2:=by simpa only [neg_zero,two] using same 0
  have width : widthAt v 0=1:=by
    rw [V.widths]
    have z:receiver hk (flip q) 0=receiver hk q 0:=by simp [receiver,site_flip]
    rw [z,←sync.widths,widthAt,fee,tag,two];simp
  have etag:v.ear=some (0,0):=by
    cases h:v.ear with
    | none=>simp only [widthAt,fee,h,Nat.sub_zero,at0] at width;omega
    | some t=>
      obtain ⟨j,a⟩:=t
      have j0:j=0:=by
        by_contra ne
        simp only [widthAt,fee,h,ite_eq_right (Ne.symm ne),Nat.sub_zero,at0] at width
        omega
      subst j
      have room:=(V.location 0 a h).1
      have off:a=0:=Fin.ext (by omega)
      rw [off]
  have identity:v=reflect w:=by
    cases v with
    | mk steps flag=>
      have components:steps=fun j=>w.step (-j):=funext fun j=>Fin.ext (same j)
      cases components
      simpa only [reflect,Rings.RingMesh.Code.mk.injEq,true_and] using etag
  subst v
  exact ⟨V,Rings.RingMesh.mesh M P hk hb (flip q) whole V one.le⟩

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse
