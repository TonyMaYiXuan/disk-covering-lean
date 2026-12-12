module

public import DiskCovering.N29.Lower.B15.Four.RecipePhysical
meta import DiskCovering.N29.Lower.B15.Four.RecipePhysical

@[expose] public section
namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain
open K10.Classification.OwnerAnnulus.Fifteen.Ten (offset)
theorem claw_ten : group 1 ⟨0,by decide⟩ 10=true := by native_decide
theorem claw_hit {R : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour.Recipe} (real : R.Valid) (required : Required R.faces)
    (k : R.k=1) (o : R.offset.val=0) (w : R.width=10) :
    ∃ H : Hit,lookup R.faces=some H := by
  cases R with
  | mk t p c b=>
    change t=1 at k
    subst t
    change p.val=0 at o
    have eq : p=⟨0,by decide⟩:=Fin.ext o
    apply group_sound _ real required
    change group 1 p _=true
    rw [w,eq]
    exact claw_ten
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Reading)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (offset)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour

def checkAll : Bool:=(List.finRange 4).all fun k=>(List.finRange (sourceWalk.get k).length).all fun p=>
  (List.range 6).all fun t=>group k p (5+t)

theorem all_groups (ok : checkAll=true) (R : Recipe) (v : R.Valid) :
    group R.k R.offset R.width=true:=by
  have k:=List.all_eq_true.mp ok R.k (List.mem_finRange _)
  have p:=List.all_eq_true.mp k R.offset (List.mem_finRange _)
  have a:=v.1
  have b:=v.2.1
  have t:=List.all_eq_true.mp p (R.width-5) (List.mem_range.mpr (by omega))
  simpa only [show 5+(R.width-5)=R.width by omega] using t

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def Routed (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n) : Prop:=
  ∀ sz : m=10,∀ Z : Named D Q (fun j=>v (finCongr sz.symm j)),
    (Z.plan.k=1 ∧ Z.plan.offset.val=0 ∧ Z.plan.width=10 → ∃ H : Hit,lookup Z.plan.faces=some H ∧ Nonempty (Reading H.1 D Q)) ∧
    (group Z.plan.k Z.plan.offset Z.plan.width=true → ∃ H : Hit,lookup Z.plan.faces=some H ∧ Nonempty (Reading H.1 D Q))

theorem route {v : Fin m→Fin n} (physical : Admitted D Q v) : Routed D Q v:=by
  intro sz Z
  have need:=physical sz Z
  constructor
  · rintro ⟨k,p,w⟩
    obtain ⟨H,h⟩:=claw_hit Z.valid need k p w
    exact ⟨H,h,placed Z h⟩
  · intro all
    exact covered Z need all

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain
