module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.Bare.Zero10BareBank
public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareRemaining
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.Bare.Zero10BareBank
meta import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareRemaining

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBare
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Model.ZeroBareRemaining Certificates.Ten.Bare.Zero10BareBank Rings.RingMesh
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def core (m : Fin 1976) := triangles 13 (ten m)
def eligible (m : Fin 1976) (ws : List Nat) :=
  let deg:=DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.degree m (DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket.digitCode ws)
  decide ((∀i : Fin 10,4≤deg (Rings.RingRows.shellLabel i)) ∧ ∃v,deg v≤5)
def words (m : Fin 1976) := (DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket.digits 10 17).filter (eligible m)
def remaining (m : Fin 1976) :=
  live (roles m.val).length (words m) (entries m.val)
def scan (m : Fin 1976) :=
  if (shellCaps 10 (ten m)).Nonempty then true else
    let tax:=DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.fee m
    Model.ZeroBareRemaining.run (k:=10) (ten m) (core m) tax.1 tax.2 (roles m.val).toArray (words m) (entries m.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀m : Fin 1976,scan m=true:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm in
theorem physical (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0)
    {m : Fin 1976} {p : Whole.Ten.TenContours.Frame} {w : Code 10} (A : Whole.Ten.TenLowMount.Installation M P hk three hb whole m p w)
    (bound : ∀i,advance w i≤2) :
    ∃ws∈remaining m,DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket.digitCode ws=w:=by
  have bare:¬(shellCaps 10 (ten m)).Nonempty:=fun cap=>DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenCaps.excluded M P hk three hm hb whole S none A bound cap
  have no:w.ear=Option.none:=by have h:=A.word.flag;cases e:w.ear <;> simp_all
  obtain ⟨v,mem,eq⟩:=DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenMulti.words w A.word.total no bound
  have valid:v∈words m:=by
    refine List.mem_filter.mpr ⟨mem,?_⟩
    unfold eligible;rw [eq]
    have good:=DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree.physical M P hk three hm hb whole A none
    exact decide_eq_true ⟨good.1,good.2.1⟩
  have tick:=checked m
  rw [scan,ite_eq_right bare] at tick
  rcases Model.ZeroBareRemaining.brings _ _ _ _ _ tick valid with hole|paid
  · exact ⟨v,by simpa [remaining] using hole,eq⟩
  · obtain ⟨real,r,d,check⟩:=paid
    let mtn:=Whole.Ten.TenLowMount.motion p
    have N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.ten_network M P whole hk three A
    have same:DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (k:=10) (Model.ZeroBareRows.u 10 v)=w:=eq
    exact False.elim (DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical.excluded M P hk hb mtn N real (same.symm ▸ A.mesh) (by decide)
      (Or.inl rfl) hm whole S none A.low (ten_atlas m) r d check)

end
end DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBare
