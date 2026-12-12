module

public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeAnnuli.Zero10ThreeAnnuli
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.ThreeAnnuli.Zero10ThreeAnnuli
meta import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenFront
open DiskCovering.Geometry.Basic (length)
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeAnnuli DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem normal : (allDigits 10 17).all (checkedRep 10)=true:=by native_decide

/-- Index first by the first four cumulative owners. Within the bucket each possible
price still checks all eleven cumulative bounds and every individual original path. -/
def «prefix» (v : List Nat) := (v.scanl (·+·) 0).take 5
def catalog := Certificates.Ten.ThreeAnnuli.Zero10ThreeAnnuli.rows
def book : Std.HashMap (List Nat) (List Nat):=
  catalog.zipIdx.foldl (fun h (p,i)=>
    let key:=p.box.lo.take 5
    h.insert key (i::h.getD key [])) {}
def covered (v : List Nat) :=
  (book.getD («prefix» v) []).any (fun i=>catalog.toArray[i]?.any (DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeAnnuli.fits 10 v))
def residual := (domain 10).filter (fun v=>!covered v)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem prices : catalog.all (DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeAnnuli.check 10)=true:=by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem counts : (domain 10).length=5070 ∧ residual.length≤348:=by native_decide

noncomputable section
theorem physical {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=10) (hb : M.diagram.B=17) (hm : M.diagram.m=30)
    (whole : originalBlock M.root=Q M.diagram) (S : Classification.OriginalShape.Shape M P) (no : ears M.diagram=0)
    (low : ∃v∈Q M.diagram,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    {w : Code 10} (m : Motion 10) (sync : Synchronized M P hk m whole w)
    (wide : ∃j,advance w j=3) : rep w∈residual:=by
  have none:w.ear=Option.none:=by have h:=sync.flag;cases e:w.ear <;> simp_all
  have ok:=membership w none sync.total normal wide
  apply List.mem_filter.mpr
  refine ⟨ok,?_⟩
  cases paid:covered (rep w) with
  | false=>rfl
  | true=>
    obtain ⟨i,_,use⟩:=List.any_eq_true.mp paid
    cases atI:catalog.toArray[i]? with
    | none=>simp [atI] at use
    | some r=>
      have fits:DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeAnnuli.fits 10 (rep w) r=true:=by simpa [atI] using use
      have member:catalog[i]?=some r:=by simpa using atI
      exact False.elim (DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeAnnuli.physical M P hk (Or.inl rfl) hb hm whole S no low m sync (firstThree w)
        (rep w) (readWord w (firstThree w)) r (List.all_eq_true.mp prices r (List.mem_of_getElem? member)) fits)

end
end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenFront
