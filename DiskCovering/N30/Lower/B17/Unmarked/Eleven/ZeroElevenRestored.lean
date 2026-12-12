module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenRestored
open DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredRows DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def framed (m : Fin 664) (w : Code 11) (s : Motion 11) (c : Center) (a : Annulus) (search : Bool := true) :=
  decide (∀j : Fin 11,advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (Model.ZeroBareRows.u 11 a.widths)) j=advance w (s.site j)) &&
    paid m s c a search

def meshArr : Array Center := Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank.mesh.toArray

def attempted (m : Fin 664) (w : Code 11) (search : Bool := true) :=
  (meshArr[m.val]?).any (fun c=>
    (alignments w).any fun (s,key)=>(Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank.index[key]?).any (fun a=>framed m w s c a search))

def symmetries (m : Fin 664) :=
  ((rotations 11).flatMap (fun s=>[(s,false),(s,true)])).filter fun (s,b)=>
    decide (Model.ZeroMovedDisk.stable (eleven m) s b)

def symTable : Array (List (Motion 11 × Bool)) := Array.ofFn symmetries

/-- Restore the quoted 39 central legs on their calibrated disk frame. A new checked
pricing problem is built on the same physical network for every allowed change of labels. -/
def inOrbit (m : Fin 664) : Code 11→Bool :=
  let axes := symTable[m.val]'(by simp [symTable])
  fun w => axes.any fun (s, _) => attempted m (copyWord w s)

set_option maxHeartbeats 0 in
private theorem taxes : ∀m : Fin 664,0≤(fee m).1 ∧ (tick (fee m).2:ℚ)/10000≤(fee m).2:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (hm : M.diagram.m=30)
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb in
theorem no_offer (S : Classification.OriginalShape.Shape M P) (none : ears D=0)
    (low : ∃i∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center i).card≤5)
    {m : Fin 664} {p : Motion 11} {word : Code 11} {inside : Fin 13→Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p (eleven m) inside)
    (H : Synchronized M P hk p whole word) (s : Motion 11) (c : Center) (a : Annulus) (search : Bool := true) :
    framed m word s c a search=false:=by
  cases h:framed m word s c a search with
  | false=>rfl
  | true=>
    obtain ⟨id,yes⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨fit,ok⟩:=Bool.and_eq_true_iff.mp yes
    have f:=of_decide_eq_true fit
    obtain ⟨diag,actual⟩:=DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredRows.chosen ok
    have width:=of_decide_eq_true id
    let axis:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.after p s
    let moved:=Model.ZeroMovedDisk.mounted M P hk N s
    let r:=Model.ZeroBareRows.u 11 a.widths
    have net:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.reframe M P hk hb whole p s H hm none r width
    have pay:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.pay M P hk p N (eleven_atlas m) (by decide)
    have bare : ((0:ℚ):ℝ)≤(fee m).1:=by exact_mod_cast (taxes m).1
    have collar : (((tick (fee m).2:ℚ)/10000):ℝ)≤(fee m).2:=by exact_mod_cast (taxes m).2
    apply False.elim
    apply DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredPhysical.excluded M P hk hb hm whole S none low moved _ _ f net _ _ diag actual
    · simpa [DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredRows.offer] using bare.trans pay.1
    · simpa [DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredRows.offer] using collar.trans pay.2

include hm hb in
theorem physical (S : Classification.OriginalShape.Shape M P) (none : ears D=0)
    (low : ∃i∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center i).card≤5)
    {m : Fin 664} {p : Motion 11} {w : Code 11} {inside : Fin 13→Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p (eleven m) inside)
    (H : Synchronized M P hk p whole w) (search : Bool := true) : attempted m w search=false:=by
  cases g:meshArr[m.val]? with
  | none=>simp [attempted,g]
  | some c=>
    simp only [attempted,g,Option.any_some]
    cases use:(alignments w).any _ with
    | false=>rfl
    | true=>
      obtain ⟨⟨s,key⟩,_,yes⟩:=List.any_eq_true.mp use
      cases ix:Certificates.Eleven.RestoredAnnuli.Zero11RestoredBank.index[key]? with
      | none=>simp [ix] at yes
      | some a=>
        have paid:framed m w s c a search=true:=by simpa [ix] using yes
        rw [no_offer M P hk hb hm whole S none low N H s c a search] at paid;exact Bool.noConfusion paid

include hm hb in
theorem orbit_physical (S : Classification.OriginalShape.Shape M P) (none : ears D=0)
    (low : ∃i∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center i).card≤5)
    {m : Fin 664} {p : Motion 11} {w : Code 11} {inside : Fin 13→Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p (eleven m) inside)
    (H : Synchronized M P hk p whole w) : inOrbit m w=false:=by
  cases answer:inOrbit m w with
  | false=>rfl
  | true=>
    obtain ⟨⟨s,b⟩,valid,yes⟩:=List.any_eq_true.mp answer
    have hsym : symTable[m.val]'(by simp [symTable]) = symmetries m := by simp [symTable]
    rw [hsym] at valid
    have same : Model.ZeroMovedDisk.stable (eleven m) s b:=
      of_decide_eq_true (List.mem_filter.mp valid).2
    have names:=Model.ZeroMovedDisk.stabilized M P hk N s b same
    have sync:=Model.ZeroMovedDisk.mesh M P hk hb hm whole H none s
    dsimp only at yes
    rw [physical M P hk hb hm whole S none low names sync] at yes
    exact Bool.noConfusion yes

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenRestored
