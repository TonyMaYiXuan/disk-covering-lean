module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroShortExit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement
open DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Rings.RingMesh
open DiskCovering.N30.Lower.B17.BareCollar DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical BigOperators Fin.NatCast
variable {k : ℕ} [NeZero k]

def after (p s : Motion k) : Motion k:=⟨p.site s.start,xor p.back s.back⟩

theorem after_site (p s : Motion k) (j : Fin k) : (after p s).site j=p.site (s.site j):=by
  cases a:p.back <;> cases b:s.back <;> simp [after,Rings.RingMesh.Motion.site,a,b] <;> abel

def lift (s : Motion k) (t : Leaves.K9.LeafNineTariff.Triangle) : Cell:=
  {(s.site (t.1:Fin k)).val,(s.site (t.2.1:Fin k)).val,(s.site (t.2.2:Fin k)).val}

def fits (fs : Cells) (w : Code k) (s : Motion k) (r : Rate) : Prop :=
  (∀j,advance (code r) j=advance w (s.site j)) ∧ (∀t∈r.caps,lift s t∈fs) ∧
    (r.baseTax:ℚ)/10000≤DiskCovering.N30.Lower.B17.BareCollar.debit (bare (find k fs)).val ∧
    (r.collarTax:ℚ)/10000≤joint (find k fs)
instance (fs : Cells) (w : Code k) (s : Motion k) (r : Rate) : Decidable (fits fs w s r):=by unfold fits;infer_instance

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=k) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

theorem reframe (p s : Motion k) {w : Code k} (sync : Synchronized M P hk p whole w)
    (hm : M.diagram.m=30) (none : ears D=0) (r : Rate)
    (width : ∀j,advance (code r) j=advance w (s.site j)) : Mesh M P hk hb (after p s) (code r):=by
  obtain ⟨v,align⟩:=Rings.RingMesh.physical M P hk (after p s) whole hm hb (by omega)
  have step (j : Fin k) : v.step j=(code r).step j:=by
    apply Fin.ext
    change advance v j=advance (code r) j
    rw [width,align.steps,sync.steps]
    exact congrArg _ (by rw [receiver,receiver,after_site])
  have flag:=align.flag
  rw [none] at flag
  have mark : v.ear=Option.none:=by cases e:v.ear <;> simp_all
  have equal : v=code r:=by
    cases v with
    | mk t e=>
      cases e
      · simp only [DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code]
        congr 1
        exact funext step
      · simp at mark
  exact equal ▸ Rings.RingMesh.mesh M P hk hb (after p s) whole align (by omega)

include hb in
theorem physical (sz : k=10 ∨ k=11) (hm : M.diagram.m=30) (S : Classification.OriginalShape.Shape M P)
    (none : ears D=0) (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (p : Motion k) {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk p fs inside)
    (atlas : TrueAtlas k fs) {w : Code k} (sync : Synchronized M P hk p whole w)
    (s : Motion k) (r : Rate) (fit : fits fs w s r) (chartPaid : chartOK k r) (paid : check k r=true) : False:=by
  have phys := reframe M P hk hb whole p s sync hm none r fit.1
  have existsCaps:RawCaps M P hk (after p s) r:=by
    intro t tm
    obtain ⟨f,fm,eq⟩:=N.original (lift s t) (fit.2.1 t tm)
    refine ⟨f,fm,?_⟩
    rw [eq]
    simp only [lift,Finset.image_insert,Finset.image_singleton,N.shallow,capSites,Model.ZeroFaceSign.vertex,
      receiver,after_site]
  have sums:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.pay M P hk p N atlas (by omega)
  have small:((r.baseTax:ℚ)/10000:ℝ)≤(DiskCovering.N30.Lower.B17.BareCollar.debit (bare (find k fs)).val:ℝ):=by exact_mod_cast fit.2.2.1
  have large:((r.collarTax:ℚ)/10000:ℝ)≤(joint (find k fs):ℝ):=by exact_mod_cast fit.2.2.2
  apply DiskCovering.N30.Lower.B17.Unmarked.ZeroShortExit.excluded M P hk hb (after p s) phys chartPaid existsCaps sz hm whole S none low paid
  · simpa using small.trans sums.1
  · simpa using large.trans sums.2

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement
