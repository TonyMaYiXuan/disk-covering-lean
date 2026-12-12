module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarSingleLedger

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts
open Root (upperRadius)
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord Whole.Eleven.ElevenNumbering DiskCovering.N30.Lower.B17.FullStars.FullStarPort DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger DiskCovering.N30.Lower.B17.FullStars.FullStarModel DiskCovering.N30.Lower.B17.FullStars.FullStarRates DeepGeometry.Flux.DeepFlux
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (hb:M.diagram.B=17)
variable (p:Placement) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "I" => ownerIndex M P hk hb p
local notation "E" => edgeIndex M P hk hb p
local notation "C" => DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost M
local notation "fee" => DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D
local notation "bill₀" => bill M P hk two p

def edges (r:Rate) (w:Code) (z:Outer w):ℝ:=
  ∑i:Fin 17,(covered w z i:ℝ)*C (r.turn/100000:ℝ) (E i)
def ends (r:Rate) (w:Code) (z:Outer w):ℝ:=
  (DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*∑i:Fin 17,(endCharge w z i:ℝ)*fee (I i)

theorem sum_edges (r:Rate) (w:Code) (reg:regular w):
    (∑z:Outer w,edges M P hk hb p r w z)=∑i:Fin M.diagram.B,C (r.turn/100000:ℝ) i:=by
  unfold edges;rw [Finset.sum_comm]
  have one (i:Fin 17):(∑z:Outer w,(covered w z i:ℝ))=1:=by exact_mod_cast reg.2.1 i
  simp only [←Finset.sum_mul,one,one_mul]
  exact Equiv.sum_comp (edgeEquiv M P hk hb p) _

theorem sum_ends (r:Rate) (w:Code) (reg:regular w):
    (∑z:Outer w,ends M P hk hb p r w z)=0:=by
  unfold ends;rw [←Finset.mul_sum,Finset.sum_comm]
  have zero (i:Fin 17):(∑z:Outer w,(endCharge w z i:ℝ))=0:=by exact_mod_cast reg.2.2.1 i
  simp only [←Finset.sum_mul,zero,zero_mul,Finset.sum_const_zero,mul_zero]

theorem port {w:Code} (z:Outer w) (r:Rate) (H:Synchronized M P hk p whole w)
    (one:ears D=1) (reg:regular w) (pure:M.diagram.Face) (hp:pure∈layer D (Q D) 0)
    (o n e:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key→ℚ)
    (vo:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.checkAll r k (o k)=true) (vn:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.checkAll r k (n k)=true)
    (ve:∀k,DiskCovering.N30.Lower.B17.FullStars.FullStarCut.checkAll r k (e k)=true):
    bill₀ r w (actual M P hk p whole H z).val+(if cut w z then area pure upperRadius else 0)+
      edges M P hk hb p r w z+ends M P hk hb p r w z≤(paid o n e p.model w z:ℝ):=by
  let a:=start w z;let k:=keyOf p.model w z;let s:=DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId z.1
  let f:=actual M P hk p whole H z
  have few:ears D≤1:=one.le
  have hit:=shell_hit M P hk hb p whole H few two z
  by_cases isCut:cut w z=true
  · have step:stop w z=a+2:=of_decide_eq_true isCut
    let j:=first M P hk hb p a
    have ear:=cut_face M P hk hb p whole H few z step
    have eq:face D j=pure:=Finset.card_le_one.mp one.le _ ((pure_iff D _).mp ear.pure) _ hp
    obtain ⟨lhs,rhs,split⟩:=double_ends M P hk hb p a
    have en:ends M P hk hb p r w z=(DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*(fee j+fee (N D (N D j))):=by
      dsimp only [ends]
      simp only [endCharge,isCut,ite_true,Int.cast_add,Int.cast_ite,Int.cast_one,Int.cast_zero,add_mul,
        ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,step]
      change (DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*(fee (I a)+fee (I (a+2)))=
        (DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier r:ℝ)*(fee (first M P hk hb p a)+fee (N D (N D (first M P hk hb p a))))
      cases b:p.back <;> simp only [b,Bool.false_eq_true,ite_false,ite_true] at lhs rhs
      · rw [lhs,rhs]
      · rw [lhs,rhs,add_comm]
    have ed:edges M P hk hb p r w z=C (r.turn/100000:ℝ) j+C (r.turn/100000:ℝ) (N D j):=by
      simp only [edges,DiskCovering.N30.Lower.B17.FullStars.FullStarPort.covered,isCut,true_and,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
        add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      change C (r.turn/100000:ℝ) (E a)+C (r.turn/100000:ℝ) (E (a+1))=
        C (r.turn/100000:ℝ) (first M P hk hb p a)+C (r.turn/100000:ℝ) (N D (first M P hk hb p a))
      rcases split with ⟨h,g⟩|⟨h,g⟩
      · rw [h,g]
      · rw [h,g,add_comm]
    have pay:=DiskCovering.N30.Lower.B17.FullStars.FullStarSingleLedger.double M P hk two p r w s j f ear hit _ (ve k)
    rw [ed,en,←eq]
    simpa only [DiskCovering.N30.Lower.B17.FullStars.FullStarPort.paid,isCut,ite_true] using pay
  · have step:stop w z=a+1:=by simpa only [ite_eq_right isCut] using reg.1 z
    have orig:=ordinary_face M P hk hb p whole H few z step
    have member:face D (E a)∈layer D (Q D) 1:=by rw [orig];exact f.property
    have on:coord M P hk two p (lift s)∈(face D (E a)).val:=by rw [orig];exact hit
    have ed:edges M P hk hb p r w z=C (r.turn/100000:ℝ) (E a):=by
      simp [edges,DiskCovering.N30.Lower.B17.FullStars.FullStarPort.covered,isCut,a,ite_mul]
    have bound:=simple_ends M P hk hb p a
    rw [←orig,ed]
    simp only [DiskCovering.N30.Lower.B17.FullStars.FullStarPort.paid,ite_eq_right isCut,add_zero]
    by_cases atA:touches w (start w z)=true
    · have near:=DiskCovering.N30.Lower.B17.FullStars.FullStarSingleLedger.adjacent M P hk two p r w s (E a) (I a) bound.1 member on _ (vn k)
      simp [ends,endCharge,isCut,atA,ite_mul,a]
      dsimp only [a] at near
      linarith only [near]
    by_cases atB:touches w (stop w z)=true
    · have near:=DiskCovering.N30.Lower.B17.FullStars.FullStarSingleLedger.adjacent M P hk two p r w s (E a) (I (a+1)) bound.2 member on _ (vn k)
      have atB' : touches w (a+1) = true := step ▸ atB
      simp [ends,endCharge,isCut,atA,atB',ite_mul,step,a]
      dsimp only [a] at near
      linarith only [near]
    · have pay:=DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.owner M P hk two p r w (E a) s member on _ (vo k)
      simpa [ends,endCharge,isCut,atA,atB] using pay

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts
