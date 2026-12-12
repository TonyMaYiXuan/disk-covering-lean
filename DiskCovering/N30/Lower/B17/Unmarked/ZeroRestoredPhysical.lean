module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTipPhysical
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical
public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroMovedDisk

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredPhysical
open DiskCovering.Geometry.Basic (cross length sqNorm)
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal Leaves.K9.LeafNineMount Leaves.K9.LeafNineTariff
open Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur
open scoped BigOperators
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def early (u : Fin 88) := (List.range 45).any fun v=>node v==u
def seen : Atom 88→Bool
  | .norm i=>early i
  | .cross i j=>early i && early j
  | .rod i j=>early i && early j

theorem eval_initial {z y : Fin 88→Point} (eq : ∀j : Nat,j<45→z (node j)=y (node j))
    (t : Terms 88) (seenAll : t.all (fun a=>seen a.2)=true) : eval z t=eval y t:=by
  have same (u : Fin 88) (h:early u=true) : z u=y u:=by
    obtain ⟨v,mem,g⟩:=List.any_eq_true.mp h
    obtain rfl:=beq_iff_eq.mp g
    exact eq v (List.mem_range.mp mem)
  induction t with
  | nil=>rfl
  | cons head rest ih=>
    obtain ⟨h,r⟩:=Bool.and_eq_true_iff.mp seenAll
    dsimp only at h
    have a:head.2.eval z=head.2.eval y:=by
      cases e:head.2 with
      | norm i=>rw [e] at h;change sqNorm (z i)=sqNorm (y i);rw [same i h]
      | rod i j=>rw [e] at h;obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp h
                 change sqDist (z i) (z j)=sqDist (y i) (y j);rw [same i u,same j v]
      | cross i j=>rw [e] at h;obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp h
                   change cross (z i) (z j)=cross (y i) (y j);rw [same i u,same j v]
    simp only [eval,a,ih r]

def system (v : List Nat) (fs : List Triangle) (r : DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.Offer)
    (weights : List Nat) (diag : List Int) : List (Row 88):=
  (((source 11 v fs).edges.zip weights).map (fun (e,p)=>rodRow (node e.1) (node e.2) ((p:ℚ)/1024) 1))++
  diag.zipIdx.map (fun (d,i)=>pinRow (node i) ((d:ℚ)/2^44))++
  ((blocks 11 r.rate).zip r.rate.prices).map (fun (b,p)=>⟨b.1,(p:ℚ)/1024,0,b.2,false⟩)++
  (List.range 17).map (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.soft 11 r)++(List.range 17).map (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.tie r)

def check (v : List Nat) (fs : List Triangle) (r : DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.Offer) (ww : List Nat) (d : List Int) :=
  decide (r.rate.widths=v ∧ r.rate.caps=[] ∧ d.length=17 ∧ ww.length=157) &&
  (blocks 11 r.rate).all (fun b=>b.1.all (fun a=>seen a.2)) &&
  DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective.all (fun a=>seen a.2) &&
  Classification.UnifiedKernels.HermitianBudget.check U BareCollar.ChordFloor.lower (system v fs r ww d) DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (hm : M.diagram.m=30)
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm whole in
theorem excluded (S : Classification.OriginalShape.Shape M P) (no : ears D=0)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    {p : Motion 11} {f : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells} {inside : Fin 13→Fin M.diagram.m} (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p f inside)
    (v : List Nat) (fs : List Triangle) (fit : DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.Fits 11 v fs f)
    (net : Mesh M P hk hb p (code (u 11 v))) (r : DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.Offer) (ww : List Nat) (d : List Int)
    (ok : check v fs r ww d=true)
    (base : (r.rate.baseTax:ℝ)/10000≤∑f∈DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.paidBase M,B16.TwoFiveStars.tax M.diagram.rho f)
    (collar : (r.rate.collarTax:ℝ)/10000≤∑f∈DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.paidCollar M P,B16.TwoFiveStars.tax M.diagram.rho f) : False:=by
  obtain ⟨h,paid⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨h,target⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨sizes,earlyBlocks⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨width,zero,di,_⟩:=of_decide_eq_true sizes
  have atRate:DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (k:=11) r.rate=DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (u 11 v):=by simp [DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code,u,width]
  have hown : ownerRows 11 r.rate=ownerRows 11 (u 11 v):=by unfold ownerRows ZeroCapRows.Rate.cumulative u;dsimp only;rw [width]
  have hrim : rimRows 11 r.rate=rimRows 11 (u 11 v):=by unfold rimRows ZeroCapRows.Rate.cumulative u;dsimp only;rw [width]
  have valid:chartOK 11 r.rate:=by simpa only [chartOK,shape,hrim,hown,zero,u,atRate] using fit.1
  have netR:Mesh M P hk hb p (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code r.rate):=atRate.symm ▸ net
  have caps:RawCaps M P hk p r.rate:=by intro t has;rw [zero] at has;contradiction
  let C:=DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N fit net (by decide)
  let B:=DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chart M P hk hb p netR valid caps
  let z:=point D hb C
  let y:=point D hb B
  have eq (j : Nat) (hj:j<45) : z (node j)=y (node j):=by
    by_cases h:j<17
    · let i:Fin 17:=⟨j,h⟩
      exact (pin D hb C i).trans (pin D hb B i).symm
    · have lo:17≤j:=by omega
      rw [show z (node j)=_ from site D hb C j lo (by change j<47;omega),
        show y (node j)=_ from site D hb B j lo (by change j<45;omega)]
      exact congrArg (fun a=>Leaves.K9.LeafNineMount.mirror p.back (M.diagram.center a)) (DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.addr_small M P hk hb p N j hj)
  have areas:=DiskCovering.N30.Lower.B17.Unmarked.ZeroShortExit.areas M P hk hb p netR valid caps (Or.inr rfl) hm whole S low base collar
  apply Classification.UnifiedKernels.HermitianBudget.sound U _ _ _ paid z
  · intro row hr
    simp only [system,List.mem_append,List.mem_map] at hr
    rcases hr with (((⟨⟨e,a⟩,mem,rfl⟩|⟨⟨a,i⟩,mem,rfl⟩)|⟨⟨b,a⟩,mem,rfl⟩)|⟨j,mem,rfl⟩)|⟨j,mem,rfl⟩
    · have actual:=rods D hb C (Leaves.K9.LeafNineArea.original_radius M) (List.of_mem_zip mem).1
      simpa [Realizes,rodRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using actual
    · exact pin_at_unit _ _ _ _ (pin_unit D hb C i (by have t:=(List.mem_zipIdx' mem).1;omega))
    · have ib:=(List.of_mem_zip mem).1
      have transfer:=eval_initial eq b.1 (List.all_eq_true.mp earlyBlocks b ib)
      simpa [Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,transfer] using areas b ib
    · let i:Fin 17:=⟨j,List.mem_range.mp mem⟩
      have A:=DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical.switchData M P hk hb p N fit net (by decide) i
      have s:DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.ownerFace 11 r.rate j=(ownerRows 11 (u 11 v)).getD j (0,0,0):=by
        rw [DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.ownerFace,hown]
      constructor
      · change eval z ((Leaves.K9.LeafNinePatterns.softBlock j (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.ownerFace 11 r.rate j).1 (own j) (own (j+1))).1++
            [(1/5,DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.left j),(1/5,DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.right j)])≤((DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.soft 11 r j).ceiling U:ℝ)
        rw [s,eval_append]
        have second:eval z [(1/5,DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.left j),(1/5,DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.right j)]=
            (1/5:ℝ)*(DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.left j).eval z+(1/5:ℝ)*(DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.right j).eval z:=by norm_num [eval]
        rw [second]
        change _≤((0+6*U^2:ℚ):ℝ)
        have soft:=A.soft;have equal:=A.equal;have cap:=A.upper
        change (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.left j).eval z=(DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.right j).eval z at equal
        change (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.left j).eval z≤(U:ℝ)^2 at cap
        push_cast;linarith only [soft,equal,cap]
      · intro ee;cases ee
    · let i:Fin 17:=⟨j,List.mem_range.mp mem⟩
      have e:=(DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical.switchData M P hk hb p N fit net (by decide) i).equal
      change (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.left j).eval z=(DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.right j).eval z at e
      have zz:eval z (DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.tie r j).atoms=0:=by
        change eval z [(1,DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.left j),(-1,DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.right j)]=0
        simp only [eval,Rat.cast_one,Rat.cast_neg,one_mul,neg_one_mul,add_zero]
        linarith only [e]
      rw [Realizes,zz];simp [DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.tie,Classification.UnifiedKernels.HermitianBudget.Row.ceiling]
  · rw [eval_initial eq DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective target]
    exact Model.ZeroCapPhysical.price_floor M P hk hb p netR valid caps hm no

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredPhysical
