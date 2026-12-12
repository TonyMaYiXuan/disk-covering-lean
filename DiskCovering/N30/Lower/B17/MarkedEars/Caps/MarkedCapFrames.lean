module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullExit
public import Std.Data.HashMap.Basic

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames
open Rings.RingMesh Unmarked.ZeroTaxAtlas Unmarked.ZeroTaxPhysical Leaves.K9.LeafNineTariff
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.B17.BareCollar
open scoped Fin.NatCast
variable {k : Nat} [NeZero k]

def decode (s : Motion k) (deep : List Nat) (v : Nat) :=
  if v<k then (s.site (v:Fin k)).val else k+deep.getD (v-k) (v-k)

def faces (fs : Cells) (s : Motion k) (deep : List Nat) : List Triangle :=
  (List.range 13).flatMap fun a=>(List.range 13).flatMap fun b=>
    if a<b then (List.range 13).filterMap fun c=>
      if b<c ∧ ({decode s deep a,decode s deep b,decode s deep c}:Cell)∈fs then some (a,b,c) else none
    else []

theorem reads {fs : Cells} {s : Motion k} {deep : List Nat} {t : Triangle} (h:t∈faces fs s deep) :
    (∀v∈Unmarked.ZeroLocal.corners t,v<13) ∧ (Unmarked.ZeroLocal.names t).image (decode s deep)∈fs:=by
  obtain ⟨a,aa,ha⟩:=List.mem_flatMap.mp h
  obtain ⟨b,bb,hb⟩:=List.mem_flatMap.mp ha
  split at hb
  next ab=>
    obtain ⟨c,cc,atC⟩:=List.mem_filterMap.mp hb
    split at atC
    next hc=>
      obtain rfl:=Option.some.inj atC
      refine ⟨?_,by simpa only [Unmarked.ZeroLocal.names,Finset.image_insert,Finset.image_singleton] using hc.2⟩
      intro v hv
      simp only [Unmarked.ZeroLocal.corners,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl <;> apply List.mem_range.mp <;> assumption
    next=>contradiction
  next=>simp at hb

def permutations (k : Nat) := (List.range (13-k)).permutations
def best (fs : Cells) (s : Motion k) := (permutations k).foldl
  (fun old trial=>if List.lex (faces fs s trial) (faces fs s old)
    (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))))
    then trial else old) (List.range (13-k))

def word {k : Nat} (w : Code k) := (List.finRange k).map (fun i=>(w.step i).val)
def candidates (cs : List DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) : Std.HashMap (List Nat) (List DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) :=
  cs.foldl (fun index row=>index.insert row.widths (row::(index[row.widths]?).getD [])) {}
def offered (ts : List Triangle) (fs : Cells) (w : Code k) (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) : Bool :=
  DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits w r && decide (r.tip=0 ∧
    (r.baseTax:ℚ)/r.taxUnit≤debit (bare (find k fs)).val ∧ (r.collarTax:ℚ)/r.taxUnit≤joint (find k fs)) &&
    (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.geometry (k:=k) r && DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.valid k r ts)

noncomputable section
open scoped Classical BigOperators
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

def numbered (s : Motion k) (ds : List Nat) (inside : Fin 13→Fin M.diagram.m) (i : Fin 13):=
  inside (decode s ds i.val:Fin 13)

theorem matched (p : Motion k) {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk p fs inside)
    (s : Motion k) (ds : List Nat) : DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.trueCore M (numbered M s ds inside) (faces fs s ds):=by
  intro t mem
  obtain ⟨room,there⟩:=reads mem
  obtain ⟨f,_,eq⟩:=N.original _ there
  refine ⟨room,f,eq.trans ?_⟩
  rw [Finset.image_image]
  apply Finset.image_congr
  intro v used
  have bound:=room v (by simpa only [Unmarked.ZeroLocal.names,Unmarked.ZeroLocal.corners,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using used)
  simp only [Function.comp_apply,numbered,Fin.val_natCast,Nat.mod_eq_of_lt bound]

theorem shallow (p q s : Motion k) (matchSite : ∀j,q.site j=p.site (s.site j))
    {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk p fs inside)
    (ds : List Nat) (sz:k≤13) (j : Fin k) :
    numbered M s ds inside (j.val:Fin 13)=P.vertex (receiver hk q j):=by
  have limit:j.val<13:=by have hj:=j.isLt;omega
  unfold numbered;rw [Fin.val_natCast,Nat.mod_eq_of_lt limit,decode,ite_eq_left j.isLt]
  simp only [Fin.cast_val_eq_self,N.shallow,receiver,matchSite]

include hm whole in
theorem physical (sz : k=10 ∨ k=11) (shape : Classification.OriginalShape.Shape M P) (one : ears D=1)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (p q : Motion k) (s : Motion k) (matchSite : ∀j,q.site j=p.site (s.site j))
    {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk p fs inside) (atlas : TrueAtlas k fs)
    (ds : List Nat) (w : Code k) (mesh : Mesh M P hk hb q w) (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price)
    (ok : offered (faces fs s ds) fs w r=true) : False:=by
  obtain ⟨initial,tail⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨wordMatch,fees⟩:=Bool.and_eq_true_iff.mp initial
  obtain ⟨none,small,large⟩:=of_decide_eq_true fees
  obtain ⟨geometry,paid⟩:=Bool.and_eq_true_iff.mp tail
  obtain ⟨geom,soft⟩:=of_decide_eq_true geometry
  let convert:=numbered M s ds inside
  have old:=matched M P hk p N s ds
  have shell:=shallow M P hk p q s matchSite N ds (by omega)
  have noTip:DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.trueTip M P hk hb q r:=by simp [DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.trueTip,MarkedEarRows.Price.tipFaces,none]
  have taxes:=Unmarked.ZeroTaxPhysical.pay M P hk p N atlas (by omega)
  have qf:((r.baseTax:ℝ)/r.taxUnit)≤(debit (bare (find k fs)).val:ℝ):=by simpa using (Rat.cast_le (K := ℝ)).mpr small
  have hf:((r.collarTax:ℝ)/r.taxUnit)≤(joint (find k fs):ℝ):=by simpa using (Rat.cast_le (K := ℝ)).mpr large
  exact DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullExit.excluded M P hk hm hb whole sz shape one low q w mesh r wordMatch geom soft noTip
    (qf.trans taxes.1) (hf.trans taxes.2) convert shell _ old paid

end
end DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames
