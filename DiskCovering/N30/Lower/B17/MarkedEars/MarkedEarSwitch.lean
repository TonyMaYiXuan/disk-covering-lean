module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarSwitch
open Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows Rings.RingMesh DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Energy.Schur.Exact.HermitianSchur

def third (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) (k j : Nat) :=
  if j=0 then DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.own 2 else if j=1 then DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.own 0 else DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k (r.receiver k j)
def labeled (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) (k : Nat) : Prop :=
  ∀i : Fin 17,∃t∈r.outside k,Unmarked.ZeroLocal.names t=
    {DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.own i.val,DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.own (i.val+1),third r k i.val}
instance (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) (k : Nat) : Decidable (labeled r k):=by unfold labeled;infer_instance

noncomputable section
open scoped Classical
variable {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=k) (hb : M.diagram.B=17) (p : Motion k) (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price)
variable (net : Mesh M P hk hb p r.word) (valid : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.genuine (k:=k) r)
variable (tip : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.trueTip M P hk hb p r)
local notation "D" => M.diagram
local notation "C" => DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip
local notation "z" => point D hb C
local notation "O" => DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.own

private theorem polarization (v q a b : ℕ) :
    eval z [leg (-1) q v,leg (-1) a b,leg 6 q a,leg 1 q b,leg 1 v a,leg 1 v b]=
      sqDist (z (node v)) (B16.Individual.ReflectedSlack.other (z (node a)) (z (node b)) (z (node q)))+
      5*sqDist (z (node q)) (z (node a)):=by
  norm_num [leg,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,sqDist,B16.Individual.ReflectedSlack.other]
  ring

theorem actual (H : labeled r k) (i : Fin 17) :
    let j:=i.val
    let v:=third r k j
    let a:=O j
    let b:=O (j+1)
    eval z [leg (-1) j v,leg (-1) a b,leg 6 j a,leg 1 j b,leg 1 v a,leg 1 v b]≤6*(U:ℝ)^2 ∧
      sqDist (z (node j)) (z (node a))=sqDist (z (node j)) (z (node b)) ∧
      sqDist (z (node j)) (z (node a))≤sqDist (z (node j)) (z (node v)):=by
  let a:=O i.val
  let b:=O (i.val+1)
  let v:=third r k i.val
  obtain ⟨t,tr,labels⟩:=H i
  have mem:t∈(r.mesh k).faces:=by change t∈_++r.outside k++_;simp [tr]
  obtain ⟨f,original⟩:=(DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.cells M P hk hb p r net valid tip mem).2
  have row:f.val={((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) a,((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) b,((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) v}:=by
    rw [original,labels,Finset.image_insert,Finset.image_insert,Finset.image_singleton];rfl
  have av:((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) a∈f.val:=by rw [row];simp
  have bv:((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) b∈f.val:=by rw [row];simp
  have vv:((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) v∈f.val:=by rw [row];simp
  have neqA:((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) v≠((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) a:=by
    intro eq
    have h:=f.card
    have two:({((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) a,((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) b}:Finset _).card≤2:=Finset.card_le_two
    rw [row,eq,show ({((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) a,((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) b,((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) a}:Finset _)={((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) a,((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) b} by ext u;simp [or_comm]] at h
    omega
  have neqB:((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) v≠((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) b:=by
    intro eq
    have h:=f.card
    have two:({((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) a,((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) b}:Finset _).card≤2:=Finset.card_le_two
    rw [row,eq,show ({((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) a,((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) b,((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) b}:Finset _)={((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) a,((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) b} by ext u;simp] at h
    omega
  have range:17≤v ∧ v<(r.mesh k).witnessStart:=by
    change 17≤third r k i.val ∧ third r k i.val<34+k
    unfold third
    split_ifs <;> simp only [DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.own,DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell]
    · omega
    · omega
    · have h:=Nat.mod_lt (r.receiver k i.val) (NeZero.pos k);omega
  have pegged (u : Fin 17):((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).site) (O u.val)=M.diagram.boundary.owner (ownerIndex D hb ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start) ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).back) u):=by
    simpa [DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.own,Nat.mod_eq_of_lt u.isLt] using ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).owner) u
  have following:O (i.val+1)=O (i+1).val:=by simp [DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.own,Fin.val_add]
  have rangeOwn (u : Nat) : 17≤O u ∧ O u<(r.mesh k).witnessStart:=by
    change 17≤17+u%17 ∧ 17+u%17<34+k;omega
  dsimp only
  dsimp only [a,b] at av bv neqA neqB
  rw [polarization,site D hb C _ range.1 range.2,site D hb C _ (rangeOwn _).1 (rangeOwn _).2,
    site D hb C _ (rangeOwn _).1 (rangeOwn _).2,pin D hb C i,Leaves.K9.LeafNineSoft.reflected,dist_mirror,dist_mirror,dist_mirror]
  simp only [following,pegged] at av bv neqA neqB ⊢
  let q := Leaves.K9.LeafNineMount.pinIndex D hb ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start) ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).back) i
  rcases endpoints D hb ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).start) i ((DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip).back) with ⟨before,after⟩|⟨before,after⟩
  · simp only [before,after] at av bv neqA neqB ⊢
    exact ⟨DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarBudget.switch D (Leaves.K9.LeafNineArea.original_radius M) q f av bv vv neqA neqB,
      M.diagram.boundary.switch_equidistant q,(M.diagram.boundary.switch_cells q).1.2 _⟩
  · simp only [before,after] at av bv neqA neqB ⊢
    have bound:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarBudget.switch D (Leaves.K9.LeafNineArea.original_radius M) q f bv av vv neqB neqA
    have sym (A B Q : Point) : B16.Individual.ReflectedSlack.other A B Q=B16.Individual.ReflectedSlack.other B A Q:=by
      ext <;> dsimp [B16.Individual.ReflectedSlack.other] <;> ring
    exact ⟨by rw [sym,←M.diagram.boundary.switch_equidistant q];exact bound,
      (M.diagram.boundary.switch_equidistant q).symm,(M.diagram.boundary.switch_cells q).2.2 _⟩

theorem conditions (H : labeled r k) (b : Condition) (mem:b∈r.softRows k) :
    eval z b.atoms≤(b.budget:ℝ)*(U:ℝ)^2 ∧ (b.tight=true → eval z b.atoms=(b.budget:ℝ)*(U:ℝ)^2):=by
  unfold MarkedEarRows.Price.softRows at mem
  split at mem
  · simp at mem
  obtain ⟨j,hm,inList⟩:=List.mem_flatMap.mp mem
  let i:Fin 17:=⟨j,List.mem_range.mp hm⟩
  have h:=actual M P hk hb p r net valid tip H i
  dsimp only at h inList
  split at inList
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at inList
    rcases inList with rfl|rfl|rfl
    · exact ⟨by simpa [third,i] using h.1,by simp⟩
    · simp [leg,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,i,h.2.1]
    · constructor
      · simp only [leg,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval];push_cast;dsimp [i,third] at h;linarith only [h.2.2]
      · simp
  · obtain rfl:=List.mem_singleton.mp inList
    exact ⟨by simpa [third,i] using h.1,by simp⟩

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarSwitch
