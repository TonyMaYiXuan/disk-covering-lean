module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBareDecode

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart
open DiskCovering.Geometry.Basic (length)
open Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal Leaves.K9.LeafNineMount Leaves.K9.LeafNineTariff Rings.RingMesh
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical Fin.NatCast
variable {k : ℕ} [NeZero k]

def Fits (k : ℕ) [NeZero k] (ws : List Nat) (F : List Triangle) (fs : Cells) : Prop:=
  chartOK k (u k ws) ∧ (source k ws F).faces.length=41 ∧
  (∀t∈F,names t∈fs) ∧ ∀i : Fin 17,
    let t:=(ownerRows k (u k ws)).getD i.val (0,0,0)
    t∈ownerRows k (u k ws) ∧ 34≤t.1 ∧ t.1<34+k ∧ t.2=(own i.val,own (i.val+1))
instance (ws : List Nat) (F : List Triangle) (fs : Cells) : Decidable (Fits k ws F fs):=by
  unfold Fits;infer_instance

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=k) (hb : M.diagram.B=17) (p : Motion k) {fs : Cells} {inside : Fin 13→Fin M.diagram.m}
variable (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside)
local notation "D" => M.diagram
def addr (j : Nat):=if j<34 then owner M P hk hb p (j-17:Nat) else inside (j-34:Nat)

include N in
theorem addr_small (j : ℕ) (bound : j<34+k) :
    addr M P hk hb p (inside:=inside) j=DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.addr M P hk hb p j:=by
  by_cases b:j<34
  · simp [addr,DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.addr,b]
  have lt:j-34<k:=by omega
  let v:Fin k:=⟨j-34,lt⟩
  simp only [addr,DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.addr,ite_eq_right b]
  change inside (v.val:Fin 13)=Model.ZeroFaceSign.vertex M P hk p (j-34:Nat)
  rw [N.shallow v]
  change P.vertex (receiver hk p v)=P.vertex (receiver hk p ((j-34:Nat):Fin k))
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt lt).symm

variable {ws : List Nat} {F : List Triangle} (fit : Fits k ws F fs) (net : Mesh M P hk hb p (code (u k ws)))

include N fit net in
theorem original (sz : k≤13) {t : Triangle} (m : t∈(source k ws F).faces) :
    (∀v∈corners t,17≤v ∧ v<47) ∧
    ∃f : M.diagram.Face,f.val=(names t).image (addr M P hk hb p (inside:=inside)):=by
  rcases List.mem_append.mp m with outside|centralFace
  · have old:=DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.cells M P hk hb p net fit.1 (by intro t h;simp [u] at h)
      (show t∈(DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.shape k (u k ws)).faces from List.mem_append_left _ outside)
    refine ⟨fun v vm=>by have h:=old.1 v vm;omega,?_⟩
    obtain ⟨f,fg⟩:=old.2
    refine ⟨f,fg.trans (Finset.image_congr ?_)⟩
    intro v vm
    have hit:v∈corners t:=by simpa only [names,corners,Finset.mem_coe,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using vm
    exact (addr_small M P hk hb p N _ (old.1 v hit).2).symm
  · obtain ⟨⟨a,b,c⟩,tf,rfl⟩:=List.mem_map.mp centralFace
    have h:=fit.2.2.1 (a,b,c) tf
    obtain ⟨f,mem,vs⟩:=N.original _ h
    have ha:=N.bounds _ h a (by simp [names])
    have hb':=N.bounds _ h b (by simp [names])
    have hc:=N.bounds _ h c (by simp [names])
    constructor
    · intro j jm
      simp only [central,corners,List.mem_cons,List.not_mem_nil,or_false] at jm
      rcases jm with rfl|rfl|rfl <;> omega
    · refine ⟨f,?_⟩
      simpa [central,names,addr] using vs

def chart (sz : k≤13) : Chart D hb (source k ws F) where
  first:=by simp [source]
  last:=by change 47+_≤88;rw [fit.2.1]
  start:=entry M P hk hb p 0
  back:=p.back
  site:=addr M P hk hb p (inside:=inside)
  owner i:=by
    have hi:=i.isLt
    rw [show addr M P hk hb p (inside:=inside) (17+i.val)=DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.addr M P hk hb p (17+i.val)
      from addr_small M P hk hb p N _ (by omega),DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.ownName]
    rfl
  face i:=if h:i<(source k ws F).faces.length then
      ((original M P hk hb p N fit net sz (List.getElem_mem h)).2).choose else P.outsideFace (receiver hk p 0)
  corners t i mem v hit:=by
    obtain ⟨hi,eq⟩:=List.mem_zipIdx' mem
    rw [eq] at hit
    let A:=original M P hk hb p N fit net sz (List.getElem_mem hi)
    have j:=A.1 v hit
    refine ⟨j.1,j.2,?_⟩
    simp only [dite_eq_left hi,A.2.choose_spec]
    apply Finset.mem_image_of_mem
    simpa only [names,corners,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using hit

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart
