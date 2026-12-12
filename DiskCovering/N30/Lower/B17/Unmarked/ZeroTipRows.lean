module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoftMount

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount Rings.RingMesh Exact.Certificate.CompactStream
open Classification.UnifiedKernels Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

structure Offer where
  rate : Rate
  reflected : List Nat
  equal : List Int

def readAt (rm psh fm : Nat) : Reader Offer:=fun c=>do
  let (r,c)←DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks.readAtScaled 1 rm psh fm c
  let (s,c)←readMany readNat 17 c
  let (e,c)←readMany readInt 17 c
  let rmi := Int.ofNat rm
  return (⟨r,s.map (rm * ·),e.map (fun x => x * rmi)⟩,c)
def read : Reader Offer := readAt 1 0 1
def decode (p : Payload):=parse p (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.readScaledList readAt)
def streamBlock {α : Type} (read : Payload → Option (List α)) (p : Payload)
    (h : (read p).isSome=true) : Exact.Certificate.IndexedBlocks.DecodedBlock read :=
  ⟨p,(read p).getD [],rfl,h⟩

def ownerFace (k : Nat) (r : Rate) (j : Nat) := (ownerRows k r).getD j (0,0,0)
def switchChart (k : Nat) (r : Rate) := ∀i : Fin 17,
  let t:=ownerFace k r i.val
  t∈ownerRows k r ∧ 34≤t.1 ∧ t.1<34+k ∧ t.2=(own i.val,own (i.val+1))
instance (k : Nat) (r : Rate) : Decidable (switchChart k r):=by unfold switchChart;infer_instance

def left (i : Nat) : Atom 88:=.rod (node i) (node (own i))
def right (i : Nat) : Atom 88:=.rod (node i) (node (own (i+1)))
def soft (k : Nat) (r : Offer) (j : Nat) : Row 88:=
  let v:=(ownerFace k r.rate j).1
  let f:=Leaves.K9.LeafNinePatterns.softBlock j v (own j) (own (j+1))
  ⟨f.1++[(1/5,left j),(1/5,right j)],((r.reflected.getD j 0:Nat):ℚ)/1024,0,6,false⟩
def tie (r : Offer) (j : Nat) : Row 88:=
  ⟨[(1,left j),(-1,right j)],((r.equal.getD j 0:Int):ℚ)/1024,0,0,true⟩
def rows (k : Nat) (p : Offer):=costRows k p.rate++
  (List.range 17).map (soft k p)++(List.range 17).map (tie p)

def check (p : Offer) :=
  decide (chartOK 11 p.rate ∧ switchChart 11 p.rate ∧ p.rate.pins.length=17) &&
    Classification.UnifiedKernels.HermitianBudget.check U BareCollar.ChordFloor.lower (rows 11 p) DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (p : Motion 11)
variable {r : Rate} (mesh : Mesh M P hk hb p (code r)) (valid : chartOK 11 r)
variable (caps : RawCaps M P hk p r)
local notation "D" => M.diagram
local notation "C" => chart M P hk hb p mesh valid caps
local notation "z" => point D hb C

private theorem ids : ∀i:Fin 17,own i.val=17+i.val ∧ own (i.val+1)=17+(i+1).val:=by decide

theorem switch (family : switchChart 11 r) (i : Fin 17) :
    let t:=ownerFace 11 r i.val
    eval z (Leaves.K9.LeafNinePatterns.softBlock i.val t.1 (own i.val) (own (i.val+1))).1≤(28/5:ℝ)*(U:ℝ)^2 ∧
    (left i.val).eval z=(right i.val).eval z ∧ (left i.val).eval z≤(U:ℝ)^2:=by
  let t:=ownerFace 11 r i.val
  obtain ⟨hit,lo,up,ends⟩:=family i
  obtain ⟨_,f,verts⟩:=cells M P hk hb p mesh valid caps
    (show t∈(shape 11 r).faces from List.mem_append_left _ (List.mem_append_right _ hit))
  let v:=((chart M P hk hb p mesh valid caps).site) t.1
  let A:=M.diagram.boundary.owner (ownerIndex D hb ((chart M P hk hb p mesh valid caps).start) ((chart M P hk hb p mesh valid caps).back) i)
  let B:=M.diagram.boundary.owner (ownerIndex D hb ((chart M P hk hb p mesh valid caps).start) ((chart M P hk hb p mesh valid caps).back) (i+1))
  let q:=Leaves.K9.LeafNineMount.pinIndex D hb ((chart M P hk hb p mesh valid caps).start) ((chart M P hk hb p mesh valid caps).back) i
  have shallow:v∈originalBlock M.root:=by
    change (if t.1<34 then _ else _)∈_
    rw [ite_eq_right (Nat.not_lt.mpr lo)]
    exact (Finset.mem_inter.mp (P.vertex_mem _)).1
  have distinct (a : Fin M.diagram.B) : v≠M.diagram.boundary.owner a:=fun h=>
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (originalBlock_subset M.root shallow) (h.symm ▸ M.diagram.boundary.owner_boundary a)
  have faces:f.val={v,A,B}:=by
    rw [verts];change (names t).image ((chart M P hk hb p mesh valid caps).site)=_
    have e1 : t.2.1 = own i.val := congrArg Prod.fst ends
    have e2 : t.2.2 = own (i.val+1) := congrArg Prod.snd ends
    simp only [names,Finset.image_insert,Finset.image_singleton,e1,e2,(ids i).1,(ids i).2,((chart M P hk hb p mesh valid caps).owner)]; rfl
  have a:A∈f.val:=by rw [faces];simp
  have b:B∈f.val:=by rw [faces];simp
  have c:v∈f.val:=by rw [faces];simp
  have upper:=Leaves.K9.LeafNineArea.original_radius M
  have bound :
      sqDist (M.diagram.center v) (B16.Individual.ReflectedSlack.other (M.diagram.center A) (M.diagram.center B) (M.diagram.boundary.switch q))+
          23/10*(sqDist (M.diagram.boundary.switch q) (M.diagram.center A)+sqDist (M.diagram.boundary.switch q) (M.diagram.center B))≤28/5*(U:ℝ)^2 ∧
      sqDist (M.diagram.boundary.switch q) (M.diagram.center A)=sqDist (M.diagram.boundary.switch q) (M.diagram.center B) ∧
      sqDist (M.diagram.boundary.switch q) (M.diagram.center A)≤(U:ℝ)^2:=by
    have cap:= (M.diagram.anchor_rods q).2.trans (pow_le_pow_left₀ (Classification.OwnerAreaBudget.positive_radius D).le upper 2)
    rcases endpoints D hb ((chart M P hk hb p mesh valid caps).start) i ((chart M P hk hb p mesh valid caps).back) with ⟨aa,bb⟩|⟨bb,aa⟩
    · simp only [A,B,aa,bb] at a b ⊢
      exact ⟨Leaves.K9.LeafNineSoft.physical D upper q f a b c (distinct _) (distinct _),M.diagram.boundary.switch_equidistant q,cap⟩
    · simp only [A,B,aa,bb] at a b ⊢
      have sw (a b u : Point) : B16.Individual.ReflectedSlack.other a b u=B16.Individual.ReflectedSlack.other b a u:=by
        ext <;> dsimp [B16.Individual.ReflectedSlack.other] <;> ring
      rw [sw,add_comm (sqDist _ _) (sqDist _ _)]
      exact ⟨Leaves.K9.LeafNineSoft.physical D upper q f b a c (distinct _) (distinct _),
        (M.diagram.boundary.switch_equidistant q).symm,(M.diagram.boundary.switch_equidistant q).symm.le.trans cap⟩
  have owner (j : Fin 17) : z (node (17+j.val))=
      Leaves.K9.LeafNineMount.mirror ((chart M P hk hb p mesh valid caps).back) (M.diagram.center (M.diagram.boundary.owner (ownerIndex D hb ((chart M P hk hb p mesh valid caps).start) ((chart M P hk hb p mesh valid caps).back) j))):=by
    rw [site D hb C _ (by omega) (by change 17+j.val<34+11;omega),((chart M P hk hb p mesh valid caps).owner)]
  change _ ∧ sqDist _ _=sqDist _ _ ∧ sqDist _ _≤_
  rw [Leaves.K9.LeafNineSoft.value,(ids i).1,(ids i).2,owner i,owner (i+1),pin D hb C i,
    site D hb C _ (by omega) up,Leaves.K9.LeafNineSoft.reflected,dist_mirror,dist_mirror]
  exact bound

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows
