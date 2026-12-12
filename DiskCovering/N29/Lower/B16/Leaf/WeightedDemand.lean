module

public import DiskCovering.N29.Lower.B16.Leaf.WeightedStar

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (cross length vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalAngles
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot turn)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open B15.Classification.AnnularPrice.Cluster (outerFace charged)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1} {x y : Fin n}

def ordinaryBill (E : SmallFan D Q hb P x y) (g : Bool) (T : Orientation D.labels) (j : Slot) :=
  rimFlux D hb j-(slope g:ℝ)*turn D hb j-(area T d (ordinary E j)+(Cluster.rate g:ℝ)*innerAngle d (ordinary E j))
def jumpBill (E : SmallFan D Q hb P x y) (g : Bool) :=
  flux d (heads E) (tail E)-(slope g:ℝ)*totalTurn E-(signedArea E+(Cluster.rate g:ℝ)*parentAngle E)

def MeasuredCost (E : SmallFan D Q hb P x y) : Prop := ∀ g:Bool,∀ T:Orientation D.labels,(∀ f,0<tripleArea d (T.val f)) →
    (∑ j∈Finset.univ\sites E,ordinaryBill E g T j)+jumpBill E g+2*Real.pi*((slope g:ℝ)+(Cluster.rate g:ℝ))≤
      (22-(P.size:ℝ))*(13/10)+(P.size:ℝ)*(Cluster.unit g:ℝ)

theorem original_demand (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q) (hn : n=29)
    (shape : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.Attached D Q x y) (E : SmallFan D Q hb P x y) (G : Ledger E) (C : Clusters E) : MeasuredCost E := by
  intro g T pos
  let η:ℝ:=Cluster.rate g;let p:ℝ:=slope g
  let k:=Finset.univ\sites E
  have a:=compressed_angles M A hn shape E G C
  have ar:=G.stokes T pos
  have partition:=split_remaining E C (area T d)
  have demand:=C.charge g T pos
  have clock:=DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.rim_turns D hb M
  have split:=Finset.sum_sdiff (f:=turn D hb) (Finset.subset_univ (sites E))
  change (∑ j∈k,turn D hb j)+totalTurn E=∑ j,turn D hb j at split
  have timing:=mul_le_mul_of_nonneg_left (clock.trans_eq split.symm) (show 0≤p by cases g <;> norm_num [p,slope])
  have angle:=congrArg (fun v:ℝ=>η*v) a
  simp only [ordinaryBill,jumpBill,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [charged,Finset.sum_sub_distrib,←Finset.mul_sum] at demand
  change (∑ f∈remains D x,area T d f)=_+flux d (heads E) (tail E)-signedArea E at ar
  dsimp only [η,p,k] at angle timing
  linarith only [angle,timing,ar,partition,demand]

theorem ordinary_metrics (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : SmallFan D Q hb P x y) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (j : Slot) :
    let u:=scaled d (ownerAt D hb j);let v:=scaled d (ownerAt D hb (j+1));let L:=length (vsub u v)
    let s:=length u;let t:=length v;let δ:=turn D hb j;let θ:=innerAngle d (ordinary E j)
    ∃ ρ:ℝ,0<L ∧ 0≤ρ ∧ ρ≤1 ∧ θ∈Set.Ioo 0 Real.pi ∧ L=2*ρ*Real.sin θ ∧
      L^2=(s-t)^2+4*s*t*(Real.sin (δ/2))^2 ∧ area T d (ordinary E j)≤ρ^2*(Real.sin (2*θ)/2+Real.sin θ) ∧
      2*rimFlux D hb j=s*t*Real.sin δ ∧ δ≤DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q s+DiskCovering.N29.Lower.Classification.TenInnerRadial.beta B18.Classification.Eighteen.Chord.q t := by
  let o:=ownerAt D hb;let a:=o j;let b:=o (j+1);let w:=E.original.w j
  have own (k:Slot) : o k∈positiveOwners d := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ k)
  have out : w∉positiveOwners d := E.original.inner j
  have aw : w≠a := fun e=>out (e.symm ▸ own j)
  have bw : w≠b := fun e=>out (e.symm ▸ own (j+1))
  have ab : a≠b := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((by decide : ∀ j:Slot,j≠j+1) j)
  have apex:=DiskCovering.N29.Lower.Classification.AnnularPrice.original_apex D M cap T pos aw bw ab (E.original.actual j)
  obtain ⟨ρ,dp,r0,r1,th,sine,area⟩:=apex
  let u:=scaled d a;let v:=scaled d b
  have eq : innerAngle d (ordinary E j)=corner d {w,a,b} w := rim_corner E j
  have law:=DiskCovering.N29.Lower.Classification.AnnularPrice.sector_law u v
  have large (s:Slot) : 1<length (scaled d (o s)) := by
    have rad:=(DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.radii D hb M coarse cap s).1;norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at rad;linarith only [rad]
  obtain ⟨_,sg,up⟩:=DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.step D hb M cap large j
  have cross:=Geometry.Basic.SignedAngle.cross_value u v;rw [sg] at cross
  refine ⟨ρ,dp,r0,r1,eq.symm ▸ th,eq.symm ▸ sine,law,eq.symm ▸ area,?_,up⟩
  dsimp only [rimFlux,flux];nlinarith only [cross]
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
