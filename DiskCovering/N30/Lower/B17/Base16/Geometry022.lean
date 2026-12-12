module

public import DiskCovering.N30.Lower.B16.LongCells.ReactionCount
public import DiskCovering.N30.Lower.B17.Base16.Geometry009
public import DiskCovering.N30.Lower.B17.Base16.Geometry010
public import DiskCovering.N30.Lower.B17.Base16.Geometry013
public import DiskCovering.N30.Lower.B17.Base16.Geometry021
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement
open Root (radius)
open DiskCovering.N30.Lower.B16.Individual (Header Site checkRow diff digits entry entry_sound index_of_header jointEnergy jointFloor originalHeaders owner prefixSum receiver shell table table_size triangleCap witness)
open DiskCovering.Geometry.Basic (cross sqNorm vsmul)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open Classification.LocalBalance Classification.ShortSeparator B15.PositiveCells DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
open scoped BigOperators Classical Fin.NatCast
noncomputable section

/-- The original faces, labels and common origin are discrete data of the
trace. Moving them to its first diagram changes none of the vertex names. -/
structure Rim {n : ℕ} (D : RadialStrictVoronoiCover n radius) (k code : ℕ) where
  hb : D.B=16
  start : Fin 16
  Q : Finset (Fin D.m)
  full : Q=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center
  P : Data D.center Q
  size : P.size=k
  count : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card+k≤26
  all_count : D.faces.card≤42
  support : ∀ i : Fin P.size,P.support i=D.boundary.owner
    ((start+(prefixSum (digits k code) (i.val+1):Fin 16)).cast hb.symm)
  receives : ∀ j : Fin 16,
    let t:=(start+j).cast hb.symm
    let z:=P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index P (receiver (digits k code) j.val))
    ∃ f : D.Face,D.boundary.owner t∈f.val ∧ D.boundary.owner (D.boundary.next t)∈f.val ∧
      z∈f.val ∧ z≠D.boundary.owner t ∧ z≠D.boundary.owner (D.boundary.next t)

variable {ρ : ℝ} (M : StrictModel ρ)

def Incides {n : ℕ} {D : RadialStrictVoronoiCover n radius} {Q : Finset (Fin D.m)}
    (P : Data D.center Q) (a b c : ℕ) : Prop :=
  ∃ f : D.Face, P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index P a) ∈ f.val ∧
    P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index P b) ∈ f.val ∧ P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index P c) ∈ f.val

theorem source_property (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root))
    (full : originalBlock M.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites M.diagram.center)
    (B : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.Bounded M P full) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0)
    (Property : (H : RadialStrictVoronoiCover M.count radius) → (Q : Finset (Fin H.m)) → Data H.center Q → Prop)
    (originalProperty : Property M.diagram _ P) :
    ∃ R : Rim (original M).val P.size (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceCode M P full), Property _ R.Q R.P := by
  let D:=M.diagram
  let s:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb
  have atIndex (v : ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.Individual.OriginalPlacement.ix M P v=(s+(v:Fin 16)).cast hb.symm :=
    (DiskCovering.N30.Lower.B17.Base16.B16.Individual.OriginalPlacement.periodic M hb P v).symm.trans (DiskCovering.N30.Lower.B17.Base16.B16.Individual.OriginalPlacement.turn M hb P (v:Fin 16))
  have sub := Finset.card_le_card (originalBlock_subset M.root)
  have total := owner_partition D
  have big := M.block_size
  have hmD : D.m ≤ 30 := hn
  have hbD : D.B = 16 := hb
  have hcard : (originalBlock M.root).card = (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center).card :=
    congrArg Finset.card full
  have hfc : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock M.root)).card =
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card := rfl
  have thin : D.m<D.B+(originalBlock M.root).card+4 := by omega
  have deep := Classification.PhysicalRim.deep_in_block D M.root thin
  have faces := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover M.root M.deep deep (by omega) P
  have df := (diagram_faces D).2
  dsimp only [D] at df
  rw [show (original M).val=M.diagram from M.trace_initial]
  refine ⟨⟨hb,s,originalBlock M.root,full,P,rfl,by omega,by omega,?_,?_⟩,originalProperty⟩
  · intro i
    exact (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.coded_support M P full B i).trans (congrArg D.boundary.owner (atIndex _))
  · intro j
    obtain ⟨_,first,second,mid⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.coded_receiver M P full B zero j
    let z:=P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index P (receiver (digits P.size (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceCode M P full)) j.val))
    have inside : z∈DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp (P.vertex_mem _)).2).1
    have ne (t : Fin D.B) : z≠D.boundary.owner t := fun e=>
      DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp inside (by rw [e];exact D.boundary.owner_boundary t)
    dsimp only
    rw [←DiskCovering.N30.Lower.B17.Base16.B16.Individual.OriginalPlacement.turn M hb P j]
    exact ⟨_,first,second,mid,ne _,ne _⟩

theorem source_with_faces (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root))
    (full : originalBlock M.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites M.diagram.center)
    (B : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.Bounded M P full) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) :
    ∃ R : Rim (original M).val P.size (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceCode M P full),
      ∀ a b c : ℕ, Incides (D:=M.diagram) P a b c → Incides (D:=(original M).val) R.P a b c := by
  exact source_property M hn hb P full B zero
    (fun H _ P' => ∀ a b c : ℕ, Incides (D:=M.diagram) P a b c → Incides (D:=H) P' a b c)
    (fun _ _ _ h => h)

theorem source (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root))
    (full : originalBlock M.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites M.diagram.center)
    (B : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.Bounded M P full) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) :
    Nonempty (Rim (original M).val P.size (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceCode M P full)) := by
  obtain ⟨R,_⟩ := source_with_faces M hn hb P full B zero
  exact ⟨R⟩

variable {k code : ℕ} (R : Rim (original M).val k code)
local notation "r₀" => optimalRadius M.count

def ownerIndex : Fin 16 ≃ Fin (((original M).val).B) := (Equiv.addLeft R.start).trans (finCongr R.hb.symm)

private theorem next (j : Fin 16) : ownerIndex M R (j+1)=(((original M).val).boundary.next) (ownerIndex M R j) := by
  apply Fin.ext
  rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (((original M).val).boundary),DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change (R.start.val+(j.val+1)%16)%16=(((R.start.val+j.val)%16)+1)%(((original M).val).B)
  simp only [R.hb,Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]

def points (v : Site) : Point :=
  if v.val<16 then originalPin M (ownerIndex M R (v.val:Fin 16))
  else if v.val<32 then originalCenter M ((((original M).val).boundary.owner) (ownerIndex M R ((v.val-16:ℕ):Fin 16)))
  else if v.val<32+R.P.size then originalCenter M (R.P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P (v.val-32)))
  else originalWitness M (R.P.outsideFace (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P (v.val-32-R.P.size)))

theorem pin (j : Fin 16) :
    points M R (DiskCovering.N30.Lower.B16.Individual.site j.val)=originalPin M (ownerIndex M R j) := by
  have e : (DiskCovering.N30.Lower.B16.Individual.site j.val).val=j.val:=Nat.mod_eq_of_lt (by have := j.isLt;omega)
  simp only [points,e,ite_eq_left j.isLt,Fin.cast_val_eq_self]

theorem own (j : ℕ) :
    points M R (owner j)=originalCenter M ((((original M).val).boundary.owner) (ownerIndex M R (j:Fin 16))) := by
  have sm : j%16<16:=Nat.mod_lt _ (by decide)
  have e : (owner j).val=16+j%16:=Nat.mod_eq_of_lt (by omega)
  have modj : ((j%16:ℕ):Fin 16)=(j:Fin 16):=Fin.ext (by simp [Fin.val_natCast])
  simp only [points,e,ite_eq_right (show ¬16+j%16<16 by omega),ite_eq_left (show 16+j%16<32 by omega),
    Nat.add_sub_cancel_left,modj]

theorem shell_point (hk : k≤12) (j : ℕ) :
    points M R (shell k j)=originalCenter M (R.P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P j)) := by
  have size:=R.size
  have pos : 0<k:=by have := R.P.size_ge_three;omega
  have low : j%k<k:=Nat.mod_lt _ pos
  have e : (shell k j).val=32+j%k:=Nat.mod_eq_of_lt (by omega)
  have ix : DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P (j%k)=DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P j := by
    apply Fin.ext
    change (j%k)%R.P.size=j%R.P.size
    simp [size]
  simp only [points,e,ite_eq_right (show ¬32+j%k<16 by omega),ite_eq_right (show ¬32+j%k<32 by omega),
    ite_eq_left (show 32+j%k<32+R.P.size by omega),Nat.add_sub_cancel_left,ix]

private theorem witness_point (hk : k≤12) (j : Fin R.P.size) :
    points M R (witness k j.val)=originalWitness M (R.P.outsideFace j) := by
  have size:=R.size
  have lim:=j.isLt
  have e : (witness k j.val).val=32+k+j.val:=Nat.mod_eq_of_lt (by omega)
  have diff : 32+k+j.val-32-R.P.size=j.val:=by omega
  have ix : DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P j.val=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [points,e,ite_eq_right (show ¬32+k+j.val<16 by omega),ite_eq_right (show ¬32+k+j.val<32 by omega),
    ite_eq_right (show ¬32+k+j.val<32+R.P.size by omega),diff,ix]

theorem joint : (jointFloor:ℝ)≤jointEnergy (points M R) := by
  let g:=fun j : Fin 16=>2*assignedArc M (ownerIndex M R j)
  have bound (j : Fin 16) : g j∈Set.Icc 0 (11/25:ℝ) := by
    have h:=common_gap_bound M (ownerIndex M R j)
    exact ⟨h.1,by dsimp [g];linarith only [h.2,Real.pi_lt_d4]⟩
  have total : ∑ j,g j=2*Real.pi := by
    dsimp only [g]
    rw [←Finset.mul_sum,Equiv.sum_comp (ownerIndex M R) (assignedArc M),(assigned_budget M).1]
  apply (jensen_floor g bound total).trans_eq
  rw [joint_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [pin,pin,next]
  have circle:=LongCells.Double.original_circle_row M (ownerIndex M R j)
  dsimp only [g]
  linarith only [circle]

theorem outer_flux : cycleFlux 16 owner (points M R)=2*∑ t:(((original M).val).Face),B15.PositiveCells.OriginalRows.originalArea M t := by
  let f:=fun i : Fin (((original M).val).B)=>cross (originalCenter M ((((original M).val).boundary.owner) i))
    (originalCenter M ((((original M).val).boundary.owner) ((((original M).val).boundary.next) i)))
  have each (j : Fin 16) : cross (points M R (owner j.val)) (points M R (owner (j+1).val))=f (ownerIndex M R j) := by
    have h1 : ((j.val:ℕ):Fin 16)=j:=Fin.cast_val_eq_self j
    have h2 : (((j+1).val:ℕ):Fin 16)=j+1:=Fin.cast_val_eq_self (j+1)
    simp only [own,h1,h2,next,f]
  have sum : cycleFlux 16 owner (points M R)=∑ i,f i := by
    change (∑j : Fin 16,cross (points M R (owner j.val)) (points M R (owner (j+1).val)))=_
    simp_rw [each]
    exact Equiv.sum_comp (ownerIndex M R) f
  rw [sum]
  change (∑ i,cross (originalCenter M ((((original M).val).boundary.owner) i)) (originalCenter M ((((original M).val).boundary.owner) ((((original M).val).boundary.next) i))))=_
  linarith only [B15.PositiveCells.OriginalRows.all_face_area M]

theorem outer : cycleFlux 16 owner (points M R)≤2*r₀^2*42*(triangleCap:ℝ) := by
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun (t : (((original M).val).Face)) _=>B15.PositiveCells.OriginalRows.face_upper_precise M t)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at paid
  have upper:=mul_le_mul_of_nonneg_right (show ((((original M).val).faces.card):ℝ)≤42 by exact_mod_cast R.all_count)
    (show 0≤(triangleCap:ℝ)*r₀^2 by unfold triangleCap;positivity)
  rw [outer_flux M R]
  change (∑ t : (((original M).val).Face),B15.PositiveCells.OriginalRows.originalArea M t) ≤ ((((original M).val).faces.card):ℝ)*((triangleCap:ℝ)*r₀^2) at paid
  linarith only [upper,paid]

def Debit (d : ℕ) : Prop :=
  ∃ F⊆DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces (((original M).val).center) R.Q,r₀^2*((d:ℝ)/1000) ≤
    ∑ f∈F,((triangleCap:ℝ)*r₀^2-B15.PositiveCells.OriginalRows.originalArea M f)

def OwnerDebit (d:ℕ) : Prop :=
  r₀^2*((d:ℝ)/1000)≤∑ (f : ((original M).val).Face),((triangleCap:ℝ)*r₀^2-B15.PositiveCells.OriginalRows.originalArea M f)

theorem outer_paid {d:ℕ} (paid:OwnerDebit M d) :
    cycleFlux 16 owner (points M R)≤2*r₀^2*(42*(triangleCap:ℝ)-(d:ℝ)/1000) := by
  unfold OwnerDebit at paid
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at paid
  have count: ((((original M).val).faces.card):ℝ)≤42:=by exact_mod_cast R.all_count
  have upper:=mul_le_mul_of_nonneg_right count (show 0≤(triangleCap:ℝ)*r₀^2 by unfold triangleCap;positivity)
  rw [show (voronoiFaces (((original M).val).base.center)).card=(((original M).val).faces).card from rfl] at paid
  rw [outer_flux M R]
  linarith only [paid,upper]

/-- A loss witnessed on central faces also lowers the area enclosed by the sixteen original owners. -/
theorem outer_debit {d:ℕ} (debit:Debit M R d) :
    cycleFlux 16 owner (points M R)≤2*r₀^2*(42*(triangleCap:ℝ)-(d:ℝ)/1000) := by
  obtain ⟨F,_,money⟩:=debit
  have paid:=money.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
    (fun f _ _=>sub_nonneg.mpr (B15.PositiveCells.OriginalRows.face_upper_precise M f)))
  exact outer_paid M R paid

theorem debit_zero : Debit M R 0 := ⟨∅,Finset.empty_subset _,by simp⟩

/-- The shell flux is twice the actual sum over the central faces on the limiting trace. -/
theorem core_flux (hk : k≤12) :
    cycleFlux k (shell k) (points M R)=2*∑ t∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces (((original M).val).center) R.Q,B15.PositiveCells.OriginalRows.originalArea M t := by
  let area:=fun (e : Fin (((original M).val).m) × Fin (((original M).val).m))=>cross (originalCenter M e.1) (originalCenter M e.2)
  let S:=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces (((original M).val).center) R.Q
  have h:=sum_faces_eq_boundary S (fun f=>directedEdges (positiveTriangle f)) area
    (fun f _ g _ e hf hg=>directed_edge_unique (((original M).val).normalizedCover) f g e hf hg)
    (fun e _=>by dsimp [area,cross];ring)
  change _=∑ e∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim (((original M).val).center) R.Q,area e at h
  rw [R.P.rim_complete,Finset.sum_image] at h
  swap
  · intro i _ j _ eq;exact R.P.vertex.injective (congrArg Prod.fst eq)
  have bill : (∑ t∈S,∑e∈directedEdges (positiveTriangle t),area e)=2*∑t∈S,B15.PositiveCells.OriginalRows.originalArea M t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _=>B15.PositiveCells.OriginalRows.face_flux M t)
  have cycleSame : cycleFlux k (shell k) (points M R)=
      ∑ i : Fin R.P.size,area (R.P.vertex i,R.P.vertex (finRotate R.P.size i)) := by
    unfold cycleFlux
    simp only [shell_point M R hk]
    rw [←Equiv.sum_comp (finCongr R.size) (fun i : Fin k=>cross
      (originalCenter M (R.P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P i.val)))
      (originalCenter M (R.P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P ((i.val+1)%k)))))]
    apply Finset.sum_congr rfl
    intro i _
    have a : DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P ((finCongr R.size i).val)=i := by
      simp only [finCongr_apply,Fin.val_cast];exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have b : DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P (((finCongr R.size i).val+1)%k)=finRotate R.P.size i := by
      apply Fin.ext
      simp only [DiskCovering.N30.Lower.B16.Individual.OriginalRim.index,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,finCongr_apply,Fin.val_cast,R.size,Nat.mod_mod]
    simp only [a,b,area]
  rw [cycleSame,←h,bill]

/-- Deficit available after removing a specified set of positively oriented
original triangles from the central polygon. -/
def DebitAway (removed : Finset (((original M).val).Face)) (d : ℕ) : Prop :=
  r₀^2*((d:ℝ)/1000) ≤ ∑ f∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces (((original M).val).center) R.Q \ removed,
    ((triangleCap:ℝ)*r₀^2-B15.PositiveCells.OriginalRows.originalArea M f)

theorem debit_away_zero (removed : Finset (((original M).val).Face)) : DebitAway M R removed 0 := by
  unfold DebitAway
  simp only [Nat.cast_zero,zero_div,mul_zero]
  exact Finset.sum_nonneg (fun f _ => sub_nonneg.mpr (B15.PositiveCells.OriginalRows.face_upper_precise M f))

/-- Subtract each distinct named face on both sides of the area identity.
The price on the residual core can spend only losses outside the cut. -/
theorem core_without (hk : k≤12) (removed : Finset (((original M).val).Face))
    (inside : removed⊆DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces (((original M).val).center) R.Q) {d : ℕ}
    (debit : DebitAway M R removed d) :
    cycleFlux k (shell k) (points M R)-2*(∑ f∈removed, B15.PositiveCells.OriginalRows.originalArea M f)
      ≤2*r₀^2*((26-(k:ℝ)-(removed.card:ℝ))*(triangleCap:ℝ)-(d:ℝ)/1000) := by
  let H := DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces (((original M).val).center) R.Q
  have cardinal : H.card+k≤26 := by
    rw [show H.card=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets (((original M).val).center) R.Q).card from DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq ((original M).val) R.Q]
    exact R.count
  have partition := Finset.card_sdiff_add_card_eq_card inside
  have size : ((H \ removed).card:ℝ)+(removed.card:ℝ)+(k:ℝ)≤26 := by
    exact_mod_cast (show (H \ removed).card+removed.card+k≤26 by
      change (H \ removed).card+removed.card=H.card at partition
      omega)
  change r₀^2*((d:ℝ)/1000)≤∑ f∈H \ removed,((triangleCap:ℝ)*r₀^2-B15.PositiveCells.OriginalRows.originalArea M f) at debit
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at debit
  have separate := Finset.sum_sdiff inside (f:=B15.PositiveCells.OriginalRows.originalArea M)
  rw [core_flux M R hk]
  change 2*(∑ f∈H,B15.PositiveCells.OriginalRows.originalArea M f)-2*(∑ f∈removed,B15.PositiveCells.OriginalRows.originalArea M f)≤_
  have expense := mul_le_mul_of_nonneg_right
    (show ((H \ removed).card:ℝ)≤26-(k:ℝ)-(removed.card:ℝ) by linarith only [size])
    (show 0≤(triangleCap:ℝ)*r₀^2 by unfold triangleCap;positivity)
  change (∑ f∈H \ removed,B15.PositiveCells.OriginalRows.originalArea M f)+(∑ f∈removed,B15.PositiveCells.OriginalRows.originalArea M f)
      =∑ f∈H,B15.PositiveCells.OriginalRows.originalArea M f at separate
  linarith only [expense,debit,separate]

theorem core (hk : k≤12) {d : ℕ} (debit : Debit M R d) :
    cycleFlux k (shell k) (points M R)≤2*r₀^2*((26-(k:ℝ))*(triangleCap:ℝ)-(d:ℝ)/1000) := by
  let S := DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces (((original M).val).center) R.Q
  obtain ⟨F,sub,credit⟩:=debit
  have extend:=Finset.sum_le_sum_of_subset_of_nonneg (t:=S) sub (fun t _ _=>
    sub_nonneg.mpr (B15.PositiveCells.OriginalRows.face_upper_precise M t))
  have paid:=credit.trans extend
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at paid
  have countNat : S.card+k≤26 := by
    rw [show S.card=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets (((original M).val).center) R.Q).card from DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq ((original M).val) R.Q]
    exact R.count
  have count : (S.card:ℝ)+(k:ℝ)≤26 := by exact_mod_cast countNat
  have lim:=mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤26-(k:ℝ) by linarith)
    (show 0≤(B15.Annulus.tri:ℝ)*r₀^2 by unfold B15.Annulus.tri;positivity)
  rw [core_flux M R hk]
  rw [show B15.Annulus.tri = triangleCap from rfl] at paid lim
  linarith only [lim,paid]

private theorem switch_rods {w : Leg ((original M).val)→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (empty : originalRuns M w=∅) (j : Fin 16) :
    let z:=points M R
    sqDist (z (DiskCovering.N30.Lower.B16.Individual.site j.val)) (z (owner j.val))=r₀^2 ∧
    sqDist (z (DiskCovering.N30.Lower.B16.Individual.site j.val)) (z (owner (j.val+1)))=r₀^2 ∧
    sqDist (originalCenter M (R.P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P (receiver (digits k code) j.val))))
      (DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other (z (owner j.val)) (z (owner (j.val+1))) (z (DiskCovering.N30.Lower.B16.Individual.site j.val)))≤r₀^2 := by
  let t:=ownerIndex M R j
  let z:=R.P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P (receiver (digits k code) j.val))
  have load : 0<radialWeight (scaled M) w t := by
    by_contra nope
    have miss : t∈Finset.univ \ loadedPins M w := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h=>nope (Finset.mem_filter.mp h).2⟩
    rw [unforced_exact M S A,empty] at miss
    simp at miss
  have two : 2≤(((original M).val).B) := by rw [R.hb];decide
  have pinT:=end_sides_of_unique M S.pins.balanced t load two (fun _ h=>A.injective h)
  obtain ⟨f,ha,hb,hz,za,zb⟩:=R.receives j
  have cap:=cap_of_load M S.pins.balanced t two (fun _ h=>A.injective h) load f z ha hb hz za zb
  let l:=(scaled M).c ((((original M).val).boundary.owner) t)
  let b:=(scaled M).c ((((original M).val).boundary.owner) ((((original M).val).boundary.next) t))
  let p:=(scaled M).q t
  have lift (u v : Point) : sqDist (LongCells.Double.world M u) (LongCells.Double.world M v)=r₀^2*sqDist u v :=
    sqDist_scale _ _ _
  have flip : LongCells.Double.world M (b.1+l.1-p.1,b.2+l.2-p.2)=
      DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other (LongCells.Double.world M l) (LongCells.Double.world M b) (LongCells.Double.world M p) := by
    dsimp [LongCells.Double.world,DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other,vsmul];exact Prod.ext (by ring) (by ring)
  have target:=mul_le_mul_of_nonneg_left cap (sq_nonneg r₀)
  change r₀^2*sqDist ((scaled M).c z) (b.1+l.1-p.1,b.2+l.2-p.2)≤r₀^2*1 at target
  rw [←lift,flip,mul_one] at target
  have endpoints (b : Bool) : sqDist (originalPin M t)
      (originalCenter M (Classification.MinimumWeights.site (.inr (t,b))))=r₀^2 := by
    rw [←LongCells.Double.world_pin,←LongCells.Double.world_site,lift]
    cases b
    · rw [pinT.1,mul_one]
    · rw [pinT.2.1,mul_one]
  dsimp only
  have succ : ((j.val+1:ℕ):Fin 16)=j+1 := by simp
  simp only [pin,own,Fin.cast_val_eq_self,succ,next]
  exact ⟨endpoints false,endpoints true,by
    simpa only [l,b,p,LongCells.Double.world_site,LongCells.Double.world_pin] using target⟩

theorem contacts {w : Leg ((original M).val)→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (empty : originalRuns M w=∅) (hk : k≤12) : Contacts (points M R) r₀ k code := by
  constructor
  · intro j
    exact ⟨(switch_rods M R S A empty j).1,(switch_rods M R S A empty j).2.1⟩
  · intro j
    let u:=j.cast R.size.symm
    let f:=R.P.outsideFace u
    have a : DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P j.val=u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
    have b : DiskCovering.N30.Lower.B16.Individual.OriginalRim.index R.P (j.val+1)=finRotate R.P.size u := Fin.ext (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val u).symm
    change sqDist (points M R (witness k u.val)) _≤_ ∧
      sqDist (points M R (witness k u.val)) _≤_ ∧ sqDist (points M R (witness k u.val)) _≤_
    rw [witness_point M R hk,shell_point M R hk,shell_point M R hk,own,a,b]
    have mark:=R.support u
    change R.P.support u=(((original M).val).boundary.owner) (ownerIndex M R ((prefixSum (digits k code) (j.val+1):ℕ):Fin 16)) at mark
    rw [←mark]
    exact ⟨physical_face_rod M f ⟨_,by rw [R.P.outside_vertices];simp⟩,
      physical_face_rod M f ⟨_,by rw [R.P.outside_vertices];simp⟩,
      physical_face_rod M f ⟨_,by rw [R.P.outside_vertices];simp⟩⟩
  · intro j
    have h:=(switch_rods M R S A empty j).2.2
    rw [shell_point M R hk]
    dsimp only [fourPoint,DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other,sqNorm,sqDist] at h ⊢
    linarith only [h]

theorem settled_row (i : Fin 6513) (R : Rim ((original M).val) (entry i).k (entry i).code)
    {w : Leg ((original M).val)→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (empty : originalRuns M w=∅)
    (debit : Debit M R (entry i).debit) : False := by
  have ck:=table.property (i.cast table_size.symm)
  change checkRow (entry i)=true at ck
  have hk:=(of_decide_eq_true (Bool.and_eq_true_iff.mp ck).1).2.1
  have rpos : 0≤r₀ := (by linarith only [M.above_fifth])
  apply (entry_sound i).excludes (points M R)
  · apply shape_bound (entry i) ck _ r₀ (pow_le_pow_left₀ rpos (radius_bound M).le 2)
      (contacts M R S A empty hk) (outer M R)
    exact core M R hk debit
  · exact (unit_anchor (entry i) ck (points M R) (fun j=>by rw [pin,pin_unit])).le
  · exact joint M R

/-- On the same labelled minimizing trace, an ear-free word with zero
source debit and no long cell cannot subscribe to any individual price. -/
theorem physical_zero_debit (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root))
    (full : originalBlock M.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites M.diagram.center)
    (B : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.Bounded M P full) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0)
    {w : Leg ((original M).val)→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (empty : originalRuns M w=∅) :
    (P.size,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceCode M P full,0)∉originalHeaders := by
  intro hit
  obtain ⟨i,head⟩:=index_of_header hit
  have size : (entry i).k=P.size:=congrArg Prod.fst head
  have code : (entry i).code=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceCode M P full:=congrArg (fun h : Header=>h.2.1) head
  have debit : (entry i).debit=0:=congrArg (fun h : Header=>h.2.2) head
  have record : Nonempty (Rim ((original M).val) (entry i).k (entry i).code) := by
    rw [size,code];exact source M hn hb P full B zero
  let R:=record.some
  exact settled_row M i R S A empty (debit.symm ▸ debit_zero M R)

end
end DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Source
open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights Classification.LocalBalance
open B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius)

structure Mark (rev : Bool) (f : D.Face) (a b c : Fin D.m) : Prop where
  side : (if rev then (b,a) else (a,b))∈directedEdges (positiveTriangle f)
  third : c∈f.val
  ca : c≠a
  cb : c≠b

variable {ρ : ℝ} (M : StrictModel ρ)

def placed (rev : Bool) (u : Fin (original M).val.m) := reflect rev (originalCenter M u)
def witness (rev : Bool) (f : (original M).val.Face) := reflect rev (originalWitness M f)

theorem reflect_dist (rev : Bool) (a b : Point) : sqDist (reflect rev a) (reflect rev b)=sqDist a b := by
  cases rev <;> dsimp [reflect,sqDist]; ring

theorem reflect_turn (rev : Bool) (a b c : Point) :
    orient (reflect rev a) (reflect rev b) (reflect rev c)=if rev then orient b a c else orient a b c := by
  cases rev <;> dsimp [reflect,orient,cross,vsub]; ring

theorem reflect_mirror (rev : Bool) (a b w : Point) :
    reflect rev (a.1+b.1-w.1,a.2+b.2-w.2)=
      ((reflect rev a).1+(reflect rev b).1-(reflect rev w).1,(reflect rev a).2+(reflect rev b).2-(reflect rev w).2) := by
  cases rev <;> apply Prod.ext <;> dsimp [reflect]; ring

theorem named {rev : Bool} {f : (original M).val.Face} {a b c : Fin (original M).val.m}
    (h : Mark (original M).val rev f a b c) : f.val={a,b,c} := by
  have ed:=h.side
  cases rev
  · obtain ⟨_,_,af,bf,ab,_⟩:=directed_edge_owners (original M).val.normalizedCover f ed
    exact face_vertices_of_three (original M).val.normalizedCover f ab h.ca.symm h.cb.symm af bf h.third
  · obtain ⟨_,_,bf,af,ba,_⟩:=directed_edge_owners (original M).val.normalizedCover f ed
    exact face_vertices_of_three (original M).val.normalizedCover f ba.symm h.ca.symm h.cb.symm af bf h.third

theorem source_area {rev : Bool} {f : (original M).val.Face} {a b c : Fin (original M).val.m}
    (h : Mark (original M).val rev f a b c) :
    orient (placed M rev a) (placed M rev b) (placed M rev c)/2=B15.PositiveCells.OriginalRows.originalArea M f := by
  simp only [placed,reflect_turn]
  cases rev
  · exact B15.PositiveCells.OriginalRows.directed_area M f h.side h.third h.ca h.cb
  · exact B15.PositiveCells.OriginalRows.directed_area M f h.side h.third h.cb h.ca

theorem positive {rev : Bool} {f : (original M).val.Face} {a b c : Fin (original M).val.m}
    (h : Mark (original M).val rev f a b c) : 0<orient (placed M rev a) (placed M rev b) (placed M rev c) := by
  have pos {v u : Fin (original M).val.m} (edge : (v,u)∈directedEdges (positiveTriangle f)) (cv : c≠v) (cu : c≠u) :
      0<orient (originalCenter M v) (originalCenter M u) (originalCenter M c):=by
    rw [←world_site M v,←world_site M u,←world_site M c,world_orient]
    exact mul_pos (sq_pos_of_pos (by linarith only [M.above_fifth])) (original_face_left M f edge h.third cv cu)
  simp only [placed,reflect_turn]
  cases rev
  · exact pos h.side h.ca h.cb
  · exact pos h.side h.cb h.ca

theorem cap_leg (rev : Bool) (f : (original M).val.Face) {u : Fin (original M).val.m} (hu : u∈f.val) :
    sqDist (witness M rev f) (placed M rev u)≤(optimalRadius M.count)^2 := by
  rw [witness,placed,reflect_dist]
  exact physical_face_rod M f ⟨u,hu⟩

/-- All three site labels of an original kernel face in matrix order, together
with its actual circumcenter and the third site in the opposite cap face. -/
structure Root (rev : Bool) (a b d : Fin (original M).val.m) where
  face : (original M).val.Face
  extra : Fin (original M).val.m
  mark : Mark (original M).val rev face a b extra
  exactLeg : ∀ j : Vertex face,sqDist (witness M rev face) (placed M rev j.val)=(optimalRadius M.count)^2
  inside : ∀ v u : Fin (original M).val.m,(if rev then (u,v) else (v,u))∈directedEdges (positiveTriangle face) →
    0≤orient (placed M rev v) (placed M rev u) (witness M rev face)
  mirrored : sqDist (placed M rev d) ((placed M rev a).1+(placed M rev b).1-(witness M rev face).1,
    (placed M rev a).2+(placed M rev b).2-(witness M rev face).2)≤(optimalRadius M.count)^2

theorem root {a b d : Fin (original M).val.m} {f g : (original M).val.Face} {x : Point}
    (K : KernelSide M x a b f) (rev : Bool) (back : (b,a)∈directedEdges (positiveTriangle g))
    (mem : d∈g.val) (da : d≠a) (db : d≠b) :
    ∃ R : Root M rev (if rev then b else a) (if rev then a else b) d,R.face=f := by
  let D:=(original M).val
  have W:=world_kernel M K
  obtain ⟨c,cf,_,_,_,bc,ac,_⟩:=directed_edge_owners D.normalizedCover f K.edge
  have leg (j : Vertex f) : sqDist (witness M rev f) (placed M rev j.val)=(optimalRadius M.count)^2:=by
    rw [witness,placed,reflect_dist,←W.center]
    exact W.legs j
  have sides (v u : Fin D.m) (e : (if rev then (u,v) else (v,u))∈directedEdges (positiveTriangle f)) :
      0≤orient (placed M rev v) (placed M rev u) (witness M rev f):=by
    rw [placed,placed,witness,reflect_turn,←W.center]
    cases rev <;> exact W.supports e
  have mirror:=W.opposite g d back mem da db
  rw [W.center] at mirror
  have unswap : sqDist (placed M rev d) ((placed M rev a).1+(placed M rev b).1-(witness M rev f).1,
      (placed M rev a).2+(placed M rev b).2-(witness M rev f).2)≤(optimalRadius M.count)^2:=by
    simp only [placed,witness,←reflect_mirror,reflect_dist]
    exact mirror
  cases rev
  · exact ⟨⟨f,c,⟨K.edge,cf,ac.symm,bc.symm⟩,leg,sides,unswap⟩,rfl⟩
  · refine ⟨⟨f,c,⟨K.edge,cf,bc.symm,ac.symm⟩,leg,sides,?_⟩,rfl⟩
    simpa only [ite_true,add_comm (placed M true a).1 (placed M true b).1,add_comm (placed M true a).2 (placed M true b).2] using unswap

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Source
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (Anchors IsolatedGap originalRuns tightPins)
open DiskCovering.Geometry.Basic (vsmul)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price
open scoped Classical Fin.NatCast
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

def runName (G : IsolatedGap M w) : Fin (original M).val.B×Fin (original M).val.B :=
  (G.first,⟨G.inside,by have n:=G.room;omega⟩)

theorem only_two_runs (A : Anchors M w) (G H : IsolatedGap M w) (ne : G.first≠H.first) :
    originalRuns M w={runName M G,runName M H} := by
  have named (J : IsolatedGap M w) : runName M J∈originalRuns M w:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,J,rfl,rfl⟩
  have diff : runName M G≠runName M H:=fun e=>ne (congrArg Prod.fst e)
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨named G,named H⟩
  · rw [Finset.card_pair diff]
    exact A.runs.count

def readAt (rev : Bool) (n j : ℕ) := if rev then n-j else j

private theorem twice (rev : Bool) {k j : ℕ} (h : j≤k) :
    (if rev then k-readAt rev k j else readAt rev k j)=j:=by
  cases rev <;> simp [readAt]; omega

private theorem loose_first (d : Description) : ∀ j : Fin 5,0<j.val → j.val<d.width →
    ((readAt d.reversed d.width j.val:Fin 16)).val∈Layout.loose d.chart.1 d.chart.2 := by
  cases d with
  | mixed k=>fin_cases k <;> decide +kernel
  | plain k=>fin_cases k <;> decide +kernel
  | marked k b=>fin_cases k <;> cases b <;> decide +kernel

private theorem loose_second (d : Description) : ∀ j : Fin 5,0<j.val → j.val<4 →
    (((d.chart.2+readAt d.reversed 4 j.val:ℕ):Fin 16)).val∈Layout.loose d.chart.1 d.chart.2 := by
  cases d with
  | mixed k=>fin_cases k <;> decide +kernel
  | plain k=>fin_cases k <;> decide +kernel
  | marked k b=>fin_cases k <;> cases b <;> decide +kernel

variable (hb : (original M).val.B=16)

theorem fixed_in_chart (A : Anchors M w) (G H : IsolatedGap M w) (ne : G.first≠H.first)
    (d : Description) (g : G.inside+2=d.width) (h : H.inside+2=4) (R : PinReading M hb G.first H.first d)
    (t : Fin 16) (fixedPin : t.val∉Layout.loose d.chart.1 d.chart.2) :
    idx M hb (origin M hb G.first d) d.reversed t∈tightPins M := by
  let I:=idx M hb (origin M hb G.first d) d.reversed
  have inj : Function.Injective I:=(finCongr hb.symm).injective.comp (order _ _).injective
  have limit : d.width≤4:=by cases d <;> simp [Description.width]
  have fits (x n : ℕ) (hx : x≤n) : readAt d.reversed n x≤n:=by cases d.reversed <;> simp [readAt, *]
  apply A.outside
  rw [only_two_runs M A G H ne]
  intro mem
  obtain ⟨v,hv,y⟩:=Finset.mem_biUnion.mp mem
  rcases Finset.mem_insert.mp hv with a|b
  · subst v
    obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp y
    change j∈Finset.Ico 1 (G.inside+2) at hj
    obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp hj
    have room : j≤d.width:=by omega
    let k:=readAt d.reversed d.width j
    have pos:=R.start k (fits j _ room)
    rw [show (if d.reversed then d.width-k else k)=j from twice _ room] at pos
    have loc : (k:Fin 16)=t:=inj (pos.trans eq)
    exact fixedPin (loc ▸ loose_first d ⟨j,by omega⟩ lo (by simpa only [Fin.val_mk] using hi.trans_eq g))
  · have name : v=runName M H:=Finset.mem_singleton.mp b
    subst v
    obtain ⟨j,hj,eq⟩:=Finset.mem_image.mp y
    change j∈Finset.Ico 1 (H.inside+2) at hj
    obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp hj
    have room : j≤4:=by omega
    let k:=readAt d.reversed 4 j
    have pos:=R.nextCap k (fits j _ room)
    rw [show (if d.reversed then 4-k else k)=j from twice _ room] at pos
    have loc : ((d.chart.2+k:ℕ):Fin 16)=t:=inj (pos.trans eq)
    exact fixedPin (loc ▸ loose_second d ⟨j,by omega⟩ lo (by simpa only [Fin.val_mk] using hi.trans_eq h))

private theorem dist_reflected (rev : Bool) (p q : Point) : sqDist (reflect rev p) (reflect rev q)=sqDist p q:=by
  cases rev <;> dsimp [reflect,sqDist]; ring

theorem tight_legs (A : Anchors M w) (G H : IsolatedGap M w) (ne : G.first≠H.first) (d : Description)
    (g : G.inside+2=d.width) (h : H.inside+2=4) (R : PinReading M hb G.first H.first d)
    (y : Site→Point) (i : Fin 16) :
    let z:=circleChart M hb (origin M hb G.first d) d.reversed y
    let loose:=Layout.loose d.chart.1 d.chart.2
    (i.val∉loose → sqDist (z (pin i.val)) (z (own i.val))=(optimalRadius M.count)^2) ∧
    ((i+1).val∉loose → sqDist (z (pin (i+1).val)) (z (own i.val))=(optimalRadius M.count)^2) := by
  let a:=origin M hb G.first d
  let E:=edge M hb a d.reversed i
  let J:=idx M hb a d.reversed
  let F:=(original M).val.boundary.next E
  let O:=(original M).val.boundary.owner F
  have exactLeg {j : Fin (original M).val.B} (hj : j∈tightPins M) (b : Bool) :
      sqDist (originalPin M j) (originalCenter M (site (.inr (j,b))))=(optimalRadius M.count)^2:=by
    have eq:=(Finset.mem_filter.mp hj).2 b
    rw [←world_site,←world_pin]
    change sqDist (vsmul (optimalRadius M.count) _) (vsmul (optimalRadius M.count) _) = _
    rw [sqDist_scale,eq,mul_one]
  obtain ⟨l,r⟩:=positions M hb a d.reversed i
  change J i=(if d.reversed then F else E) at l
  change J (i+1)=(if d.reversed then E else F) at r
  have run (j : Fin 16) (hj : j.val∉Layout.loose d.chart.1 d.chart.2) : J j∈tightPins M:=
    fixed_in_chart M hb A G H ne d g h R j hj
  dsimp only
  rw [on_pin,on_pin,on_owner]
  change (_ → sqDist (reflect d.reversed (originalPin M (J i))) (reflect d.reversed (originalCenter M O))=_) ∧
    (_ → sqDist (reflect d.reversed (originalPin M (J (i+1)))) (reflect d.reversed (originalCenter M O))=_)
  rw [dist_reflected,dist_reflected]
  constructor
  · intro ok
    have yes:=run i ok
    rw [l] at yes ⊢
    cases bit : d.reversed
    · simp only [bit,Bool.false_eq_true,ite_false] at yes ⊢;exact exactLeg yes true
    · simp only [bit,ite_true] at yes ⊢;exact exactLeg yes false
  · intro ok
    have yes:=run (i+1) ok
    rw [r] at yes ⊢
    cases bit : d.reversed
    · simp only [bit,Bool.false_eq_true,ite_false] at yes ⊢;exact exactLeg yes false
    · simp only [bit,ite_true] at yes ⊢;exact exactLeg yes true

def OriginalTight (w : Leg (original M).val→ℝ) : Prop := ∀ (G H : IsolatedGap M w), G.first≠H.first →
  ∀ (d : Description), G.inside+2=d.width → H.inside+2=4 → PinReading M hb G.first H.first d →
  ∀ (y : Site→Point) (i : Fin 16),
    let z:=circleChart M hb (origin M hb G.first d) d.reversed y
    (i.val∉Layout.loose d.chart.1 d.chart.2 → sqDist (z (pin i.val)) (z (own i.val))=(optimalRadius M.count)^2) ∧
    ((i+1).val∉Layout.loose d.chart.1 d.chart.2 → sqDist (z (pin (i+1).val)) (z (own i.val))=(optimalRadius M.count)^2)

theorem original_tight (hB : M.diagram.B=16) (hn : M.count≤30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ CommonRadii M w ∧ OriginalTight M hb w:=by
  obtain ⟨w,S,A⟩:=common_radii M hB hn
  exact ⟨w,S,A,tight_legs M hb A.anchors⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight
open DiskCovering.N30.Lower.B16.LongCells (arc)
open DiskCovering.N30.Lower.B16.LongCells.Eight (left right)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open Classification.ShortSeparator (path)
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {a : Fin D.B} {k : ℕ}
variable (G : Classification.ThreeEdge.Cut D a (path D a k))

def countEdge (e : Fin D.m×Fin D.m) :=
  (Classification.ThreeEdge.capFaces D G).filter (fun f=>e∈directedEdges (positiveTriangle f))

private theorem once (e : Fin D.m×Fin D.m) : (countEdge D G e).card≤1:=by
  apply Finset.card_le_one.mpr
  intro f hf g hg
  exact directed_edge_unique D.normalizedCover f g e (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2

def sideFee (e h : Fin D.m×Fin D.m) : ℝ:=
  (if h=e then 1 else 0)-(if h=e.swap then 1 else 0)

private theorem side_balance (lo : 0<k) (hi : k<D.B) (u v : Fin D.m)
    (none : ∀ j,sideFee D (u,v) (Classification.ShortCaps.outerPair D j)=0)
    (amount : sideFee D (u,v) (D.boundary.owner a,G.p)+sideFee D (u,v) (G.p,G.s)+
      sideFee D (u,v) (G.s,D.boundary.owner (path D a k))=1) :
    countEdge D G (u,v)=∅ ∧ (countEdge D G (v,u)).Nonempty:=by
  let w:=sideFee D (u,v)
  have skew (p q : Fin D.m) : w (p,q)+w (q,p)=0:=by
    simp only [w,sideFee,Prod.swap,Prod.mk.injEq,and_comm]
    ring
  have trace:=Classification.ThreeEdge.cap_integral D lo hi G w skew
  have face (f : D.Face) :
      (∑ e∈directedEdges (positiveTriangle f),w e)=
      (if (u,v)∈directedEdges (positiveTriangle f) then 1 else 0)-
      (if (v,u)∈directedEdges (positiveTriangle f) then 1 else 0):=by
    simp [w,sideFee,Finset.sum_sub_distrib]
  simp only [w,none,Finset.sum_const_zero,zero_sub] at trace
  change (∑ f∈Classification.ThreeEdge.capFaces D G,∑ e∈directedEdges (positiveTriangle f),w e)=_ at trace
  simp_rw [face] at trace
  simp only [Finset.sum_sub_distrib,Finset.sum_boole] at trace
  change ((countEdge D G (u,v)).card:ℝ)-(countEdge D G (v,u)).card=_ at trace
  have bal : (countEdge D G (u,v)).card+1=(countEdge D G (v,u)).card:=by
    exact_mod_cast (show ((countEdge D G (u,v)).card:ℝ)+1=(countEdge D G (v,u)).card by linarith only [trace,amount])
  have upper:=once D G (v,u)
  exact ⟨Finset.card_eq_zero.mp (by omega),Finset.card_pos.mp (by omega)⟩

theorem root_edges (lo : 0<k) (hi : k<D.B) :
    let o:=D.boundary.owner a
    let b:=D.boundary.owner (path D a k)
    (countEdge D G (o,G.p)=∅ ∧ (countEdge D G (G.p,o)).Nonempty) ∧
    (countEdge D G (G.p,G.s)=∅ ∧ (countEdge D G (G.s,G.p)).Nonempty) ∧
    (countEdge D G (G.s,b)=∅ ∧ (countEdge D G (b,G.s)).Nonempty):=by
  let o:=D.boundary.owner a
  let b:=D.boundary.owner (path D a k)
  have no (i : Fin D.B) : G.p≠D.boundary.owner i:=Classification.ShortCaps.nonowner_ne D G.p_inside i
  have ns (i : Fin D.B) : G.s≠D.boundary.owner i:=Classification.ShortCaps.nonowner_ne D G.s_inside i
  have ps:=G.middle.1
  have op : o≠G.p:=(no a).symm
  have os : o≠G.s:=(ns a).symm
  have bp : b≠G.p:=(no _).symm
  have bs : b≠G.s:=(ns _).symm
  have ob : o≠b:=by
    intro eq
    have hit : path D a 0=path D a k:=D.boundary.owner_injective eq
    have z:=Classification.ShortCaps.path_injOn D a (k:=D.B) le_rfl (Finset.mem_range.mpr (by omega : 0<D.B))
      (Finset.mem_range.mpr hi) hit
    omega
  refine ⟨side_balance D G lo hi o G.p ?_ ?_,side_balance D G lo hi G.p G.s ?_ ?_,
    side_balance D G lo hi G.s b ?_ ?_⟩
  all_goals first
    | intro j;simp [sideFee,Classification.ShortCaps.outerPair,(no j).symm,(ns j).symm,
        (no (D.boundary.next j)).symm,(ns (D.boundary.next j)).symm]
    | change sideFee D _ (o,G.p)+sideFee D _ (G.p,G.s)+sideFee D _ (G.s,b)=1
      simp [sideFee,ps,op,os,bp,bs,ob,ps.symm,op.symm,os.symm,bp.symm,bs.symm,ob.symm]

theorem owner_on_arc {f : D.Face} (hf : f∈Classification.ThreeEdge.capFaces D G) {j : Fin D.B} (mem : D.boundary.owner j∈f.val) :
    j∈Classification.ShortCaps.steps D a (k+1):=by
  by_contra missing
  have no {t : ℕ} (h : t≤k) : D.boundary.owner j≠D.boundary.owner (path D a t):=by
    intro eq
    exact missing (Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr (by omega),(D.boundary.owner_injective eq).symm⟩)
  have xp : D.boundary.owner j≠G.p:=(Classification.ShortCaps.nonowner_ne D G.p_inside j).symm
  have xs : D.boundary.owner j≠G.s:=(Classification.ShortCaps.nonowner_ne D G.s_inside j).symm
  have zero (e : Edge D.center) (he : D.boundary.owner j∈e.val) : edgeCoefficient (Classification.ThreeEdge.coefficients D G) e=0:=by
    rw [Classification.ThreeEdge.cap_edge D G]
    have arc (t : ℕ) (ht : t<k) : e≠Classification.ShortCaps.outerRod D (path D a t):=by
      intro eq
      rw [eq] at he
      rcases Finset.mem_insert.mp he with yes|yes
      · exact no (by omega) yes
      · exact no (t:=t+1) (by omega) (by rw [Classification.ShortCaps.path_step];exact Finset.mem_singleton.mp yes)
    have az : Classification.ShortCaps.arcChain D a k e=0:=by
      simp only [Classification.ShortCaps.arcChain,Finset.sum_apply]
      exact Finset.sum_eq_zero (fun t ht=>ite_eq_right (arc t (Finset.mem_range.mp ht)))
    have extl : e≠edgeOfAdjacent G.left.symm:=by
      intro eq
      rw [eq] at he
      exact (Finset.mem_insert.mp he).elim xp (fun yes=>no (t:=0) (by omega) (Finset.mem_singleton.mp yes))
    have middle : e≠edgeOfAdjacent G.middle.symm:=by
      intro eq
      rw [eq] at he
      exact (Finset.mem_insert.mp he).elim xs (fun yes=>xp (Finset.mem_singleton.mp yes))
    have extr : e≠edgeOfAdjacent G.right.symm:=by
      intro eq
      rw [eq] at he
      exact (Finset.mem_insert.mp he).elim (no le_rfl) (fun yes=>xs (Finset.mem_singleton.mp yes))
    simp [Classification.ThreeEdge.capChain,az,atom,extl,middle,extr]
  exact (Finset.mem_filter.mp hf).2 (boundary_site_faces_zero D.normalizedCover (Classification.ThreeEdge.coefficients D G)
    (D.boundary.owner j) (D.boundary.owner_boundary j) zero f mem)

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
open DiskCovering.Geometry.Basic (cross sqNorm)
noncomputable section

private theorem centre_charge {y x : ℝ} (xn : 0≤x) (yn : 276/1000≤y) (unit : x^2+y^2=1) :
    33/25*(1-y)≤x:=by
  have up : y≤1:=le_of_sq_le_sq (by nlinarith only [unit,sq_nonneg x]) (by norm_num)
  apply le_of_sq_le_sq _ xn
  nlinarith only [unit,mul_nonneg (sub_nonneg.mpr up)
    (by linarith only [yn] : 0≤1+y-(33/25:ℝ)^2*(1-y))]

private theorem end_charge {x y s c : ℝ} (xn : 0≤x) (ss : 276/1000≤s) (sy : s≤y)
    (high : y≤3/4) (top : s≤32/100) (cp : 0<c) (sc : s^2+c^2=1)
    (unit : x^2+y^2=1) : c-67/100*(y-s)≤x:=by
  have s0 : 0≤s:=by linarith only [ss]
  have y0:=s0.trans sy
  have xlow : 66/100≤x:=le_of_sq_le_sq (by nlinarith only [unit,pow_le_pow_left₀ y0 high 2]) xn
  have clow : 947/1000≤c:=le_of_sq_le_sq (by nlinarith only [sc,pow_le_pow_left₀ s0 top 2]) cp.le
  have slope : y+s≤67/100*(c+x):=by linarith only [clow,xlow,high,top]
  have bound:=mul_le_mul_of_nonneg_left slope (sub_nonneg.mpr sy)
  by_contra! bad
  nlinarith only [sc,unit,bound,mul_pos (by linarith only [bad] : 0<c-x-67/100*(y-s)) (add_pos_of_pos_of_nonneg cp xn)]

theorem overdraw {s c Q H V : ℝ} (d : Fin 6→Point) (ss : 276/1000≤s) (smax : s≤32/100)
    (sc : s^2+c^2=1) (cp : 0<c) (q5 : Q≤5)
    (unit : ∀i,sqNorm (d i)=1) (height : ∀i,s≤(d i).2)
    (ord : ∀ i j,i≤j → cross (d i) (d j)≤0)
    (hx : (d 0).1+(d 1).1+(d 2).1+(d 3).1+(d 4).1+(d 5).1=0)
    (hy : (d 0).2+(d 1).2+(d 2).2+(d 3).2+(d 4).2+(d 5).2=2*Q*s)
    (hor : (d 5).1-(d 0).1+(d 3).1-(d 2).1≤H)
    (vert : let E:=(d 5).1-(d 0).1
      let J:=(d 5).2+(d 0).2
      4*Q*s-J-(d 2).2-(d 3).2-64/25*(c*J-s*E)≤V)
    (cap : H+V≤566/100) : False:=by
  have s0 : 0<s:=by linarith only [ss]
  have cut:=split d s0 (by linarith only [smax]) sc cp q5 unit height ord hx hy
  have mono (i j : Fin 6) (ij : i≤j) : (d i).1≤(d j).1:=ordered_x (unit i) (unit j)
    (s0.trans_le (height i)) (s0.trans_le (height j)) (ord i j ij)
  let E:=(d 5).1-(d 0).1
  let J:=(d 5).2+(d 0).2
  have joint : (d 2).2+(d 3).2≤2*Q*s-2*J:=by
    dsimp only [J]
    linarith only [cut.riseL.1,cut.riseR.1,hy]
  have floor : 2*s≤J:=by dsimp only [J];linarith only [height 0,height 5]
  have ceil : J≤10/3*s:=by
    dsimp only [J] at joint ⊢
    nlinarith only [joint,cut.riseL.1,cut.riseL.2,cut.riseR.1,cut.riseR.2,
      mul_le_mul_of_nonneg_right q5 s0.le]
  have z (i : Fin 6) : (d i).1^2+(d i).2^2=1:=unit i
  have midL:=centre_charge (neg_nonneg.mpr cut.neg.le) (ss.trans (height 2))
    (by rw [neg_sq];exact z 2)
  have midR:=centre_charge cut.pos.le (ss.trans (height 3)) (z 3)
  have farL:=end_charge (neg_nonneg.mpr ((mono 0 2 (by decide)).trans cut.neg.le)) ss (height 0)
    (by dsimp only [J] at ceil;linarith only [ceil,height 5,smax])
    smax cp sc (by rw [neg_sq];exact z 0)
  have farR:=end_charge (cut.pos.le.trans (mono 3 5 (by decide))) ss (height 5)
    (by dsimp only [J] at ceil;linarith only [ceil,height 0,smax]) smax cp sc (z 5)
  have endx : 2*c-67/100*(J-2*s)≤E:=by dsimp only [E,J];linarith only [farL,farR]
  have h : E+33/25*(2-2*Q*s+2*J)≤H:=by dsimp only [E];linarith only [midL,midR,hor,joint]
  have v : 2*Q*s+J-64/25*(c*J-s*E)≤V:=by
    change 4*Q*s-J-(d 2).2-(d 3).2-64/25*(c*J-s*E)≤V at vert
    linarith only [joint,vert]
  exact (price ss smax sc cp q5 floor ceil endx h v).not_ge cap

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
end

section
namespace DiskCovering.N30.Lower.B17.Base16.FourDeep.Prices
open DiskCovering.Geometry.Basic (cross dot length sqNorm)
open DiskCovering.N30.Lower.B17.Base16.FourDeep.Chart
open scoped BigOperators

structure Gauge where
  outer : Fin 17
  rim : Fin 9
  back : Bool
  deriving DecidableEq,Repr

def shift {n : ℕ} [NeZero n] (a : Fin n) (b : Bool) (j : Fin n) := if b then a-j else a+j
def Gauge.pinBase (G : Gauge) := if G.back then G.outer-1 else G.outer
def Gauge.mark (G : Gauge) : Mark → Mark
  | .inl j => .inl (shift G.outer G.back j)
  | .inr i => .inr (shift G.rim G.back i)
def corners (t : Triple) : Finset Mark := {t.1,t.2.1,t.2.2}
def Fits (w dst : Word) (G : Gauge) : Prop := (faces dst).length=26 ∧
  ∀ f∈faces dst,∃ t∈faces w,(corners f).image G.mark⊆corners t
instance (w dst : Word) (G : Gauge) : Decidable (Fits w dst G) := by unfold Fits;infer_instance

def iso {n : ℕ} [NeZero n] (a : Fin n) (b : Bool) : Fin n ≃ Fin n :=
  if b then ⟨fun i=>a-i,fun i=>a-i,fun i=>by dsimp only;rw [sub_eq_add_neg,neg_sub,add_comm a,sub_add_cancel],
    fun i=>by dsimp only;rw [sub_eq_add_neg,neg_sub,add_comm a,sub_add_cancel]⟩ else Equiv.addLeft a

def mirror (b : Bool) (x : Point) : Point := if b then (x.1,-x.2) else x
theorem mirror_dist (b : Bool) (x y : Point) :
    sqDist (mirror b x) (mirror b y)=sqDist x y:=by cases b <;> dsimp [mirror,sqDist]; ring
private theorem mirror_unit (b : Bool) (x : Point) :
    sqNorm (mirror b x)=sqNorm x:=by cases b <;> dsimp [mirror,sqNorm]; ring

private theorem pos_same (j : Fin 17) : pos17 j.val=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
private theorem pstep (j : Fin 17) : pos17 (j.val+1)=j+1:=by apply Fin.ext;rfl
private theorem sstep (j : Fin 9) : pos9 (j.val+1)=j+1:=by apply Fin.ext;rfl
private theorem osame (j : Fin 17) : owner j.val=.inl j:=congrArg Sum.inl (pos_same j)
private theorem onext (j : Fin 17) : owner (j.val+1)=.inl (j+1):=congrArg Sum.inl (pstep j)
private theorem ssame (j : Fin 9) : shell j.val=.inr j:=congrArg Sum.inr (Fin.ext (Nat.mod_eq_of_lt j.isLt) : pos9 j.val=j)
private theorem snext (j : Fin 9) : shell (j.val+1)=.inr (j+1):=congrArg Sum.inr (sstep j)

theorem circulation {n : ℕ} [NeZero n] (a : Fin n) (b : Bool) (v : Fin n→Point) :
    (∑i,cross (mirror b (v (shift a b i))) (mirror b (v (shift a b (i+1)))))=
      ∑i,cross (v i) (v (i+1)):=by
  let e (i : Fin n):=cross (v i) (v (i+1))
  cases b
  · have adj (i : Fin n) : a+(i+1)=a+i+1:=by abel
    simpa only [mirror,shift,Bool.false_eq_true,ite_false,adj,e] using
      (show (∑i,cross (v (a+i)) (v (a+i+1)))=∑i,e i from Equiv.sum_comp (Equiv.addLeft a) e)
  · calc
      _=∑i,e ((iso (a-1) true) i):=by
        apply Finset.sum_congr rfl;intro i _
        have one : a-(i+1)=a-1-i:=by abel
        have two : a-i=(a-1-i)+1:=by abel
        change cross (mirror true (v (a-i))) (mirror true (v (a-(i+1))))=e (a-1-i)
        rw [one,two]
        dsimp [mirror,e,cross];ring
      _=∑i,e i:=(iso (a-1) true).sum_comp e

noncomputable section

/-- A single signed permutation is applied to all three polygons. The mirrored
unit pin between two consecutive owners receives the previous raw edge index. -/
theorem transport_centers {w dst : Word} {t : ℝ} (T : Realized w t) (G : Gauge) (H : Fits w dst G) :
    ∃ S : Realized dst t,∀a,S.center a=mirror G.back (T.center (G.mark a)):=by
  let pin (j : Fin 17):=mirror G.back (T.pin (shift G.pinBase G.back j))
  let site (a : Mark):=mirror G.back (T.center (G.mark a))
  let F (k : Fin 26):=(faces dst).get (k.cast H.1.symm)
  have sub (k : Fin 26) : ∃i : Fin 26,
      (corners (F k)).image G.mark⊆corners ((faces w).get (i.cast T.count.symm)):=by
    obtain ⟨f,m,h⟩:=H.2 (F k) (List.get_mem _ _)
    obtain ⟨i,eq⟩:=List.mem_iff_get.mp m
    exact ⟨i.cast T.count,eq.symm ▸ h⟩
  let I (k : Fin 26):=(sub k).choose
  refine ⟨⟨H.1,pin,site,fun k=>mirror G.back (T.witness (I k)),?_,?_,?_,?_,?_,?_,?_⟩,fun _=>rfl⟩
  · intro j;exact (mirror_unit _ _).trans (T.unit _)
  · intro j
    simp only [pin,site,osame,onext,Gauge.mark,mirror_dist]
    have raw:=T.pins (shift G.pinBase G.back j)
    simp only [osame,onext] at raw
    cases b:G.back
    · simp [b,Gauge.pinBase,shift,add_assoc] at raw ⊢
      exact raw
    · have two : G.outer-1-j=G.outer-(j+1):=by rw [sub_sub,add_comm (1:Fin 17)]
      have one : G.outer-(j+1)+1=G.outer-j:=by rw [←two,sub_right_comm,sub_add_cancel]
      simpa only [b,Gauge.pinBase,shift,ite_true,two,one] using raw.symm
  · intro k; dsimp only; intro a h
    change sqDist (mirror G.back (T.witness (I k))) (mirror G.back (T.center (G.mark a)))≤_
    rw [mirror_dist]
    apply T.rods
    have elem : a∈corners (F k):=by simpa [F,corners] using h
    have mem:=(sub k).choose_spec (Finset.mem_image.mpr ⟨a,elem,rfl⟩)
    simpa [corners,I] using mem
  · have paid:=T.anchor
    simp only [pin,pstep] at paid ⊢
    rwa [circulation G.pinBase G.back T.pin]
  · have paid:=T.owners
    simp only [site,osame,onext,Gauge.mark] at paid ⊢
    rwa [circulation G.outer G.back (fun i=>T.center (.inl i))]
  · have paid:=T.shells
    simp only [site,ssame,snext,Gauge.mark] at paid ⊢
    rwa [circulation G.rim G.back (fun i=>T.center (.inr i))]

  · obtain ⟨g,period,fee⟩:=T.angles
    cases b:G.back
    · refine ⟨fun j=>g (G.outer+j),(Equiv.sum_comp (Equiv.addLeft G.outer) g).trans period,?_⟩
      intro j
      simpa [pin,Gauge.pinBase,shift,mirror,b,add_assoc] using fee (G.outer+j)
    · let a:=G.outer-2
      refine ⟨fun j=>g (a-j),(Equiv.sum_comp (iso a true) g).trans period,?_⟩
      intro j
      obtain ⟨lo,hi,co,si⟩:=fee (a-j)
      have atHead : G.outer-1-j=(a-j)+1:=by
        dsimp [a]
        simp only [sub_eq_add_neg]
        rw [add_right_comm (G.outer+(-2:Fin 17)) (-j) 1,add_assoc G.outer (-2:Fin 17) 1,show (-2:Fin 17)+1=-1 from by decide]
      have atTail : G.outer-1-(j+1)=a-j:=by
        dsimp [a]
        rw [add_comm j 1,←sub_sub,sub_sub (G.outer-1) 1 j,sub_sub,←add_assoc,show (1+1:Fin 17)=2 from rfl,←sub_sub]
      refine ⟨lo,hi,?_,?_⟩ <;> simp only [pin,b,Gauge.pinBase,shift,ite_true,atHead,atTail,mirror]
      · rw [←co]; dsimp [dot]; ring
      · rw [←si]; dsimp [cross]; ring

theorem transport {w dst : Word} {t : ℝ} (T : Realized w t) (G : Gauge) (H : Fits w dst G) :
    Nonempty (Realized dst t):=⟨(transport_centers T G H).choose⟩

end
end DiskCovering.N30.Lower.B17.Base16.FourDeep.Prices
end
