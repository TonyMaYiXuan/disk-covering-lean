module

public import DiskCovering.N29.Lower.Classification.OriginalDirectedFace
public import DiskCovering.N29.Lower.Residual.Twelve.AreaSource
public import DiskCovering.N29.Lower.Residual.Twelve.StarTax

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
open Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows (Directed edgeDir raw_dir_pos)
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

def realSite (K : CanonicalAnnulus Y) (i : Fin n) := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 (d i)
def ownerPoly (K : CanonicalAnnulus Y) := ∑ i : Slot,cross (realSite K (K.o i)) (realSite K (K.o (i+1)))/2

theorem sign (rev : Bool) (p q : Point) :
    cross (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient rev p) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient rev q)=
      cross (edgeDir rev p q).1 (edgeDir rev p q).2 := by
  cases rev <;> dsimp [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,edgeDir,Geometry.Circle.mirror,DiskCovering.N29.Lower.Residual.Receiver.mirror,cross]
  ring

theorem rim_id : ∀ a : OwnerAction,Function.Bijective (side a) ∧ ∀ i,
    edgeDir a.1 (own a i) (own a (i+1))=(side a i,nextOwner (side a i)) := by decide

theorem rim_dir (K : CanonicalAnnulus Y) (i : Slot) :
    edgeDir K.action.1 (K.o i) (K.o (i+1))∈A.labels.2 := by
  rw [(rim17 A hb).2.2]
  refine Finset.mem_image.mpr ⟨side K.action i,Finset.mem_univ _,?_⟩
  have eq := congrArg (Prod.map (ownerAt A hb) (ownerAt A hb)) ((rim_id K.action).2 i)
  cases f : K.action.1 <;> simpa [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.CanonicalAnnulus.o,edgeDir,f] using eq.symm

theorem original_owner (K : CanonicalAnnulus Y) (T : Orientation A.labels) :
    ownerPoly K=∑ f∈A.labels.1,raw T d f := by
  rw [raw_stokes,(rim17 A hb).2.2,Finset.sum_image]
  · let g := fun i => cross (d (ownerAt A hb i)) (d (ownerAt A hb (nextOwner i)))/2
    have one (i : Slot) : cross (realSite K (K.o i)) (realSite K (K.o (i+1)))/2=g (side K.action i) := by
      rw [realSite,realSite,sign]
      have eq := (rim_id K.action).2 i
      cases h : K.action.1 <;> simp [edgeDir,h] at eq ⊢ <;>
        simp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.CanonicalAnnulus.o,g,eq.1,eq.2]
    simp only [ownerPoly,one]
    exact Equiv.sum_comp (Equiv.ofBijective _ (rim_id K.action).1) g
  · intro i _ j _ eq;exact (rim17 A hb).1 (congrArg Prod.fst eq)

theorem original_owner_cap (K : CanonicalAnnulus Y) (hn : n=29) (tax : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.StarTax.Budget Y) :
    ownerPoly K≤(39*(faceCap:ℝ)-27/100)*r^2 := by
  obtain ⟨T,_,pay⟩ := tax
  have count : A.labels.1.card=39 := by have bound := A.incidences.face_count;omega
  rw [original_owner K T]
  simpa only [count,Nat.cast_ofNat] using
    pay A.labels.1 (Finset.filter_subset _ _) (Finset.Subset.refl _)

theorem area_of_dir (K : CanonicalAnnulus Y) (a : Orientation A.labels) {i j k : Fin n}
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (ok : Directed a {i,j,k} K.action.1 i j) :
    raw a d {i,j,k}=orient (realSite K i) (realSite K j) (realSite K k)/2 := by
  cases f : K.action.1
  · rw [f] at ok
    simpa only [realSite,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,f,Bool.false_eq_true,ite_false] using raw_dir_pos a ij ik jk ok
  · rw [f] at ok
    have swap : Directed a {j,i,k} false j i := by
      rw [Finset.insert_comm j i];exact ok
    have B := raw_dir_pos (d:=d) a ij.symm jk ik swap
    rw [Finset.insert_comm j i] at B
    rw [B]
    simp only [realSite,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,f,ite_true]
    dsimp [DiskCovering.N29.Lower.Residual.Receiver.mirror,Geometry.Circle.mirror,orient,cross,vsub]
    ring

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
