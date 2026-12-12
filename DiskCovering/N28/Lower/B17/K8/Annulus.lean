module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B17.K8.Deficit
public import DiskCovering.N28.Lower.B17.K8.Shell.Orientation
public import DiskCovering.N28.Lower.Classification.AnnularRodRows
public import DiskCovering.N28.Lower.Classification.WordKey
public import DiskCovering.N28.Lower.Classification.AnnularOrbit
public import DiskCovering.N28.Lower.Classification.SupportWord
meta import DiskCovering.N28.Lower.B17.K8.Deficit
meta import DiskCovering.N28.Lower.B17.K8.Shell.Orientation

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightAnnulus
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle)
open DiskCovering.N28.Lower.Energy.Area.BandWords
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open Classification.AnnularReading

def test (g : Fin 8 → Nat) (q : Charge) : Bool :=
  match q with
  | .upperArea as _ c => decide ((as=cycle 17 17 ∧ c=37*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-DiskCovering.N28.Lower.B17.K8.EightDeficit.debt) ∨
      (as=cycle 34 8 ∧ c=12*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-DiskCovering.N28.Lower.B17.K8.EightDeficit.debt))
  | q => Classification.AnnularRodRows.test 17 g q

def blockCheck {ks} (b : Block ks) := b.rows.all (fun r=>
  r.charges.all (test (fun i : Fin 8=>Classification.WordKey.digit 8 r.key i.val)))

open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

theorem support_rows : ∀ r∈Classification.SupportPrice.originalRows,r.1=17 → r.2.1=8 →
    r.2.2.1=8 ∧ r.2.2.2=0 := by native_decide

theorem ranges (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (i) :
    1≤A.advance i ∧ A.advance i≤3 :=by
  obtain ⟨one,many⟩:=support_rows _ (Classification.SupportPrice.survivors A (by decide) (by omega) hu hn) h17 h8
  change Classification.SupportPrice.single A = 8 at one
  change Classification.SupportPrice.multiple A = 0 at many
  have zero:=A.zero_budget Q ho
  rw [one,many] at zero
  refine ⟨?_,DiskCovering.N28.Lower.B17.UnmarkedSpan.at_most_three A ho hn h17 Q i⟩
  by_contra! ne
  have pos:=Finset.card_pos.mpr (show (Finset.univ.filter (fun j=>A.advance j=0)).Nonempty from
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩)
  omega

theorem cost {rev} (S : Reading 8 A.rim.size rev) (O : Reading 17 C.count rev)
    (H : Faces A S O) (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (q : Charge) (hq : test (fun i=>A.advance (S.map i)) q=true) : q.Physical (Classification.AnnularRodRows.point A S O) :=by
  have cap:=DiskCovering.N28.Lower.B17.K8.EightDeficit.pay A h17 h8 Q hu hp
  have radius : (U : ℝ) = upperRadius := rfl
  cases q with
  | upperArea as w c =>
    rcases of_decide_eq_true (p:=(as=cycle 17 17 ∧ c=37*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-DiskCovering.N28.Lower.B17.K8.EightDeficit.debt) ∨
      (as=cycle 34 8 ∧ c=12*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-DiskCovering.N28.Lower.B17.K8.EightDeficit.debt)) hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
      rw [Classification.AnnularRodRows.cycle_area A S O _ (Classification.AnnularRodRows.owner A S O (by decide)), area_read O (fun i => d (C.owner i)), radius]
      simpa only [B16.LowDegree.DeepPayment.ownerArea,(boundary_next_eq_finRotate C),Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,
        mul_comm (upperRadius^2)] using cap.1
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
      rw [Classification.AnnularRodRows.cycle_area A S O _ (Classification.AnnularRodRows.rim A S O (by decide)), area_read S (fun i => d (A.rim.vertex i)), radius]
      simpa only [B16.LowDegree.DeepPayment.outerArea,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,
        mul_comm (upperRadius^2)] using cap.2
  | _ => exact Classification.AnnularRodRows.physical A S O (by decide) h17 hu.le hn H _ hq

theorem consume (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (checked : DiskCovering.N28.Lower.B17.K8.EightShell.blocks.Forall (fun b=>blockCheck b.2=true))
    (n : let w:=word A (Classification.AnnularOrbit.base A h8); w.count 1=1 ∨ w.count 1=2) : False :=by
  let B:=Classification.AnnularOrbit.base A h8
  let w:=word A B
  have total:=A.advance_sum Q
  rw [Fintype.card_eq_zero_iff.mpr ho,Nat.add_zero,h17] at total
  have sum : w.sum=17 :=by change (List.ofFn _).sum=17; rw [List.sum_ofFn,B.map.sum_comp]; exact total
  have digits (v) (hv : v∈w) : v∈Shell.EightShell.Orientation.digits :=by
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hv
    have r:=ranges A h17 h8 Q ho hu hn (B.map j)
    simp only [Shell.EightShell.Orientation.digits,List.mem_cons,List.not_mem_nil,or_false]; omega
  obtain ⟨m,ht,key⟩:=Shell.EightShell.Orientation.route w (word_length A _) sum digits n
  obtain ⟨S,hw⟩:=Classification.AnnularOrbit.reindex A h8 m (by simpa [w] using ht)
  obtain ⟨b,hb,r,hr,rkey,exclude⟩:=DiskCovering.N28.Lower.B17.K8.EightShell.at_key _ key
  obtain ⟨O,H⟩:=actual_faces A S h17 (by decide) Q ho
  have yes:=List.all_eq_true.mp ((List.forall_iff_forall_mem.mp checked) b hb) r hr
  have read : (fun i : Fin 8=>Classification.WordKey.digit 8 r.key i.val)=(fun i=>A.advance (S.map i)) :=by
    funext i
    rw [rkey,←hw]
    exact Classification.WordKey.of_digits _ (fun j=>by have :=ranges A h17 h8 Q ho hu hn (S.map j); omega) i
  rw [read] at yes
  exact exclude (Classification.AnnularRodRows.point A S O) (fun q hq=>cost A S O H h17 h8 Q hu hn hp q (List.all_eq_true.mp yes q hq))

end
end DiskCovering.N28.Lower.B17.K8.EightAnnulus
