module

public import DiskCovering.N28.Lower.Classification.WordKey
public import DiskCovering.N28.Lower.B15.LeafRingGeometry
meta import DiskCovering.N28.Lower.B15.LeafRingGeometry

@[expose] public section

namespace DiskCovering.N28.Lower.B15.LeafNine
open Root (upperRadius)
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Classification.AnnularReading B16.LowDegree.UnmarkedRing
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
open DiskCovering.N28.Lower.Energy.Area.BandWords
open DiskCovering.N28.Lower.B15.LeafRingGeometry Geometry.Basic.OrthogonalPhase
open scoped BigOperators

def receiver (g : Fin 9→Nat) (j : Fin 9) := Fin.ofNat 15 (((List.ofFn g).take (j.val+1)).sum)
def rod (g : Fin 9→Nat) (a b : Site) : Prop :=
  (∃ j : Fin 15,a=siteAt j.val ∧ (b=siteAt (15+j.val) ∨ b=siteAt (15+(finRotate 15 j).val))) ∨
    ∃ j : Fin 9,a=siteAt (39+j.val) ∧
      (b=siteAt (30+j.val) ∨ b=siteAt (15+(receiver g j).val) ∨ b=siteAt (30+(finRotate 9 j).val))
instance (g : Fin 9→Nat) (a b : Site) : Decidable (rod g a b) := by unfold rod; infer_instance

def test (g : Fin 9→Nat) : Charge→Bool
  | .rod a b _ l => decide (l=1 ∧ rod g a b)
  | .diagonal a _ => decide (∃ i : Fin 15,a=siteAt i.val)
  | .lowerArea arcs _ _ => decide (arcs=cycle 0 15)
  | .upperArea arcs _ c => decide ((arcs=cycle 15 15 ∧ c=39*B16.LowDegree.ElevenShell.StarExclusion.triangleCap) ∨
      (arcs=cycle 30 9 ∧ c=13*B16.LowDegree.ElevenShell.StarExclusion.triangleCap))
  | _ => false

def check (r : DiskCovering.N28.Lower.Energy.Area.Network.Row) := r.key/256^9 != ascii "nine_leaf_" ||
    r.charges.all (test (fun i => Classification.WordKey.digit 9 (r.key-ascii "nine_leaf_"*256^9) i.val))

private theorem checked : DiskCovering.N28.Lower.B15.AnnularFans.blocks.Forall (fun b => b.2.rows.all check=true) := by
  simp only [DiskCovering.N28.Lower.B15.AnnularFans.blocks,List.forall_cons]
  exact ⟨by native_decide,True.intro⟩

open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {g : Fin 9→Nat} (T : DiskCovering.N28.Lower.B15.LeafRingGeometry.Layout A (List.ofFn g))

private theorem legs (hn : NormalizedCover d upperRadius) {a b : Site} (h : rod g a b) :
    sqDist (T.point a) (T.point b)≤upperRadius^2 := by
  rcases h with ⟨j,rfl,h|h⟩|⟨j,rfl,h|h|h⟩
  · rw [h,T.anchor,T.owner,reflected_distance]; exact (B16.LowDegree.UnmarkedRing.Layout.switch_pair T.outer hn j).2
  · rw [h,T.anchor,T.owner,reflected_distance]
    obtain ⟨eq,le⟩ := B16.LowDegree.UnmarkedRing.Layout.switch_pair T.outer hn j
    exact eq ▸ le
  all_goals
    let j' : Fin (List.ofFn g).length := ⟨j.val,by simp⟩
    have hub : T.point (siteAt (39+j.val))=reflected T.reverse (A.rim.outsideFace (T.shell.edge j')).witness := by
      simpa [j'] using T.witness j'
    have H := T.face_legs j' hn
    rw [h,hub]
    first
    | exact H.2.2
    | exact H.1 ▸ H.2.2
    | simpa only [List.length_ofFn,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] using H.2.1 ▸ H.2.2

private theorem realized (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    (bd : T.ownerBound) (nq : (originalBlock A.root).card=12) {q : Charge} (ok : test g q=true) :
    q.Physical T.point := by
  cases q with
  | rod a b p l =>
    obtain ⟨rfl,h⟩ := of_decide_eq_true (p:=(l=1 ∧ rod g a b)) ok
    unfold DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized
    simp only [Rat.cast_one, one_mul]
    have equal : (U : ℝ) = upperRadius := rfl
    rw [equal]
    exact legs T hn h
  | diagonal a p =>
    obtain ⟨i,rfl⟩ := of_decide_eq_true (p:=∃ i : Fin 15,a=siteAt i.val) ok
    change sqNorm _=1
    rw [T.anchor]
    by_cases hr : T.reverse = true <;> simp [reflected,hr,reflect_norm,C.switch_unit]
  | lowerArea p w c =>
    obtain rfl := of_decide_eq_true (p:=p=cycle 0 15) ok
    exact T.ordered hn
  | upperArea p w c =>
    rcases of_decide_eq_true (p:=(p=cycle 15 15 ∧ c=39*B16.LowDegree.ElevenShell.StarExclusion.triangleCap) ∨
      (p=cycle 30 9 ∧ c=13*B16.LowDegree.ElevenShell.StarExclusion.triangleCap)) ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change area _ _≤(((39*B16.LowDegree.ElevenShell.StarExclusion.triangleCap):ℚ):ℝ)*(U:ℝ)^2
      push_cast
      have H := T.owner_area bd
      have equal : (U : ℝ) = upperRadius := rfl
      rw [equal]
      nlinarith only [H, sq_nonneg upperRadius]
    · change area _ _≤(((13*B16.LowDegree.ElevenShell.StarExclusion.triangleCap):ℚ):ℝ)*(U:ℝ)^2
      have equal : (U : ℝ) = upperRadius := rfl
      rw [equal]
      push_cast
      have shell := T.shell_area nq hu
      simp only [List.length_ofFn, Nat.cast_ofNat] at shell
      norm_num [B16.LowDegree.ElevenShell.StarExclusion.triangleCap] at shell ⊢
      exact shell
  | _ => contradiction

theorem excluded (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    (bd : T.ownerBound) (nq : (originalBlock A.root).card=12) (small : ∀ i,g i≤3)
    (hm : appendDigits "nine_leaf_" (List.ofFn g)∈DiskCovering.N28.Lower.B15.AnnularFans.keyGroups.flatten) : False := by
  obtain ⟨B,hB,r,hr,id,no⟩ := DiskCovering.N28.Lower.B15.AnnularFans.at_key _ hm
  have ok := List.all_eq_true.mp (List.forall_iff_forall_mem.mp checked B hB) r hr
  have keyHead : r.key/256^9=ascii "nine_leaf_" := by
    rw [id]
    simpa only [List.length_ofFn] using Classification.WordKey.prefix_of_digits "nine_leaf_" (List.ofFn g)
      (fun t ht => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht; have := small j; omega)
  have dec : (fun i : Fin 9 => Classification.WordKey.digit 9 (r.key-ascii "nine_leaf_"*256^9) i.val)=g := by
    funext i
    rw [id,Classification.WordKey.encode_prefix,List.length_ofFn,Nat.add_sub_cancel_left]
    exact Classification.WordKey.of_digits g (fun j => by have := small j; omega) i
  simp only [check,keyHead,bne_self_eq_false,Bool.false_or,dec] at ok
  exact no T.point (fun q h => realized T hn hu bd nq (List.all_eq_true.mp ok q h))

end
end DiskCovering.N28.Lower.B15.LeafNine
