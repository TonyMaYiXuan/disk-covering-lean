module

public import DiskCovering.N28.Lower.B17.StarLoss

@[expose] public section

namespace DiskCovering.N28.Lower.B17.DegreePrice
open Root (upperRadius)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Forms DiskCovering.N28.Lower.Energy.Area.IntegerGram
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle)
open Classification.ActualCentral Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N28.Lower.Energy.Area.BandWords
open B16.LowDegree.ElevenShell.StarExclusion (triangleCap)
open scoped Classical

def saving (m : Nat) : ℚ := (DiskCovering.N28.Lower.B17.StarLoss.units m:ℚ)/10000

/-- Reuse every dual weight, rod and Hermitian coefficient. Each of the two
upper-area payments now uses the loss of the actual full deep star. -/
def charge (k : Nat) (cut : ℚ) : Charge → Charge
  | .upperArea a w _ => .upperArea a w ((if a=cycle 17 17 then 37 else 20-(k:ℚ))*triangleCap-cut)
  | q => q

def row (k : Nat) (cut : ℚ) (r : Row) : Row := {r with charges := r.charges.map (charge k cut)}

def bill (k : Nat) (r : Row) (m : Nat) := ((row k (saving m) r).charges.map DiskCovering.N28.Lower.Energy.Area.Network.Charge.budget).sum

private theorem terms (k : Nat) (cut : ℚ) (qs : List Charge) :
    (qs.map (charge k cut)).flatMap DiskCovering.N28.Lower.Energy.Area.Network.Charge.terms=qs.flatMap DiskCovering.N28.Lower.Energy.Area.Network.Charge.terms := by
  induction qs with
  | nil => rfl
  | cons q rest ih => simp only [List.map_cons,List.flatMap_cons,ih]; cases q <;> rfl

private theorem lower (k : Nat) (cut : ℚ) (qs : List Charge) :
    (qs.map (charge k cut)).all DiskCovering.N28.Lower.Energy.Area.Network.Charge.lowerOK=qs.all DiskCovering.N28.Lower.Energy.Area.Network.Charge.lowerOK := by
  induction qs with
  | nil => rfl
  | cons q rest ih => simp only [List.map_cons,List.all_cons,ih]; cases q <;> rfl

theorem checked (k : Nat) (cut : ℚ) (r : Row) (h : check r=true)
    (neg : ((row k cut r).charges.map DiskCovering.N28.Lower.Energy.Area.Network.Charge.budget).sum<0) : check (row k cut r)=true := by
  unfold DiskCovering.N28.Lower.Energy.Area.Network.check at h ⊢
  obtain ⟨budget,pos⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true neg,?_⟩,?_⟩
  · exact (lower k cut r.charges).trans (Bool.and_eq_true_iff.mp budget).2
  · unfold DiskCovering.N28.Lower.Energy.Area.Network.checkMatrix at pos ⊢
    cases hm : r.matrix with
    | schur =>
      simpa only [row,hm,terms] using pos
    | gram scaleSq columns =>
      simpa only [row,hm,DiskCovering.N28.Lower.Energy.Area.Network.chargeForm,terms] using pos

private theorem shape {k : Nat} {old cut : ℚ} {r : Row} (h : DiskCovering.N28.Lower.B17.AnnularDeficit.rowCheck k old r=true) :
    DiskCovering.N28.Lower.B17.AnnularDeficit.rowCheck k cut (row k cut r)=true := by
  unfold DiskCovering.N28.Lower.B17.AnnularDeficit.rowCheck at h ⊢
  apply List.all_eq_true.mpr
  intro q hq
  change q ∈ r.charges.map (charge k cut) at hq
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp hq
  rw [←eq]
  clear q hq eq
  have ok := List.all_eq_true.mp h p hp
  cases p with
  | upperArea as w c =>
    have sides : as=cycle 17 17 ∨ as=cycle 34 k := by
      rcases Bool.or_eq_true_iff.mp ok with a|b
      · exact (of_decide_eq_true (p:=(_ ∧ _) ∨ (_ ∧ _)) a).imp And.left And.left
      · exact (of_decide_eq_true (p:=(_ ∧ _) ∨ (_ ∧ _)) b).imp And.left And.left
    apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply decide_eq_true
    by_cases owner : as=cycle 17 17
    · exact Or.inl ⟨owner,by simp [owner]⟩
    · exact Or.inr ⟨sides.resolve_left owner,by simp [owner]⟩
  | _ => exact ok

noncomputable section
/-- Every genuine deep degree must leave a nonnegative exact dual budget
on the same canonical original ring row, after both upper-area payments
are tightened to that degree. -/
theorem required {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
    {k : Nat} [NeZero k] {rev : Bool} (S : Reading k A.rim.size rev)
    (hb : C.count=17) (width : 34+k≤86) (full : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius)
    (span : ∀ i,A.advance i≤3) (r : Row) (hc : check r=true) {old : ℚ}
    (hs : DiskCovering.N28.Lower.B17.AnnularDeficit.rowCheck k old r=true) (id : r.key=appendDigits "" (word A S))
    {z : Fin 28} (hz : z∈deepSites d) (lo : 4≤(neighbors d z).card) (hi : (neighbors d z).card≤9) :
    0≤bill k r (neighbors d z).card := by
  by_contra! neg
  let cut := saving (neighbors d z).card
  have strict := DiskCovering.N28.Lower.B17.AnnularDeficit.less_of_checked A S hb width full ho hn hu span cut (row k cut r)
    (checked k cut r hc neg) (shape hs) id
  have lower := DiskCovering.N28.Lower.B17.StarLoss.patch A hb full hn hz lo hi
  push_cast [cut,saving] at strict
  exact (not_lt_of_ge lower) strict

end
end DiskCovering.N28.Lower.B17.DegreePrice
