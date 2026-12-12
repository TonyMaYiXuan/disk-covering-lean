module

public import DiskCovering.N24.Lower.B14.LeafArc
public import DiskCovering.N24.Lower.B14.LeafEarBill

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafLive
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14.LeafLayouts DiskCovering.N24.Lower.B14.LeafArc DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N24.Lower.B14.OwnerFan
noncomputable section
open scoped Classical
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D} (P : Placement D C)

def slot (mid n : ℕ) := ringLabel (DiskCovering.N24.Lower.B14.LeafEarBill.liftOwner mid (n%13))
def live (mid n : ℕ) := P.O (slot mid n)

theorem zero (mid : ℕ) (lo : 0<mid) : live P mid 0=P.O 0 := by
  simp [live,slot,DiskCovering.N24.Lower.B14.LeafEarBill.liftOwner,ringLabel,Nat.ne_of_gt lo]

theorem not_middle (mid n : ℕ) (lo : 0<mid) (hi : mid<14) :
    slot mid n≠ringLabel mid := by
  intro e
  have h := congrArg Fin.val e
  dsimp [slot,DiskCovering.N24.Lower.B14.LeafEarBill.liftOwner,ringLabel] at h
  split_ifs at h <;> omega

theorem live_inj_mod {mid a b : ℕ} (lo : 0<mid) (hi : mid<14) (e : live P mid a=live P mid b) :
    a%13=b%13 := by
  have h := congrArg Fin.val (P.O.injective e)
  dsimp [slot,DiskCovering.N24.Lower.B14.LeafEarBill.liftOwner,ringLabel] at h
  split_ifs at h <;> omega

private def shift (rev : Bool) (i : Fin 14) : Fin 14 := ringLabel (if rev then i.val+13 else i.val+1)

private theorem move (i : Fin 14) : D.boundary.next (P.O i)=P.O (shift P.rev i) := by
  cases hr : P.rev
  · have n := P.owner_next i
    simp only [hr,Bool.false_eq_true,ite_false] at n
    exact n.trans (congrArg P.O (Fin.ext (by rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val];rfl)))
  · let j := shift true i
    have e : finRotate 14 j=i := by
      apply Fin.ext;rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val];dsimp [j,shift,ringLabel];have := i.isLt;omega
    have n := P.owner_next j
    simpa only [hr,ite_true,e] using n

private def skip (rev : Bool) (mid : ℕ) (x : Fin 14) : Fin 14 :=
  if shift rev x=ringLabel mid then shift rev (ringLabel mid) else shift rev x

private theorem moved (mid : ℕ) (x : Fin 14) :
    nextLive D (P.O (ringLabel mid)) (P.O x)=P.O (skip P.rev mid x) := by
  simp only [nextLive,move,P.O.injective.eq_iff,skip];split <;> rfl

private theorem slotStep :
    ∀ (rev : Bool) (mid : Fin 14) (k : Fin 13), 0<mid.val →
      if rev then skip rev mid.val (slot mid.val (k.val+1))=slot mid.val k.val
      else skip rev mid.val (slot mid.val k.val)=slot mid.val (k.val+1) := by
  decide +kernel

theorem next (mid n : ℕ) (lo : 0<mid) (hi : mid<14) :
    if P.rev then nextLive D (P.O (ringLabel mid)) (live P mid (n+1))=live P mid n
    else nextLive D (P.O (ringLabel mid)) (live P mid n)=live P mid (n+1) := by
  have m (k : ℕ) : slot mid (k%13)=slot mid k := by simp only [slot,Nat.mod_mod]
  have succ : slot mid (n%13+1)=slot mid (n+1) := by
    unfold slot
    exact congrArg (fun k => ringLabel (DiskCovering.N24.Lower.B14.LeafEarBill.liftOwner mid k)) (Nat.mod_add_mod n 13 1)
  have small := slotStep P.rev ⟨mid,hi⟩ ⟨n%13,Nat.mod_lt _ (by decide)⟩ lo
  change (if P.rev then skip P.rev mid (slot mid (n%13+1))=slot mid (n%13)
    else skip P.rev mid (slot mid (n%13))=slot mid (n%13+1)) at small
  rw [succ,m] at small
  cases hr : P.rev
  · simp only [hr,Bool.false_eq_true,ite_false] at small
    simp only [hr,Bool.false_eq_true,ite_false,live,moved]
    exact congrArg P.O small
  · simp only [hr,ite_true] at small
    simp only [hr,ite_true,live,moved]
    exact congrArg P.O small

/-- The compressed owner cycle removes precisely the middle owner of the
original ear. A true directed SOO step advances once in this cycle. -/
theorem scan {e : Fin D.B} (hR : R≤comparisonRadius) (hb : D.B=14) (ear : Ear D e)
    (mid : ℕ) (lo : 0<mid) (hi : mid<14) (marker : P.O (ringLabel mid)=D.boundary.next e)
    {v : Fin D.m} (inside : v∈interiorSites D.center) {u w : Fin D.B} {n : ℕ} (A : Path D v u w n)
    (start : ℕ) (pin : (if P.rev then w else u)=live P mid start) :
    (if P.rev then u else w)=live P mid (start+n) ∧
    ∀ k<n,∃ f : D.Face,f.val={v,D.boundary.owner (live P mid (start+k)),D.boundary.owner (live P mid (start+k+1))} := by
  have tick (i : Fin n) := path_step D hR hb ear inside A i
  have cycle (k : ℕ) := next P mid (start+k) lo hi
  cases hr : P.rev
  · simp only [hr,Bool.false_eq_true,ite_false] at pin cycle ⊢
    have bind (k : ℕ) (bound : k≤n) : A.atSite ⟨k,by omega⟩=live P mid (start+k) := by
      induction k with
      | zero => simpa [A.first] using A.first.trans pin
      | succ k ih =>
        let j : Fin n := ⟨k,by omega⟩
        have t := tick j
        rw [←marker,show A.atSite j.castSucc=live P mid (start+k) from ih (by omega),cycle] at t
        exact t.symm
    refine ⟨A.last.symm.trans (bind n le_rfl),?_⟩
    intro k lt
    let j : Fin n := ⟨k,lt⟩
    obtain ⟨f,F⟩ := (A.steps j).2
    exact ⟨f,by simpa only [show A.atSite j.castSucc=_ from bind k (by omega),
      show A.atSite j.succ=_ from bind (k+1) (by omega),←Nat.add_assoc] using F⟩
  · simp only [hr,ite_true] at pin cycle ⊢
    have bind (k : ℕ) (bound : k≤n) : A.atSite ⟨n-k,by omega⟩=live P mid (start+k) := by
      induction k with
      | zero => simpa only [Nat.sub_zero,Nat.add_zero,Fin.last] using A.last.trans pin
      | succ k ih =>
        let j : Fin n := ⟨n-(k+1),by omega⟩
        have eq : j.succ=(⟨n-k,by omega⟩ : Fin (n+1)) := Fin.ext (by dsimp [j];omega)
        have t := tick j
        rw [←marker,eq,ih (by omega),←cycle] at t
        apply next_live_injective D (P.O (ringLabel mid)) _ _ t
        · obtain ⟨f,F⟩ := (A.steps j).2
          intro same
          apply middle_absent D hb ear v inside f (by rw [F];simp)
          rw [←marker,←same,F];simp
        · exact P.O.injective.ne (not_middle mid _ lo hi)
    have fin := bind n le_rfl
    simp only [Nat.sub_self] at fin
    refine ⟨A.first.symm.trans fin,?_⟩
    intro k lt
    let j : Fin n := ⟨n-(k+1),by omega⟩
    obtain ⟨f,F⟩ := (A.steps j).2
    have eq : j.succ=(⟨n-k,by omega⟩ : Fin (n+1)) := Fin.ext (by dsimp [j];omega)
    have fst : A.atSite j.castSucc=live P mid (start+k+1) := bind (k+1) (by omega)
    exact ⟨f,by rw [F,fst,eq,bind k (by omega)];ext x;simp [or_comm]⟩

end
end DiskCovering.N24.Lower.B14.LeafLive
