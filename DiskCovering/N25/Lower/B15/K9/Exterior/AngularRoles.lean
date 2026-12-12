module

public import DiskCovering.N25.Lower.B15.K9.Exterior.AngularFrame

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Pocket DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity
open scoped BigOperators

structure Spec where
  rep : Fin 9 → Fin 9
  chords : List (Fin 9 × Nat)

def «matches» (t : Spec) (a : Fin 9 → Fin 15) (F : Finset (Finset Nat)) (m : Map) : Bool :=
  (List.finRange 9).all (fun i => (List.finRange 9).all (fun j =>
    decide ((a (atEdge m i) = a (atEdge m j)) ↔ t.rep i=t.rep j))) &&
    t.chords.all (fun z => folds F (beginning m z.1 z.2) 0 z.2 6)

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock) (P : Core.NineCore.Actual.Parameters C)
    (m : Map)
local notation "U" => Residual.Capacity.upper
local notation "X" => DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.step C D P m
local notation "arcAt" => DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.arc C D P m
local notation "own" => DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.owner C D P m

structure Domain (t : Spec) : Prop where
  same : ∀i j,own i=own j ↔ t.rep i=t.rep j
  chord : ∀z∈t.chords,folds (Core.NineCore.Actual.actualFaces C D P) (beginning m z.1 z.2) 0 z.2 6=true

theorem domain (hB : C.boundary.count=15) (t : Spec)
    (hit : «matches» t (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) (Core.NineCore.Actual.actualFaces C D P) m=true) :
    Domain C D P m t := by
  obtain ⟨owners,inside⟩ := Bool.and_eq_true_iff.mp hit
  constructor
  · intro i j
    have known := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp owners i (List.mem_finRange i)) j (List.mem_finRange j))
    constructor
    · intro h
      apply known.mp
      exact Fin.ext (congrArg (Fin.val : Fin C.boundary.count → ℕ) h)
    · intro h
      exact Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) (known.mpr h))
  · exact fun z hz => List.all_eq_true.mp inside z hz

theorem arc_eq {t : Spec} (src : Domain C D P m t) (i j : Fin 9) (equal : t.rep i=t.rep j) :
    arcAt i=arcAt j := congrArg (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) ((src.same i j).mpr equal)

theorem selected_budget {t : Spec} (src : Domain C D P m t) (hB : C.boundary.count=15)
    (s : Finset (Fin 9)) (inj : ∀ i∈s,∀j∈s,t.rep i=t.rep j → i=j) :
    1-(15-(s.card:ℝ))*(768676/10000000) ≤ ∑i∈s,arcAt i := by
  have distinct : Set.InjOn own (s : Set (Fin 9)) :=
    fun i hi j hj h => inj i hi j hj ((src.same i j).mp h)
  have budget := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.budget C hB (s.image own)
  rw [Finset.card_image_of_injOn distinct, Finset.sum_image distinct] at budget
  exact budget

def signed (positive : Bool) (v : ℝ) := if positive then v else -v
theorem signed_le {v b : ℝ} (sign : Bool) (h : |v|≤b) : signed sign v≤b := by
  cases sign <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

abbrev price := Classification.B16CandidateSource.CatalogPlacement.priceRow

theorem envelope (k : Fin 40) (i : Fin 9) {kind : BasicKind} (hk : (price k).kind=kind) :
    basicCapacity kind U (arcAt i) ≤ ((price k).intercept : ℝ)-((price k).price : ℝ)*arcAt i := by
  rw [←hk]
  exact Classification.B16CandidateSource.CatalogPlacement.envelope_line k (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.arc_physical C D P _)

theorem half_price (k : Fin 40) (hk : (price k).kind=.F) (i : Fin 9) (first sign : Bool) :
    signed sign (X (2*i.val+(if first then 0 else 1)))+((price k).price:ℝ)/2*arcAt i ≤
      ((price k).intercept:ℝ)/2 := by
  have cap := envelope C D P m k i hk
  change F U (arcAt i)≤_ at cap
  have h := signed_le sign (half_caps C D P m i first)
  linarith only [h,cap]

theorem group_price {t : Spec} (src : Domain C D P m t) (s : Fin 9) (n : Nat)
    (lo : 0<n) (hi : n≤9) (same : ∀i : Fin n,t.rep (atStep s i.val)=t.rep s)
    (k : Fin 40) (whole sign : Bool) (hk : (price k).kind=(if whole then .G else .D)) :
    signed sign (if whole then DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m s 0 (2*n) else DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m s 1 (2*n-2))+
      ((price k).price:ℝ)*arcAt s≤ ((price k).intercept:ℝ) := by
  obtain ⟨g,d⟩ := group_caps C D P m s n hi lo (fun j hj =>
    (src.same _ _).mpr (same ⟨j,hj⟩))
  cases whole with
  | true =>
    have c := envelope C D P m k s hk
    change G U (arcAt s)≤_ at c
    simp only [ite_true]
    linarith only [signed_le sign g,c]
  | false =>
    have c := envelope C D P m k s hk
    change DiskCovering.Energy.SupportCapacity.D U (arcAt s)≤_ at c
    simp only [Bool.false_eq_true,ite_false]
    linarith only [signed_le sign d,c]

theorem chord_price {t : Spec} (src : Domain C D P m t) (s : Fin 9) (n : Nat)
    (lo : 2≤n) (hi : n≤7) (f : (s,n)∈t.chords) (l r witnesses sign : Bool)
    (k : Fin 40) (hk : (price k).kind=(if witnesses then .C else .H)) :
    let j := atStep s n
    let v := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.run C D P m s 0 (2*n)
    signed sign (if witnesses then inStep C D P m s l+v-inStep C D P m j r else v)+
      ((price k).price:ℝ)/2*(arcAt (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident s l)+arcAt (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident j r))≤
        ((price k).intercept:ℝ) := by
  let j := atStep s n
  let a := arcAt (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident s l)
  let b := arcAt (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident j r)
  obtain ⟨h,d⟩ := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularFrame.pocket_caps C D P m s n lo hi (src.chord (s,n) f) l r
  cases witnesses with
  | false =>
    have c := envelope C D P m k (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident s l) hk
    have e := envelope C D P m k (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident j r) hk
    change H U a≤_ at c
    change H U b≤_ at e
    dsimp only [a,b,j] at c e ⊢
    simp only [Bool.false_eq_true,ite_false]
    linarith only [c,e,signed_le sign h]
  | true =>
    have c := envelope C D P m k (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident s l) hk
    have e := envelope C D P m k (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.incident j r) hk
    change DiskCovering.Energy.SupportCapacity.C U a≤_ at c
    change DiskCovering.Energy.SupportCapacity.C U b≤_ at e
    dsimp only [a,b,j] at c e ⊢
    simp only [ite_true]
    linarith only [c,e,signed_le sign d]

theorem step_box (i : Fin 9) (first : Bool) :
    -(1/12)≤X (2*i.val+(if first then 0 else 1)) ∧ X (2*i.val+(if first then 0 else 1))≤1/12 := by
  have h := half_caps C D P m i first
  have e := envelope C D P m 0 i (by rfl : (price 0).kind=.F)
  change F U (arcAt i)≤((75789/500000 : ℚ):ℝ)-((0:ℚ):ℝ)*arcAt i at e
  norm_num at e
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,e]

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularRoles
