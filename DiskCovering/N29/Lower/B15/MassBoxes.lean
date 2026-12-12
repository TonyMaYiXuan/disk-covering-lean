module

public import DiskCovering.N29.Lower.B15.MassInput
public import DiskCovering.N29.Lower.B15.TwoStepFixed
meta import DiskCovering.N29.Lower.B15.MassInput
meta import DiskCovering.N29.Lower.B15.TwoStepFixed

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Mass
open Geometry.Basic (cross length length_nonneg vsub)
open Geometry.Rod (orient)
open Exact.Interval Geometry.Circle.HarmonicCapTree Geometry.Basic.VectorAngle
open scoped Classical BigOperators

set_option maxHeartbeats 0 in
theorem arcs : ∀ i : Fin 4097,brackets (range i) (fees.get i)=true:=by native_decide
theorem zero_paid : radialCheck (62/100) ⟨DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q-3,5⟩ zeroTree=true:=by native_decide
theorem deep_paid : radialCheck (8055/10000) ⟨0,5⟩ deepTree=true:=by native_decide

def arcRoof (F : Bounds) := fee (fees.get (index F))
def base (T F : Bounds):=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.flux T F-(turnPrice-99/8)*T.hi
def leaf (T F : Bounds) := decide (|midpoint T|≤7 ∧ |midpoint F|≤7 ∧ |midpoint (addBounds T F)|≤7 ∧
  (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.upperVariance T F<0 ∨ (0≤DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.kappa T F ∧
   DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.upperVariance T F≤(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.kappa T F)^2*(4*DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.lowerProduct T F+DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.upperVariance T F) ∧
   plainPrice<base T F-DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.roof (77/100) F-arcRoof F ∧
   pairPrice<base T F+7/20*DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.xi T F-DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.marked F-arcRoof F/2)))

def visit (T F : Bounds) : ℕ→Bool
  | 0=>leaf T F
  | k+1=>leaf T F || (if 3*(T.hi-T.lo)≥F.hi-F.lo then
      visit (leftHalf T) F k && visit (rightHalf T) F k else visit T (leftHalf F) k && visit T (rightHalf F) k)
def full := visit DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.turnDomain DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.chordDomain 46

noncomputable section
def Paid (a b s : Point) : Prop :=
  (plainPrice:ℝ)<bareFee a b s-((turnPrice:ℝ)-99/8)*angle a b-supply (length s) ∧
  ∀ ep,(pairPrice:ℝ)<DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.fee a b s ep-((turnPrice:ℝ)-99/8)*angle a b-supply (length s)/2

theorem leaf_sound {T F : Bounds} {a b s : Point} (ray : 0<cross a b) (pos : 0<orient a b s)
    (triangle : DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.Chart a b s)
    (H : StripAt DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q (angle a b) (halfChord a b) (length a*length b) ((length a-length b)^2) (length (vsub a b)))
    (ground : (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q:ℝ)-1-2*Real.cos (halfChord a b)≤length s) (maximum : length s≤5)
    (tbox : Contains T (angle a b)) (fbox : Contains F (halfChord a b)) (ok : leaf T F=true) : Paid a b s := by
  obtain ⟨ta,fa,both,how⟩:=of_decide_eq_true ok
  have E:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.enclosures H tbox fbox ta fa both
  rcases how with out|⟨pre,cert,ordinary,paired⟩
  · have c : (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.upperVariance T F:ℝ)<0:=by exact_mod_cast out
    exact ((H.variance.trans (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.variance_bound H E)).not_gt c).elim
  have bin : Contains (range (index F)) (length s):=by
    have fee : ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.unitWave true F).hi:ℝ)≤((index F).val:ℝ)/4096:=by
      have h := (Rat.cast_le (K:=ℝ)).2 (index_bound F)
      push_cast at h
      exact h
    unfold range Contains;push_cast
    exact ⟨by linarith only [ground,fee,E.cf.2],maximum⟩
  have foot:=arcs_sound (arcs (index F)) bin (length_nonneg _)
  change supply (length s)≤(arcRoof F:ℝ) at foot
  have dp:=(common_circle pos triangle).2.2.1
  have bare:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.roof_bound (77/100) (by norm_num) H.phase.1 H.phase.2 fbox E.sf E.cf H.chord
  have mark:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.marked_bound H fbox E dp
  have skew:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.xi_bound H E tbox pre cert
  have prod:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.product_bound H E
  have non : 0≤(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.unitWave false T).lo:=le_max_left _ _
  have v:=mul_le_mul prod.1 E.st.1 (by exact_mod_cast non) (by linarith only [H.inner])
  have flux : (base T F:ℝ)≤length a*length b*Real.sin (angle a b)/2-(turnPrice:ℝ)*angle a b:=by
    unfold base DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.flux turnPrice;push_cast;linarith only [v,tbox.2]
  have first : (plainPrice:ℝ)<(base T F:ℝ)-DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.roof (77/100) F-arcRoof F:=by exact_mod_cast ordinary
  have second : (pairPrice:ℝ)<(base T F:ℝ)+(7/20)*(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.xi T F:ℝ)-DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.marked F-(arcRoof F:ℝ)/2:=by
    have h := (Rat.cast_lt (K:=ℝ)).2 paired
    push_cast at h
    exact h
  have ar:=bare_bound ray pos triangle
  push_cast at bare
  refine ⟨by nlinarith only [first,flux,bare,foot,ar],?_⟩
  intro ep
  have leg:=both_fees ray pos triangle ep
  dsimp only [lowerFee,radialFloor] at leg
  nlinarith only [second,flux,mark,skew,foot,leg]

theorem visit_sound {T F : Bounds} {a b s : Point} (ray : 0<cross a b) (pos : 0<orient a b s)
    (triangle : DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.Chart a b s)
    (H : StripAt DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q (angle a b) (halfChord a b) (length a*length b) ((length a-length b)^2) (length (vsub a b)))
    (ground : (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q:ℝ)-1-2*Real.cos (halfChord a b)≤length s) (maximum : length s≤5)
    (tbox : Contains T (angle a b)) (fbox : Contains F (halfChord a b)) (k : ℕ) (ok : visit T F k=true) : Paid a b s := by
  induction k generalizing T F with
  | zero=>exact leaf_sound ray pos triangle H ground maximum tbox fbox ok
  | succ k ih=>
    rw [visit,Bool.or_eq_true_iff] at ok
    rcases ok with yes|fork
    · exact leaf_sound ray pos triangle H ground maximum tbox fbox yes
    · split at fork
      · obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp fork
        exact (midpoint_cases tbox).elim (fun h=>ih h fbox u) (fun h=>ih h fbox v)
      · obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp fork
        exact (midpoint_cases fbox).elim (fun h=>ih tbox h u) (fun h=>ih tbox h v)

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Mass
