module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveGroup
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveTariffs
open DiskCovering.N30.Lower.B17.OneDeep OneDeep.Eleven DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveGroup DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation DiskCovering.N30.Lower.Classification
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical

structure Row where
  near : ℚ
  nearFuel : ℕ
  far : ℚ
  farFuel : ℕ
  angle : ℚ
  window : ℚ
  tree : Exact.Certificate.CompactStream.Payload

def base (C : Class) (a b : ℚ) (r : Row) : Bool :=
  ((((decide (0<a ∧ C.theta≤DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.w ∧ C.eta≤DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.mu ∧ 0≤r.window) &&
  (decide (C.n=0) || DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.check true C.theta C.eta a b r.near r.nearFuel
    (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.lower a) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.upper true))) &&
  (decide (C.e=0) || DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.check false C.theta C.eta a b r.far r.farFuel
    (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.lower a) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.upper false))) &&
  (decide (C.theta=0) || Exact.Interval.InverseTrigUpper.asinCheck (2/a) r.angle)) &&
  (match OneDeep.Eleven.Scalar.charges a b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.withOwner with
   | none => false
   | some owner => decide (owner+C.theta*r.angle+C.eta*(C.chi:ℚ)/2*r.window+
     (C.n:ℚ)/2*r.near+(C.e:ℚ)/2*r.far≤C.price)))

def paid (C : Class) (a b : ℚ) (r : Row) : Bool :=
  base C a b r && (decide (C.eta=0) ||
    match DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveWindow.decodeCS r.tree with
    | none => false
    | some tree => tree.check ⟨a,b⟩ (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveWindow.domain ⟨a,b⟩) r.window)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem sound {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z}) (o : Fin M.diagram.B)
    {C : Class} (id : physical M P z o=C) {a b : ℚ} (r : Row)
    (ob : ownerRadius M o∈Set.Icc (a:ℝ) (b:ℝ)) (ok : paid C a b r=true) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerBill M P z (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z) o≤DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price M P z o := by
  subst C
  let C:=physical M P z o
  let O:=ownerRadius M o
  obtain ⟨main,win⟩:=Bool.and_eq_true_iff.mp ok
  unfold base at main
  simp only [Bool.and_eq_true] at main
  obtain ⟨⟨⟨⟨pre,ncheck⟩,echeck⟩,ac⟩,cost⟩:=main
  obtain ⟨apos,tmax,emax,winPos⟩:=of_decide_eq_true pre
  have positive : 0<(a:ℝ) := by exact_mod_cast apos
  have op := positive.trans_le ob.1
  have tident : (C.theta:ℝ)=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z o := rfl
  have eident : (C.eta:ℝ)=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.eta M P z o := rfl
  have tident0 : ((physical M P z o).theta:ℝ)=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z o := rfl
  have eident0 : ((physical M P z o).eta:ℝ)=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.eta M P z o := rfl
  have tpos := (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta_range M P z o).1
  have epos : 0≤(C.eta:ℝ) := (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eta_range C.nn C.ee C.mixed).1
  have wis : (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.w:ℝ)=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w := by norm_num [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.w,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w]
  have mis : (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.mu:ℝ)=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu := by norm_num [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.mu,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu]
  have ends (i : Fin P.size) (lpos : 0<leg M P o i) :
      (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w-DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z o)*fee M P o i+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.shellPhi M P i+
        (if P.vertex i∈neighbors M.diagram.center z then
          (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu-DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.eta M P z o)*DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation.cap M P z i else 0) ≤
        (if P.vertex i∈neighbors M.diagram.center z then (r.near:ℝ) else (r.far:ℝ)) := by
    have rod:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.radius_rod M P o i lpos
    have radial:=Leaves.Eleven.LeafEleven.shell_range M P i
    have lo : ((DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.lower a:ℚ):ℝ)≤rad M P i := by
      rw [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.lower,Rat.cast_max]
      exact max_le radial.1 (by push_cast;linarith only [rod,ob.1])
    have present:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveGroup.present M P z o i lpos
    by_cases hit : P.vertex i∈neighbors M.diagram.center z
    · have active : C.n≠0 := (present.1 hit).ne'
      have valid:= (Bool.or_eq_true_iff.mp ncheck).resolve_left (by simpa using active)
      have h:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.sound M P single o i true (by simp [hit]) tmax emax ob r.nearFuel
        ⟨lo,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.radius_near M P single i hit⟩ valid
      simpa [hit,wis,mis,tident0,eident0] using h
    · have active : C.e≠0 := (present.2 hit).ne'
      have valid:= (Bool.or_eq_true_iff.mp echeck).resolve_left (by simpa using active)
      have h:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.sound M P single o i false (by simp [hit]) tmax emax ob r.farFuel
        ⟨lo,radial.2⟩ valid
      simpa [hit,wis,mis,tident0,eident0] using h
  have bill:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation.owner_le M P z o ends
  have angle : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z o*OneDeep.MixedRim.outerAngle M o≤(C.theta:ℝ)*(r.angle:ℝ) := by
    rcases Bool.or_eq_true_iff.mp ac with zero|checked
    · have h : C.theta=0 := of_decide_eq_true zero
      rw [←tident,h];simp
    · have small : 2/O≤((2/a:ℚ):ℝ) := by
        push_cast
        exact div_le_div_of_nonneg_left (by norm_num) positive ob.1
      rw [tident]
      exact mul_le_mul_of_nonneg_left (Exact.Interval.InverseTrigUpper.asin_sound checked small) tpos
  have window : (C.eta:ℝ)/2*(C.chi:ℝ)*DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation.window M z o ≤
      (C.eta:ℝ)*(C.chi:ℝ)/2*(r.window:ℝ) := by
    rcases Bool.or_eq_true_iff.mp win with zero|checked
    · have h : C.eta=0 := of_decide_eq_true zero
      rw [h];simp
    · cases code : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveWindow.decodeCS r.tree with
      | none => simp [code] at checked
      | some tree =>
        have accepted : tree.check ⟨a,b⟩ (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveWindow.domain ⟨a,b⟩) r.window=true := by simpa only [code] using checked
        have obI : Exact.Interval.Contains ⟨a,b⟩ (ownerRadius M o) := ⟨ob.1,ob.2⟩
        have ww:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveWindow.physical M single o obI winPos tree accepted
        convert mul_le_mul_of_nonneg_left ww (show 0≤(C.eta:ℝ)/2*(C.chi:ℝ) by positivity) using 1; ring
  cases ow : OneDeep.Eleven.Scalar.charges a b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.withOwner with
  | none => simp only [ow,Bool.false_eq_true] at cost
  | some costO =>
    have qcap : costO+C.theta*r.angle+C.eta*(C.chi:ℚ)/2*r.window+
      (C.n:ℚ)/2*r.near+(C.e:ℚ)/2*r.far≤C.price := by simpa only [ow,decide_eq_true_eq] using cost
    have capR : (costO:ℝ)+(C.theta:ℝ)*(r.angle:ℝ)+(C.eta:ℝ)*(C.chi:ℝ)/2*(r.window:ℝ)+
      (C.n:ℝ)/2*(r.near:ℝ)+(C.e:ℝ)/2*(r.far:ℝ)≤(C.price:ℝ) := by
      have hc := (Rat.cast_le (K:=ℝ)).mpr qcap
      push_cast at hc
      exact hc
    have own:=OneDeep.Eleven.Scalar.charges_sound op ob DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.withOwner ow
    rw [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.owner_eq] at own
    rw [←window_mult M P z o,←eident] at bill
    rw [←price_eq M P z o]
    have n : (C.n:ℝ)=2*(DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .neighbors:ℝ)+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .mixed := by
      simp [C,physical,TwelveGroup.Class.n]
    have e : (C.e:ℝ)=2*(DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .exterior:ℝ)+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .mixed := by
      simp [C,physical,TwelveGroup.Class.e]
    rw [n,e] at capR
    change OneDeep.Eleven.beta OneDeep.Eleven.Scalar.Q O+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerPhi M o≤(costO:ℝ) at own
    linarith only [bill,angle,window,own,capR]

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveTariffs
