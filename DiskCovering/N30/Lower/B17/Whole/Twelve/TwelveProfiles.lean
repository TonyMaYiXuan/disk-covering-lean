module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveNear
public import DiskCovering.N30.Lower.B17.Whole.Twelve.Certificates.Sources.TwelveSourceBank

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles
open Root (radius)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.N30.Lower.B17.OneDeep OneDeep.Eleven DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical

def w : ℚ := 47733/200000
def mu : ℚ := 164433/500000
def E : ℚ := Classification.UnifiedKernels.StarPackets.E

/-- The table is read at the actual lower shell radius of each closed interval. -/
def sourceFee (near : Bool) (l : ℚ) : Option ℚ :=
  if near then do
    let p ← Certificates.Sources.TwelveSourceBank.lookup l
    if (p.1:ℚ)/65536≤l then some p.2 else none
  else some 0

def accepts (near : Bool) (th et a b l h cap : ℚ) : Bool :=
  let f:=OneDeep.Eleven.Scalar.feeBisect a b l h 15 0 1
  OneDeep.Eleven.Scalar.feeCut a b l h f &&
    match OneDeep.Eleven.Scalar.charges l h DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.rings, sourceFee near l with
    | some x,some s => decide ((w-th)*f+x+(mu-et)*s≤cap)
    | _,_ => false

def check (near : Bool) (th et a b cap : ℚ) : ℕ→ℚ→ℚ→Bool
  | n,l,h =>
    if accepts near th et a b l h cap then true
    else match n with
      | 0 => false
      | k+1 =>
        let m:=(l+h)/2
        check near th et a b cap k l m && check near th et a b cap k m h

def lower (a : ℚ) := max (OneDeep.Eleven.Scalar.Q-3) (a-2)
def upper (near : Bool) := if near then 2+E else OneDeep.Eleven.Scalar.Q

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem radius_rod (o : Fin M.diagram.B) (i : Fin P.size) (positive : 0<leg M P o i) :
    ownerRadius M o≤rad M P i+2 := by
  have active : 0<OneDeep.GroupWindow.legs M.diagram P o i := by
    dsimp only [leg] at positive
    exact_mod_cast positive
  have link:=OneDeep.GroupWindow.owner_rod M.diagram P i o active
  let S:=scaledSite M.diagram (P.vertex i)
  let C:=scaledSite M.diagram (M.diagram.boundary.owner o)
  have tri:=length_vsub_triangle C S (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap C S] at tri
  change length C≤length S+2
  change length (vsub S C)≤2 at link
  linarith only [tri,link]

theorem radius_near {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z}) (i : Fin P.size)
    (adj : P.vertex i∈neighbors M.diagram.center z) : rad M P i≤((2+E:ℚ):ℝ) := by
  let Z:=scaledSite M.diagram z
  let S:=scaledSite M.diagram (P.vertex i)
  have reach:=neighbor_range M.diagram z (P.vertex i) adj
  have tri:=length_vsub_triangle S Z (0,0)
  rw [length_vsub_zero,length_vsub_zero] at tri
  have zr:=z_bound M single
  change length Z≤OneDeep.Eleven.E at zr
  change 0<length (vsub S Z) ∧ length (vsub S Z)≤2 at reach
  have cap : length S≤2+OneDeep.Eleven.E := by linarith only [zr,tri,reach.2]
  change length S≤_
  simpa [E,Classification.UnifiedKernels.StarPackets.E,OneDeep.Eleven.E] using cap

private theorem source_paid {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z})
    (i : Fin P.size) (near : Bool) (kind : near=true ↔ P.vertex i∈neighbors M.diagram.center z)
    {l s : ℚ} (low : (l:ℝ)≤rad M P i) (out : sourceFee near l=some s) :
    (if near then DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation.cap M P z i else 0)≤(s:ℝ) := by
  cases near with
  | false =>
    have e : (0:ℚ)=s := by simpa [sourceFee] using out
    simp [←e]
  | true =>
    cases hit : Certificates.Sources.TwelveSourceBank.lookup l with
    | none => simp [sourceFee,hit] at out
    | some p =>
      by_cases valid : (p.1:ℚ)/65536≤l
      · have e : p.2=s := by simpa [sourceFee,hit,valid] using out
        obtain ⟨r,good,tick,val⟩:=Certificates.Sources.TwelveSourceBank.find_source p (Certificates.Sources.TwelveSourceBank.lookup_mem hit)
        have floor : r.radius≤l := by unfold Classification.UnifiedKernels.StarPackets.Source.radius;rw [tick];exact valid
        have base : (r.radius:ℝ)≤(l:ℝ) := by exact_mod_cast floor
        simpa [val,e] using DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource.neighbor_cap M P single i (kind.mp rfl) r good (base.trans low)
      · simp [sourceFee,hit,valid] at out

theorem sound {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z}) (o : Fin M.diagram.B)
    (i : Fin P.size) (near : Bool) (kind : near=true ↔ P.vertex i∈neighbors M.diagram.center z)
    {th et a b cap : ℚ} (nonnegW : th≤w) (nonnegM : et≤mu)
    (ob : ownerRadius M o∈Set.Icc (a:ℝ) (b:ℝ))
    (n : ℕ) {l h : ℚ} (tb : rad M P i∈Set.Icc (l:ℝ) (h:ℝ))
    (ok : check near th et a b cap n l h=true) :
    ((w:ℝ)-th)*fee M P o i+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.shellPhi M P i+
      ((mu:ℝ)-et)*(if near then DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation.cap M P z i else 0)≤(cap:ℝ) := by
  have stop {l h : ℚ} (tb : rad M P i∈Set.Icc (l:ℝ) (h:ℝ))
      (yes : accepts near th et a b l h cap=true) :
      ((w:ℝ)-th)*fee M P o i+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.shellPhi M P i+
      ((mu:ℝ)-et)*(if near then DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation.cap M P z i else 0)≤(cap:ℝ) := by
    have parts:=Bool.and_eq_true_iff.mp yes
    have rod:=OneDeep.Eleven.Scalar.feeCut_sound ob tb parts.1
    cases eq : OneDeep.Eleven.Scalar.charges l h DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.rings with
    | none => simp [accepts,eq] at yes
    | some x =>
      cases se : sourceFee near l with
      | none => simp [accepts,eq,se] at yes
      | some s =>
        have booked : (w-th)*(OneDeep.Eleven.Scalar.feeBisect a b l h 15 0 1)+x+(mu-et)*s≤cap := by
          simpa only [eq,se,decide_eq_true_eq] using parts.2
        have cast : ((w:ℝ)-th)*((OneDeep.Eleven.Scalar.feeBisect a b l h 15 0 1:ℚ):ℝ)+(x:ℝ)+((mu:ℝ)-et)*(s:ℝ)≤(cap:ℝ) := by
          have hc := (Rat.cast_le (K:=ℝ)).mpr booked
          push_cast at hc
          exact hc
        have tp : 0<rad M P i := lt_of_lt_of_le (by norm_num [OneDeep.Eleven.Scalar.Q] : 0<((OneDeep.Eleven.Scalar.Q-3:ℚ):ℝ))
          (Leaves.Eleven.LeafEleven.shell_range M P i).1
        have mass:=OneDeep.Eleven.Scalar.charges_sound tp tb DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.rings eq
        rw [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.rings_eq] at mass
        exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left rod (sub_nonneg.mpr (by exact_mod_cast nonnegW))) mass)
          (mul_le_mul_of_nonneg_left (source_paid M P single i near kind tb.1 se)
            (sub_nonneg.mpr (by exact_mod_cast nonnegM)))).trans cast
  induction n generalizing l h with
  | zero => exact stop tb (by simpa [check] using ok)
  | succ n ih =>
    simp only [check] at ok
    split at ok
    next yes => exact stop tb yes
    next =>
      rcases le_total (rad M P i) ((((l+h)/2:ℚ):ℝ)) with lo|hi
      · exact ih ⟨tb.1,lo⟩ (Bool.and_eq_true_iff.mp ok).1
      · exact ih ⟨hi,tb.2⟩ (Bool.and_eq_true_iff.mp ok).2

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles
