module

public import DiskCovering.N30.Lower.B18.K10.Bare.ShellPay
public import DiskCovering.N30.Lower.B18.K10.Bare.Restricted.Pay
public import DiskCovering.N30.Lower.B18.K10.Bare.Three
public import DiskCovering.N30.Lower.B18.K10.Bare.Supply
meta import DiskCovering.N30.Lower.B18.K10.Bare.ShellPay
meta import DiskCovering.N30.Lower.B18.K10.Bare.Restricted.Pay
meta import DiskCovering.N30.Lower.B18.K10.Bare.Three
meta import DiskCovering.N30.Lower.B18.K10.Bare.Supply

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShellTotal
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Classification.BoundaryFacePrices
open B17.OneDeep.Eleven DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShellPay Circles.B18Actual.TenBareCircleBounds DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareCircles ShellGeometry.B18Actual.TenShellBoundGeometry
open scoped BigOperators

set_option maxRecDepth 200000 in
theorem all_bands : Book:=by unfold Book; native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram) (zero : ears M.diagram=0) (s : Fin P.size)
local notation "D" => M.diagram
local notation "W" => width M P whole s
local notation "L" => shellLength D (P.vertex s)
local notation "R" => DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.receipt M P whole s
include zero

theorem at_step (j : Band) (k : Fin W) (r : L≤(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell.radius j:ℝ)) :
    (add j:ℝ)≤DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.gain D (left M P whole s k):=by
  let v:=left M P whole s k
  let A:=entries M P whole ⟨s,k⟩
  have e : face D v=A.val:=(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.ordinary M P whole zero s k).2
  have member : P.vertex s∈A.val.val:=by
    change _∈(atom M P whole s k).val
    rw [(atom_incidence M P whole s k).1];simp
  apply one_edge D all_bands j v (P.vertex s) (by rw [e];exact A.property) _ r
  rw [e];exact Finset.mem_inter.mpr ⟨member,whole ▸ (Finset.mem_inter.mp (P.vertex_mem s)).1⟩

theorem width_steps : Planar.B18Actual.RunGeometry.steps M P whole s=W:=by
  rw [Planar.B18Actual.RunGeometry.sum_steps]
  have step (k : Fin W):jump M P whole s k=1:=(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.ordinary M P whole zero s k).1
  simp only [step,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem paid (positive : 0<W) :
    mass L+(if W=3 then 0.198 else 0)≤R:=by
  let k : Fin W:=⟨0,positive⟩
  have e:=(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.ordinary M P whole zero s k).2
  have labels:=(atom_incidence M P whole s k).1
  have on : P.vertex s∈(face D (left M P whole s k)).val:=by rw [e,labels];simp
  have lo:=ShellGeometry.B18Actual.TenShellEarnings.floor D _ _ on _ (boundary_labels D (left M P whole s k)).1
  have size:=width_steps M P whole zero s
  rcases band_or_far lo with ⟨j,jlo,jhi⟩|empty
  · have c:=inside_mass j (by linarith only [lo]) jlo jhi
    have eq : (add j:ℝ)=(if shellCharge j+0.198≤tripleGain j then (shellCharge j:ℝ) else max (shellCharge j:ℝ) (((shellCharge j:ℝ)+0.198)/3)):=by
      unfold add; dsimp only; split_ifs with h
      · rfl
      · push_cast; rfl
    have base : (shellCharge j:ℝ)≤add j:=by rw [eq];split <;> simp
    by_cases three:W=3
    · rw [ite_eq_left three]
      have real3:=size.trans three
      by_cases inRange:shellCharge j+0.198≤tripleGain j
      · have H:=Restricted.B18Actual.TenBareRestrictedPay.earnings M P whole s zero real3
        have E : ((tripleGain j):ℝ)≤R:=by
          unfold tripleGain;split
          next h=>
            apply H.1
            rw [Fans.Three.B18Actual.ThreeFanOriginal.scale_length]
            have cap:(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell.radius j:ℝ)≤2.05:=by
              have hh:(highRad j:ℝ)≤2050:=by exact_mod_cast h
              dsimp [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell.radius,unit];push_cast;linarith only [hh]
            exact jhi.trans cap
          next h=>
            apply H.2
            rw [Fans.Three.B18Actual.ThreeFanOriginal.scale_length]
            have cap:(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell.radius j:ℝ)≤2.15:=by
              have hh:(j.val:ℝ)≤269:=by exact_mod_cast (show j.val≤269 by omega)
              dsimp [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell.radius,highRad,unit];push_cast;linarith only [hh]
            exact jhi.trans cap
        have num : (shellCharge j:ℝ)+0.198≤tripleGain j:=by
          have h := (Rat.cast_le (K:=ℝ)).mpr inRange; push_cast at h; exact h
        linarith only [c,num,E]
      · have each:=Finset.sum_le_sum (s:=Finset.univ) (fun (k:Fin W) _=>at_step M P whole zero s j k jhi)
        have q : ((shellCharge j:ℝ)+0.198)/3≤add j:=by rw [eq,ite_eq_right inRange];exact le_max_right _ _
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at each
        change (W:ℝ)*(add j:ℝ)≤R at each
        rw [three] at each
        push_cast at each
        linarith only [c,q,each]
    · rw [ite_eq_right three,add_zero]
      have part:=Finset.single_le_sum (s:=Finset.univ) (fun (p:Fin W) _=>DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.nonnegative D (left M P whole s p)) (Finset.mem_univ k)
      exact c.trans (base.trans ((at_step M P whole zero s j k jhi).trans part))
  · rw [empty,zero_add]
    by_cases three:W=3
    · rw [ite_eq_left three];exact DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareThree.received M P whole zero s (size.trans three)
    · rw [ite_eq_right three];exact Finset.sum_nonneg (fun k _=>DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain.nonnegative D _)

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShellTotal
