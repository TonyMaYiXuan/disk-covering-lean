module

public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Bands
public import DiskCovering.N30.Lower.B18.K10.Ears.RealEdges
public import DiskCovering.N30.Lower.B18.Fans.Three.Original

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBoundGeometry
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars K9.Shell.Ears.TwoEars.Fan TwoEars.Fan K9.Shell.Ears.NinePath.Ring B17.OneDeep.Eleven
open DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellProjection Fans.Three.B18Actual.ThreeFanOriginal DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
def limit (r : ℚ) := r+1
def heightFloor (cut : Bool) (r : ℚ) :=
  if cut then ((Classification.B17Profile.Switch.SeventeenProfile.q-1)^2-1-(limit r)^2)/(2*limit r) else (Classification.B17Profile.Switch.SeventeenProfile.q-limit r)/2
def maxChord (cut : Bool) (r : ℚ) := 1-(heightFloor cut r)^2

structure Measured (cut : Bool) (r : ℚ) (g d x y area : ℝ) : Prop where
  left : x≤(limit r:ℝ)+1
  right : y≤(limit r:ℝ)+1
  gap : g≤Proof.Obstruction.TwoCircleObstruction.halfAngle (limit r) x+Proof.Obstruction.TwoCircleObstruction.halfAngle (limit r) y
  chord : d≤(maxChord cut r:ℝ)
  apex : area≤Ears.B18Actual.TenEarChord.fee (9/20) (Real.arcsin (Real.sqrt d))

noncomputable section

private theorem positive (r : ℚ) (lo : 0≤r) (hi : r≤2.126) :
    0<(limit r:ℝ) ∧ 1+(limit r:ℝ)^2≤((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1)^2 ∧ 0≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1-(r:ℝ) ∧
      2*(9/20:ℝ)≤((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1-(r:ℝ))^2:=by
  have r0:0≤(r:ℝ):=Rat.cast_nonneg.mpr lo
  have r1:(r:ℝ)≤2.126:=by
    have h := Rat.cast_le (K := ℝ).mpr hi
    push_cast at h; norm_num at h ⊢; exact h
  have q:4.586<(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have h:1.46≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1-r:=by linarith only [q,r1]
  have y : (limit r:ℝ)=r+1:=by simp [limit]
  have e:0<(limit r:ℝ):=by linarith only [y,r0]
  have u:(limit r:ℝ)≤3.126:=by linarith only [y,r1]
  refine ⟨e,?_,by linarith only [h],?_⟩
  · nlinarith only [pow_le_pow_left₀ e.le u 2,
      pow_le_pow_left₀ (by norm_num : 0≤(3.586:ℝ)) (by linarith only [q] : (3.586:ℝ)≤Classification.B17Profile.Switch.SeventeenProfile.q-1) 2]
  · nlinarith only [pow_le_pow_left₀ (by norm_num : 0≤(1.46:ℝ)) h 2]

theorem scale_angle (A B : Point) : DiskCovering.Geometry.Basic.VectorAngle.angle (Fans.Three.B18Actual.ThreeFanOriginal.norm A) (Fans.Three.B18Actual.ThreeFanOriginal.norm B)=DiskCovering.Geometry.Basic.VectorAngle.angle A B:=by
  unfold DiskCovering.Geometry.Basic.VectorAngle.angle
  rw [scale_dot,scale_length,scale_length]
  congr 1
  by_cases la:length A=0
  · simp [la]
  by_cases lb:length B=0
  · simp [lb]
  field_simp [ne_of_gt u_pos,la,lb]

variable {n : Nat} (D : RadialStrictVoronoiCover n radius)

def shellLength (s : Fin D.m) := length (D.center s)/upperRadius

theorem apex (r : ℚ) (lo : 0≤r) (hi : r≤2.126) (s : Fin D.m) (f : D.Face) (members : f.val∩Q D={s})
    (rad : shellLength D s≤(r:ℝ))
    (front : ∀z∈f.val,z≠s → ((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1)*upperRadius≤length (D.center z)) :
    Ears.B18Actual.TenEarRealEdges.bill D f≤Ears.B18Actual.TenEarChord.fee (9/20) (Real.arcsin (normalizedChord D upperRadius (Q D) f)):=by
  have hz : s∈f.val:= (Finset.mem_inter.mp (members.symm ▸ Finset.mem_singleton_self s)).1
  let G : IncidentFace D.center s:=⟨f,hz⟩
  have card : (f.val∩Q D).card=1:=by rw [members];simp
  have name : singleLabel D card=s:=by
    have m:singleLabel D card∈f.val∩Q D:=by
      rw [(Finset.card_eq_one.mp card).choose_spec];exact Finset.mem_singleton_self _
    rw [members] at m;exact Finset.mem_singleton.mp m
  have chord : normalizedChord D upperRadius (Q D) f=oppositeLength G/(2*upperRadius):=by
    unfold normalizedChord
    rw [dite_eq_left card]
    have hopp : ∀ (u : Fin D.m) (hu : u ∈ f.val), u = s →
        oppositeLength (⟨f, hu⟩ : IncidentFace D.center u) = oppositeLength G := by
      rintro u hu rfl; rfl
    rw [hopp _ _ name]
  have cost : sector D (Q D) f=faceAngle G:=by
    rw [sector_on,members,Finset.sum_singleton,angleAt,dite_eq_left hz]
  let k:ℝ:=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1-(r:ℝ)
  have ray (i : Fin 2) : k*upperRadius≤length (vsub (D.center (other G i)) (D.center s)):=by
    have h:=front _ (other_mem G i) (other_ne G i)
    have t:=length_vsub_triangle (D.center (other G i)) (D.center s) (0,0)
    rw [length_vsub_zero,length_vsub_zero] at t
    have radialBound:=(div_le_iff₀ u_pos).mp rad
    dsimp only [k];nlinarith only [h,t,radialBound]
  have checked:=DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellAcute.face D.normalizedCover G u_pos (D.rho_lt.trans radius_lt_upperRadius).le
    (9/20) k (by norm_num) (positive r lo hi).2.2.1 (positive r lo hi).2.2.2 ray
  rw [chord,Ears.B18Actual.TenEarRealEdges.bill,cost]
  exact checked

theorem from_face (cut : Bool) (r : ℚ) (lo : 0≤r) (hi : r≤2.126) (i k : Fin D.B) (s : Fin D.m) (f : D.Face)
    (hf:f∈layer D (Q D) 1) (sm : s∈f.val∩Q D) (af : O D i∈f.val) (bf : O D k∈f.val)
    (ab : O D i≠O D k) (rad : shellLength D s≤(r:ℝ))
    (ordinary : cut=false → k=N D i ∧ f=Classification.BoundaryFacePrices.face D i) :
    Measured cut r (turn D i k) (square D i k)
      (outerRadius D i) (outerRadius D k) (Ears.B18Actual.TenEarRealEdges.bill D f):=by
  let A:=Fans.Three.B18Actual.ThreeFanOriginal.norm (D.center (O D i));let B:=Fans.Three.B18Actual.ThreeFanOriginal.norm (D.center (O D k));let W:=Fans.Three.B18Actual.ThreeFanOriginal.norm (D.witness f)
  have U:=D.rho_lt.trans radius_lt_upperRadius
  have shrink (a b : Point) (h:sqDist a b≤D.rho^2) : sqDist (Fans.Three.B18Actual.ThreeFanOriginal.norm a) (Fans.Three.B18Actual.ThreeFanOriginal.norm b)≤1:=by
    rw [scale_dist,div_le_one (sq_pos_of_pos u_pos)]
    exact h.trans (pow_le_pow_left₀ D.radius_nonneg U.le 2)
  have wa : sqDist W A≤1:=shrink _ _ (D.witness_rods f af)
  have wb : sqDist W B≤1:=shrink _ _ (D.witness_rods f bf)
  have ws : sqDist (Fans.Three.B18Actual.ThreeFanOriginal.norm (D.center s)) W≤1:=by rw [sqDist_swap];exact shrink _ _ (D.witness_rods f (Finset.mem_inter.mp sm).1)
  have wh : length W≤(limit r:ℝ):=by
    have h:=radial W (Fans.Three.B18Actual.ThreeFanOriginal.norm (D.center s)) ws
    have hs : length (Fans.Three.B18Actual.ThreeFanOriginal.norm (D.center s)) = length (D.center s) / upperRadius := scale_length _
    rw [hs] at h
    change length (D.center s)/upperRadius≤_ at rad
    simp only [limit,Rat.cast_add,Rat.cast_one];linarith only [h,rad]
  have a : length A=outerRadius D i:=scale_length _
  have b : length B=outerRadius D k:=scale_length _
  have aa:=(K9.Shell.Ears.TwoEars.Fan.Double.region D U i).1
  have bb:=(K9.Shell.Ears.TwoEars.Fan.Double.region D U k).1
  change (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤outerRadius D i at aa
  change (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤outerRadius D k at bb
  rw [←a] at aa;rw [←b] at bb
  have q : 4<(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have low : 0≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1:=by linarith only [q]
  have ap:=angle_pair A B W (positive r lo hi).1 (by linarith only [q,aa]) (by linarith only [q,bb]) wh
    ((positive r lo hi).2.1.trans (pow_le_pow_left₀ low aa 2)) ((positive r lo hi).2.1.trans (pow_le_pow_left₀ low bb 2)) wa wb
  rw [a,b,scale_angle] at ap
  have z : halfSide A B=Real.sqrt (square D i k):=by
    rw [Ears.B18Actual.TenEarOriginal.half]
    dsimp only [halfSide,Energy.SupportCapacity.SupportCapacityGeometry.edgeLength,A,B]
    rw [scale_sub,scale_length,length_vsub_swap];ring
  have nonneg:0≤square D i k:=by dsimp [square,TwoEars.Fan.Zero.sideSq];positivity
  have frac : 0≤(heightFloor cut r:ℝ):=by
    cases cut
    · simp only [heightFloor,Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat]
      have h:=(positive r lo hi).2.2.1
      dsimp only [limit];push_cast;linarith only [h]
    · simp only [heightFloor,ite_true,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
      exact div_nonneg (by linarith only [(positive r lo hi).2.1]) (by linarith only [(positive r lo hi).1])
  have base : (heightFloor cut r:ℝ)≤height A B:=by
    cases cut
    · obtain ⟨rfl,_⟩:=ordinary rfl
      let P:=Fans.Three.B18Actual.ThreeFanOriginal.norm (D.boundary.switch i)
      have p : length P=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by
        dsimp only [P];rw [scale_length,D.boundary.switch_eq_next_start,DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundaryPoint_length]
        norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]
      have pa : sqDist P A≤1:=shrink _ _ (D.anchor_rods i).2
      have pb : sqDist P B≤1:=by
        apply shrink
        rw [D.boundary.switch_eq_next_start]
        exact (D.anchor_rods _).1
      simpa [heightFloor] using plain_height A B W P p wh wa wb pa pb
    · simpa [heightFloor] using cut_height A B W (by linarith only [q] : 1≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)) (positive r lo hi).1 aa bb wh wa wb
  have cutoff:=pow_le_pow_left₀ frac base 2
  rw [(mid A B W wa wb).1,z,Real.sq_sqrt nonneg] at cutoff
  have named : f.val∩Q D={s}:=by
    have le : ({s}:Finset (Fin D.m))⊆f.val∩Q D:=Finset.singleton_subset_iff.mpr sm
    exact (Finset.eq_of_subset_of_card_le le (by simp [(Finset.mem_filter.mp hf).2])).symm
  have exactly : f.val={s,O D i,O D k}:=face_vertices_of_three D.normalizedCover f
    (fun h=>out D i (h ▸ (Finset.mem_inter.mp sm).2))
    (fun h=>out D k (h ▸ (Finset.mem_inter.mp sm).2)) ab (Finset.mem_inter.mp sm).1 af bf
  have outside (v : Fin D.m) (on:v∈f.val) (ne:v≠s) : ((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1)*upperRadius≤length (D.center v):=by
    rw [exactly] at on
    rcases (by simpa [ne] using on : v=O D i ∨ v=O D k) with rfl|rfl
    · exact (le_div_iff₀ u_pos).mp (K9.Shell.Ears.TwoEars.Fan.Double.region D U i).1
    · exact (le_div_iff₀ u_pos).mp (K9.Shell.Ears.TwoEars.Fan.Double.region D U k).1
  have atA:=apex D r lo hi s f named rad outside
  rw [chord_of_pair D (Finset.mem_filter.mp hf).2 ab af bf (out D _) (out D _) upperRadius,←Ears.B18Actual.TenEarOriginal.half] at atA
  refine ⟨by rw [←a];linarith only [radial A W wa,wh],by rw [←b];linarith only [radial B W wb,wh],
    ap,by simpa only [maxChord,Rat.cast_sub,Rat.cast_pow,Rat.cast_one] using (le_sub_comm.mp cutoff),atA⟩

end
end DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBoundGeometry
