module

public import DiskCovering.N29.Lower.B17.K10.ShellCluster
public import DiskCovering.N29.Lower.B17.SecondFrontierGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (blend dot length length_nonneg length_sq sqNorm sqNorm_nonneg unitDisk_iff vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap sqDist_vsmul)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.DeepCircle B17Unit22.SecondFrontier
open DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.Classification.EightPrice
open Residual.Bridge.Receiver.BridgeLeaf (rim17)
open scoped Classical
noncomputable section

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)}

/-- All crossings of inner and outer faces use the same Voronoi witnesses. -/
structure Frame (D : PhysicalDiagram d m r) (S : Finset (Fin n)) where
  center : (f : {f // f∈D.labels.1}) → Point
  inside : ∀ f,sqNorm (center f)≤B17Unit22.DeepCircle.Q^2
  nearest_paid : ∀ f,∀ j∈f.val,nearest d j (center f) ∧ sqDist (center f) (rho d j)≤(B17Unit22.DeepCircle.Q*r)^2
  near_core : ∀ f,∀ x∈S\shell S (positiveOwners d) D.labels.1,x∈f.val → length (center f)<boundary
  near_owner : ∀ f,∀ x∈positiveOwners d,x∈f.val → boundary<length (center f)

theorem frame (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (pair : Adjacent D S) :
    Nonempty (Frame D S) := by
  obtain ⟨x,y,_,set,ordered,_,yr,_⟩:=pair
  have xy : length (K11.Classification.SeventeenEleven.scaled d x)≤length (K11.Classification.SeventeenEleven.scaled d y):=ordered.1
  have lower (u : Fin n) (core : u∈S\shell S (positiveOwners d) D.labels.1) :
      length (rho d u)<B17Unit22.DeepCircle.Q-3 := by
    rw [set] at core
    rcases Finset.mem_insert.mp core with h|h
    · subst u;simpa [rho,K11.Classification.SeventeenEleven.scaled,B18.Classification.Eighteen.Chord.q,B17Unit22.DeepCircle.Q,shellR] using xy.trans_lt yr
    · obtain rfl:=Finset.mem_singleton.mp h
      simpa [rho,K11.Classification.SeventeenEleven.scaled,B18.Classification.Eighteen.Chord.q,B17Unit22.DeepCircle.Q,shellR] using yr
  have exists_w (f : {f // f∈D.labels.1}) : ∃ c,sqNorm c≤B17Unit22.DeepCircle.Q^2 ∧ ∀ j∈f.val,nearest d j c ∧ sqDist c (rho d j)≤(B17Unit22.DeepCircle.Q*r)^2 := by
    obtain ⟨_,p,unit,loc⟩:=D.incidences.recurs.face_incidences f.property
    refine ⟨vsmul B17Unit22.DeepCircle.Q p,?_,?_⟩
    · have h:=(unitDisk_iff p).mp unit
      have sc : sqNorm (vsmul B17Unit22.DeepCircle.Q p)=B17Unit22.DeepCircle.Q^2*sqNorm p:=by dsimp [vsmul,sqNorm];ring
      rw [sc];simpa only [mul_one] using mul_le_mul_of_nonneg_left h (sq_nonneg B17Unit22.DeepCircle.Q)
    intro j mem
    have cell : VoronoiCell d j p:=⟨unit,loc _ mem⟩
    constructor
    · intro u;dsimp only [rho];rw [sqDist_vsmul,sqDist_vsmul]
      exact mul_le_mul_of_nonneg_left (cell.2 u) (sq_nonneg _)
    · dsimp only [rho];rw [sqDist_vsmul,mul_pow]
      exact mul_le_mul_of_nonneg_left (cell_distance_le M.covering cell) (sq_nonneg _)
  choose w inside paid using exists_w
  have lim : B17Unit22.DeepCircle.Q*r<1 :=
    (mul_le_mul_of_nonneg_left cap (show 0≤B17Unit22.DeepCircle.Q by norm_num)).trans_lt (by norm_num [Root.cap])
  have nn:=mul_nonneg (show 0≤B17Unit22.DeepCircle.Q by norm_num) M.covering.1
  refine ⟨⟨w,inside,paid,?_,?_⟩⟩
  · intro f j core inFace
    have near:=B17Unit22.SecondFrontier.close lim nn (paid f j inFace).2
    have ray:=lower j core
    dsimp only [boundary,B17Unit22.DeepCircle.Q] at ray ⊢
    linarith only [near,ray]
  · intro f j owner inFace
    have lj:=owner_domain_at (R:=B18.Classification.Eighteen.Chord.q) (by norm_num [B18.Classification.Eighteen.Chord.q]) M (by simpa [B18.Classification.Eighteen.Chord.q,B17Unit22.DeepCircle.Q] using lim.le) owner
    have hit:= (paid f j inFace).2
    rw [sqDist_swap] at hit
    have near:=B17Unit22.SecondFrontier.close lim nn hit
    have rad : B17Unit22.DeepCircle.Q-1≤length (rho d j) := by
      rw [rho,length_vsmul_nonneg _ _ (show 0≤B17Unit22.DeepCircle.Q by norm_num)]
      simpa [radialAt,B18.Classification.Eighteen.Chord.q,B17Unit22.DeepCircle.Q] using lj.1
    dsimp only [boundary,B17Unit22.DeepCircle.Q] at rad ⊢
    linarith only [rad,near]

/-- The tangent half-plane at the exit point includes the outer witness. -/
theorem outward {u v z : Point} {t : ℝ} (t0 : 0<t) (t1 : t≤1)
    (eq : z=blend t v u) (rad : length u≤length z) : sqNorm z≤dot z v := by
  have norm := pow_le_pow_left₀ (length_nonneg u) rad 2
  rw [length_sq,length_sq] at norm
  have dist:=sqNorm_nonneg (vsub z u)
  have a : 0≤dot z z-dot z u := by dsimp [dot,sqNorm,vsub] at *;nlinarith only [norm,dist]
  have id : t*(dot z v-sqNorm z)=(1-t)*(dot z z-dot z u) := by
    subst z;dsimp [dot,blend,sqNorm];ring
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left t0).mp (id.symm ▸ mul_nonneg (sub_nonneg.mpr t1) a))

def cuts (F : Frame D S) (inner outer : {f // f∈D.labels.1}) (a b : Fin n) :=
  ∃ t∈Set.Ioc (0:ℝ) 1,let z:=blend t (F.center outer) (F.center inner)
    length z=boundary ∧ sqNorm z≤dot z (F.center outer) ∧ sqDist z (rho d a)=sqDist z (rho d b) ∧
    ∀ j∈[a,b],nearest d j z ∧ sqDist z (rho d j)≤(B17Unit22.DeepCircle.Q*r)^2

theorem crossing (F : Frame D S) (inner outer : {f // f∈D.labels.1}) {a b : Fin n}
    (lo : length (F.center inner)<boundary) (hi : boundary≤length (F.center outer))
    (hit : ∀ j∈[a,b],j∈inner.val ∧ j∈outer.val) : cuts F inner outer a b := by
  obtain ⟨t,valid,rad,equal,near⟩:=B17Unit22.SecondFrontier.segment (r:=B17Unit22.DeepCircle.Q*r) (by norm_num : 0≤boundary) lo.le hi a b
    (fun j h=>F.nearest_paid inner j (hit j h).1) (fun j h=>F.nearest_paid outer j (hit j h).2)
  have pos : 0<t := by
    apply lt_of_le_of_ne valid.1
    intro zero
    have e : length (F.center inner)=boundary:=by simpa [←zero,blend] using rad
    exact lo.ne e
  exact ⟨t,⟨pos,valid.2⟩,rad,outward pos valid.2 rfl (rad.symm ▸ lo.le),equal,near⟩

variable {hb : (positiveOwners d).card=17} {cover : covers n d r}

abbrev coreFace (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (f : Fin 12) : {f // f∈D.labels.1} :=
  ⟨DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.verts (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central C f),(Finset.mem_filter.mp (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central_real C f)).1⟩
abbrev outsideFace (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (j : Fin 10) : {f // f∈D.labels.1} :=
  ⟨DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.verts (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.side C j),DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.side_real C j⟩
def shellPoint (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (j : Fin 10) :=
  DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j)

def Original (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) :=
  ∃ F : Frame D S, ∀ (j : Fin 10) (f : Fin 12),shellPoint C j∈(coreFace C f).val →
    shellPoint C (j+1)∈(coreFace C f).val →
    (∃ x∈S\shell S (positiveOwners d) D.labels.1,x∈(coreFace C f).val) →
    cuts F (coreFace C f) (outsideFace C j) (shellPoint C j) (shellPoint C (j+1))

theorem original (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (pair : Adjacent D S) : Original C := by
  obtain ⟨F⟩:=frame M cap pair
  refine ⟨F,?_⟩
  intro j f a b deep
  obtain ⟨x,h,hit⟩:=deep
  let o:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j
  have inRow : o∈(outsideFace C j).val := by simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.verts,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.side,o]
  have owner : o∈positiveOwners d := by
    unfold o Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner
    rw [Zero.Classification.SeventeenTen.FanLength.ZeroSource.owner_at_pose]
    exact (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  apply crossing F _ _ (F.near_core _ x h hit) (F.near_owner _ o owner inRow).le
  intro i m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨a,by simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.verts,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.side,shellPoint]⟩
  · obtain rfl:=List.mem_singleton.mp m
    exact ⟨b,by simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.verts,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.side,shellPoint]⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle
