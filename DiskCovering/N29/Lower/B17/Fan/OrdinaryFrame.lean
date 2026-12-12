module

public import DiskCovering.N29.Lower.B17.Fan.PortProbe
meta import DiskCovering.N29.Lower.B17.Fan.PortProbe

@[expose] public section

/-! Half-chord and normal distance for the original Voronoi handover.
The same normal parameter determines both the oriented sector and the
sharp perpendicular-bisector constraint of the source ordinary toll. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
open Geometry.Basic (Rotation cross dot length length_nonneg length_sq sqDist_pos sqNorm vsmul vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot

structure Frame (a b : Point) : Prop where
  data : ∃ s c N : ℝ, 0<s ∧ s≤1 ∧ 0≤c ∧ c^2=1-s^2 ∧ 0<N ∧ N≤length a ∧
    4*s^2=sqDist a b ∧ cross a b=2*s*N ∧
    (q:ℝ)^2-1-2*c*N≤dot a b ∧ N^2-s^2≤dot a b

private theorem dot_rot (R : Rotation) (a b : Point) : dot (R.apply a) (R.apply b)=dot a b := by
  dsimp [Geometry.Basic.Rotation.apply,dot]
  nlinarith only [congrArg (fun z : ℝ => z*(a.1*b.1+a.2*b.2)) R.unit]

private theorem local_data {a b z : Point} {s : ℝ} (pos : 0<s) (line : b.1-a.1=2*s ∧ b.2-a.2=0)
    (area : 0<cross a b) (rim : sqNorm z=(q:ℝ)^2) (equal : sqDist a z=sqDist b z) (near : sqDist a z≤1) :
    Frame a b := by
  let m := (a.1+b.1)/2
  let n := -a.2
  have y : b.2=a.2 := sub_eq_zero.mp line.2
  have ax : a.1=m-s := by dsimp [m];linarith only [line.1]
  have bx : b.1=m+s := by dsimp [m];linarith only [line.1]
  have above : cross a b=2*s*n := by dsimp [cross,n];rw [y];nlinarith only [congrArg (fun x : ℝ => x*a.2) line.1]
  have np : 0<n := (mul_pos_iff_of_pos_left (by linarith only [pos] : 0<2*s)).mp (above ▸ area)
  have center : z.1=m := by
    have id : 4*s*(z.1-m)=0 := by dsimp [sqDist] at equal;rw [ax,bx,y] at equal;nlinarith only [equal]
    exact sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_left (ne_of_gt (by linarith only [pos])))
  let k := z.2-a.2
  have ball : s^2+k^2≤1 := by dsimp [sqDist] at near;rw [ax,center] at near;dsimp [k];nlinarith only [near]
  have s1 : s≤1 := by nlinarith only [ball,sq_nonneg k,pos]
  let c := Real.sqrt (1-s^2)
  have cc : c^2=1-s^2 := Real.sq_sqrt (by nlinarith only [ball,sq_nonneg k])
  have kc : |k|≤c := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [sq_abs,cc];linarith only [ball])
  have f := mul_le_mul_of_nonneg_right ((neg_le_abs k).trans kc) np.le
  have norm : dot a b=m^2+n^2-s^2 := by dsimp [dot];rw [ax,bx,y];dsimp [n];ring
  have zz : (q:ℝ)^2=m^2+(k-n)^2 := by dsimp [sqNorm] at rim;rw [center] at rim;dsimp [k,n];nlinarith only [rim]
  have na : n≤length a := (sq_le_sq₀ np.le (length_nonneg _)).mp (by rw [length_sq];dsimp [n,sqNorm];nlinarith only [sq_nonneg a.1])
  have d : 4*s^2=sqDist a b := by dsimp [sqDist];rw [ax,bx,y];ring
  exact ⟨⟨s,c,n,pos,s1,Real.sqrt_nonneg _,cc,np,na,d,above,by nlinarith only [norm,zz,ball,f],by linarith only [norm,sq_nonneg m]⟩⟩

theorem frame {a b z : Point} (area : 0<cross a b) (rim : sqNorm z=(q:ℝ)^2)
    (equal : sqDist a z=sqDist b z) (near : sqDist a z≤1) : Frame a b := by
  let h := vsub b a
  have nz : a≠b := by intro e;rw [e] at area;dsimp [cross] at area;nlinarith only [area]
  have positive : 0<sqNorm h := sqDist_pos nz.symm
  let R := Geometry.Basic.Rotation.align h positive
  have direction := Geometry.Basic.Rotation.align_axis h positive
  have sub : R.apply h=vsub (R.apply b) (R.apply a) := by ext <;> dsimp [Geometry.Basic.Rotation.apply,vsub,h] <;> ring
  rw [sub] at direction
  let s := length h/2
  have line : (R.apply b).1-(R.apply a).1=2*s ∧ (R.apply b).2-(R.apply a).2=0 := by
    have x := congrArg Prod.fst direction
    have y := congrArg Prod.snd direction
    refine ⟨?_,y⟩
    change (R.apply b).1-(R.apply a).1=Real.sqrt (sqNorm h) at x
    dsimp [s,length];linarith only [x]
  have F := local_data (a:=R.apply a) (b:=R.apply b) (z:=R.apply z) (s:=s)
    (div_pos (Real.sqrt_pos.mpr positive) (by norm_num)) line
    (by rwa [Geometry.Basic.SignedAngle.rotation_cross]) (by rwa [Geometry.Basic.Rotation.sqNorm_apply])
    (by simpa only [Geometry.Basic.Rotation.sqDist_apply] using equal) (by rwa [Geometry.Basic.Rotation.sqDist_apply])
  obtain ⟨t,c,N,tl,th,cl,root,pp,Q,dist,ar,lower,straight⟩ := F.data
  simp only [length,Geometry.Basic.Rotation.sqNorm_apply] at Q
  simp only [Geometry.Basic.Rotation.sqDist_apply,Geometry.Basic.SignedAngle.rotation_cross,dot_rot] at dist ar lower straight
  exact ⟨⟨t,c,N,tl,th,cl,root,pp,Q,dist,ar,lower,straight⟩⟩

theorem frame_of_word {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (valid : validFaces w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1)
    (j : Nat) (ordinaryRow : j∈ordinary) : let p := scaled d label; Frame (p (chord j).1) (p (chord j).2) := by
  let p := scaled d label
  have rows : ∀ h∈ordinary,h<17 ∧ chord h=(h,(h+1)%17) := by native_decide
  obtain ⟨jl,ids⟩ := rows j ordinaryRow
  let i : Fin 17 := ⟨j,jl⟩
  let Z := switchPoint t i
  have D := from_original w freq L.covering cap H valid real
  have positive := consecutive_cross D L order H (List.mem_cons_of_mem 1 ordinaryRow)
  obtain ⟨onCircle,tie,covered⟩ := H.closed_arcs.switch_incidence L.covering i
  have dist (v w : Point) : sqDist (vsmul (q:ℝ) v) (vsmul (q:ℝ) w)=(q:ℝ)^2*sqDist w v := by dsimp [sqDist,vsmul];ring
  have norm : sqNorm (vsmul (q:ℝ) Z)=(q:ℝ)^2 := by
    have id : sqNorm (vsmul (q:ℝ) Z)=(q:ℝ)^2*sqNorm Z := by dsimp [sqNorm,vsmul];ring
    change sqNorm Z=1 at onCircle
    rw [id,onCircle,mul_one]
  have up := (sq_le_sq₀ L.covering.1 (by norm_num [Root.cap] : (0:ℝ)≤Root.cap)).mpr cap
  apply frame positive norm
  · rw [ids]
    change sqDist (vsmul (q:ℝ) (d (rimOrder label i))) (vsmul (q:ℝ) Z)=
      sqDist (vsmul (q:ℝ) (d (rimOrder label (cycleNext i)))) (vsmul (q:ℝ) Z)
    change sqDist Z (d (rimOrder label i))=sqDist Z (d (rimOrder label (cycleNext i))) at tie
    rw [dist,dist,tie]
  · rw [ids];change sqDist (vsmul (q:ℝ) _) (vsmul (q:ℝ) Z)≤1;rw [dist]
    have h := (mul_le_mul_of_nonneg_left covered (sq_nonneg (q:ℝ))).trans (mul_le_mul_of_nonneg_left up (sq_nonneg (q:ℝ)))
    exact h.trans (by norm_num [q,Root.cap])

theorem original_frame {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1)
    (j : Nat) (ordinaryRow : j∈ordinary) : let p := scaled d label; Frame (p (chord j).1) (p (chord j).2) :=
  frame_of_word (w:=word) source_checked.2.2.1 L freq cap order H real j ordinaryRow

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
