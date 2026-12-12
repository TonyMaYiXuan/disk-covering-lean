module

public import DiskCovering.N29.Lower.B17.K11.Physical
public import DiskCovering.N29.Lower.B18.TwoFans
public import DiskCovering.N29.Lower.Residual.Bridge.Leaf
public import DiskCovering.Geometry.Rod.AngularWitness

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open Geometry.Basic (cross dot length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_pos sqNorm sqNorm_scale unitDisk_iff vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord K11.Classification.SeventeenEleven Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

abbrev testR : ℚ := B18.Classification.Eighteen.Chord.q-4
abbrev shellR : ℚ := B18.Classification.Eighteen.Chord.q-3

theorem radial {n : ℕ} (d : Fin n→Point) (i : Fin n) :
    length (scaled d i)=(B18.Classification.Eighteen.Chord.q:ℝ)*length (d i) := length_vsmul_nonneg _ _ (by norm_num [B18.Classification.Eighteen.Chord.q])

theorem far {S : Finset (Fin n)} (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d)
    (W : CountWindow d r) (cap : r≤(Root.cap:ℝ)) (Sdef : S=shell Q (positiveOwners d) D.labels.1)
    (i : Fin n) (mem : i∈S∪positiveOwners d) : (shellR:ℝ)≤length (scaled d i) := by
  have pos : 0<(B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [B18.Classification.Eighteen.Chord.q]
  have small := (lt_div_iff₀ (cover_radius_pos L.covering)).mp (scaled_target (cover_radius_pos L.covering) cap)
  have reduce : 1-3*r≤length (d i) := by
    rcases Finset.mem_union.mp mem with s|o
    · exact shell_lower D L.covering W (Sdef ▸ s)
    · linarith only [DiskCovering.N29.Lower.Classification.NineDisk.far L.covering.1 i (W.positive_touch o),L.covering.1]
  rw [radial]
  push_cast
  nlinarith only [small,mul_le_mul_of_nonneg_left reduce pos.le]

/-- A true pair of deep labels covers every point of the closed central disk;
even its rim is separated from all other original disks by q*r<1. -/
theorem inner_disk (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d)
    (W : CountWindow d r) (cap : r≤(Root.cap:ℝ)) {x y : Fin n}
    (full : Q=Finset.univ \ positiveOwners d) (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    {p : Point} (hp : length p≤(testR:ℝ)) : sqDist p (scaled d x)<1 ∨ sqDist p (scaled d y)<1 := by
  let q : ℝ := B18.Classification.Eighteen.Chord.q
  have pos : 0<q := by norm_num [q,B18.Classification.Eighteen.Chord.q]
  have hr := cover_radius_pos L.covering
  have small : q*r<1 := (lt_div_iff₀ hr).mp (scaled_target hr cap)
  let u := vsmul (1/q) p
  have back : vsmul q u=p := by ext <;> dsimp [vsmul,u] <;> field_simp [pos.ne']
  have disk : inUnitDisk u := by
    apply (unitDisk_iff _).mpr
    have hu : length u=(1/q)*length p := length_vsmul_nonneg _ _ (one_div_nonneg.mpr pos.le)
    have leQ : length p≤q := hp.trans (by norm_num [testR,B18.Classification.Eighteen.Chord.q,q])
    have one : length u≤1 := by rw [hu,one_div_mul_eq_div]; exact (div_le_one pos).mpr leQ
    simpa only [length_sq,one_pow] using pow_le_pow_left₀ (length_nonneg _) one 2
  obtain ⟨i,near⟩ := L.covering.2 u disk
  have leg : sqDist p (scaled d i)≤(q*r)^2 := by
    rw [←back];change sqDist (vsmul q u) (vsmul q (d i))≤_
    rw [sqDist_vsmul,mul_pow];exact mul_le_mul_of_nonneg_left near (sq_nonneg _)
  have actual : sqDist p (scaled d i)<1 := leg.trans_lt (by nlinarith only [mul_pos (sub_pos.mpr small) (show 0<1+q*r by positivity)])
  by_cases first : i=x
  · exact Or.inl (first ▸ actual)
  by_cases last : i=y
  · exact Or.inr (last ▸ actual)
  have outside : i∈shell Q (positiveOwners d) D.labels.1 ∪positiveOwners d := by
    by_cases own : i∈positiveOwners d
    · exact Finset.mem_union_right _ own
    · apply Finset.mem_union_left;by_contra ns
      have iq : i∈Q := full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,own⟩
      have z : i∈({x,y}:Finset (Fin n)) := deep ▸ Finset.mem_sdiff.mpr ⟨iq,ns⟩
      simp [first,last] at z
  have lo := far D L W cap rfl i outside
  have t := length_vsub_triangle (scaled d i) p (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (scaled d i) p] at t
  norm_num [shellR,testR,B18.Classification.Eighteen.Chord.q] at lo hp
  linarith only [lo,hp,small,t,length_le_radius_of_sqDist_le (mul_nonneg pos.le hr.le) leg]

theorem scaled_injective (L : CappedMinimum 29 n r d) : Function.Injective (scaled d) := by
  intro x y eq
  apply L.distinct
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  dsimp [scaled,vsmul] at a b
  exact Prod.ext (mul_left_cancel₀ (show (B18.Classification.Eighteen.Chord.q:ℝ)≠0 by norm_num [B18.Classification.Eighteen.Chord.q]) a)
    (mul_left_cancel₀ (show (B18.Classification.Eighteen.Chord.q:ℝ)≠0 by norm_num [B18.Classification.Eighteen.Chord.q]) b)

/-- Evaluating the actual near and far disks at the two antipodal points on
their common projected line gives the near-radius and cross-product bounds
together. It does not presuppose a Delaunay edge between the deep centers. -/
theorem perpendicular {X Y : Point} (xy : X≠Y) (order : length X≤length Y)
    (disk : ∀ p : Point,length p≤(testR:ℝ) → sqDist p X≤1 ∨ sqDist p Y≤1) :
    (length X)^2+(2*(testR:ℝ)/length (vsub Y X))*|cross X Y|≤1-(testR:ℝ)^2 := by
  let t := length (vsub Y X)
  have tp : 0<t := Real.sqrt_pos.mpr (sqDist_pos xy.symm)
  let u : Point := (-(Y.2-X.2)/t,(Y.1-X.1)/t)
  have unit : sqNorm u=1 := by
    have sq := length_sq (vsub Y X)
    change t^2=(Y.1-X.1)^2+(Y.2-X.2)^2 at sq
    dsimp [sqNorm,u];field_simp [tp.ne']; nlinarith only [sq]
  have por (a : ℝ) : sqDist (vsmul a u) X≤sqDist (vsmul a u) Y := by
    have seq := pow_le_pow_left₀ (length_nonneg _) order 2
    rw [length_sq,length_sq] at seq
    have base : sqDist (vsmul a u) Y-sqDist (vsmul a u) X=sqNorm Y-sqNorm X := by
      dsimp [sqDist,vsmul,u,sqNorm];ring
    linarith only [base,seq]
  have dist (a : ℝ) : sqDist (vsmul a u) X=a^2+sqNorm X+2*a*cross X Y/t := by
    have expand : sqDist (vsmul a u) X=a^2*sqNorm u+sqNorm X-2*a*dot u X := by dsimp [sqDist,vsmul,sqNorm,dot];ring
    have dp : dot u X= -(cross X Y)/t := by dsimp [dot,cross,u];ring
    rw [expand,unit,dp];ring
  have Rpos : 0<(testR:ℝ) := by norm_num [testR,B18.Classification.Eighteen.Chord.q]
  have both (a : ℝ) (abs : |a|=(testR:ℝ)) : a^2+sqNorm X+2*a*cross X Y/t≤1 := by
    have lp : length (vsmul a u)=(testR:ℝ) := by rw [length,sqNorm_scale,unit,mul_one,Real.sqrt_sq_eq_abs,abs]
    rcases disk _ lp.le with hx|hy
    · rwa [dist] at hx
    · exact (dist a) ▸ (por a).trans hy
  change (length X)^2+(2*(testR:ℝ)/t)*|cross X Y|≤1-(testR:ℝ)^2
  rw [length_sq]
  by_cases h : 0≤cross X Y
  · rw [abs_of_nonneg h]
    have bound : (testR:ℝ)^2 + (sqNorm X + 2*(testR:ℝ)/t*cross X Y) ≤ 1 := by
      convert both _ (abs_of_pos Rpos) using 1; ring
    linarith only [bound]
  · rw [abs_of_neg (lt_of_not_ge h)]
    have b := both (-(testR:ℝ)) (by rw [abs_neg,abs_of_pos Rpos])
    have bound : (testR:ℝ)^2 + (sqNorm X + 2*(testR:ℝ)/t*(-cross X Y)) ≤ 1 := by
      convert b using 1; ring
    linarith only [bound]

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
