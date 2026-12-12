module

public import DiskCovering.N29.Lower.B17.K10.DeepRimExit
public import DiskCovering.N29.Lower.B17.K10.Twin.Budget
public import DiskCovering.N29.Lower.B17.K10.DeepRatio

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- With two original ears, each actual deep site has at least five neighbours.
Both estimates use the same oriented set of 22 triangles. -/
def TwoEarDegrees (D : PhysicalDiagram d mark r) (x y : Fin n) : Prop :=
  ∀ hb : (positiveOwners d).card=17,(origins D hb).card=2 →
    ∀ z∈({x,y}:Finset (Fin n)),5≤(neighbors D.labels.1 z).card

theorem two_ear_degrees {x y : Fin n} (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (four : FourStarFeasibility D x y) : TwoEarDegrees D x y := by
  intro hb ec z mem
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  have lower := DeepRim.lower_area D M A P hb hn coarse cap T pos 2 ec
  have read : DeepRim.target.get (2 : Fin 3) = 2713/100 := rfl
  have above : 13401/500≤(DeepRim.target.get (2 : Fin 3):ℝ) := by rw [read]; norm_num
  exact (four z mem).2 ⟨T,pos,above.trans lower.le⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open Geometry.Basic (dot length length_nonneg length_sq length_vsub_swap sqNorm vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf
open DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FivePrice
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- An original normalized triangular face has area at most its actual
base length. The circumradius in the sine rule is the radius of that face. -/
theorem face_base {f : Finset (Fin n)} {x y : Fin n} (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (real : f∈D.labels.1) (hx : x∈f) (hy : y∈f) (xy : x≠y) :
    area T d f≤length (vsub (scaled d y) (scaled d x)) := by
  have outside : ¬f⊆({x,y}:Finset (Fin n)) := by
    intro h;have s:=Finset.card_le_card h
    rw [(D.incidences.faces _ real).1,Finset.card_pair xy] at s;omega
  obtain ⟨z,zf,off⟩:=Finset.not_subset.mp outside
  have nz : z≠x ∧ z≠y := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using off
  let θ := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z
  obtain ⟨domain,R,lo,hi,side,price⟩:=DiskCovering.N29.Lower.Classification.FiveLink.corner_data M cap T pos real zf hx hy nz.1 nz.2 xy
  let s := length (vsub (scaled d y) (scaled d x))
  have square : s^2=sqDist (p d x) (p d y) := by
    change length (vsub (scaled d y) (scaled d x))^2=_
    rw [length_vsub_swap]
    exact length_sq _
  have sn : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi domain.1 domain.2
  have bound : s=2*R*Real.sin θ := (sq_eq_sq₀ (length_nonneg _) (mul_nonneg (by linarith only [lo]) sn)).mp
    (by change sqDist (p d x) (p d y)=4*R^2*(Real.sin θ)^2 at side;nlinarith only [square,side])
  have capR := mul_le_mul_of_nonneg_left hi lo
  have factor := mul_nonneg sn (sub_nonneg.mpr (Real.cos_le_one θ))
  have tr : DiskCovering.N29.Lower.Classification.FivePrice.f θ≤2*Real.sin θ := by unfold DiskCovering.N29.Lower.Classification.FivePrice.f;rw [Real.sin_two_mul];nlinarith only [factor]
  have first := mul_le_mul_of_nonneg_left tr (sq_nonneg R)
  have second := mul_le_mul_of_nonneg_right capR sn
  change area T d f≤R^2*DiskCovering.N29.Lower.Classification.FivePrice.f θ at price
  change area T d f≤s
  nlinarith only [price,first,second,bound]

/-- For a side of length at most 9/10 the two parts of its altitude bound
give an area at most 7/8, including both possible positions of the circumcentre. -/
theorem face_short_base {f : Finset (Fin n)} {x y : Fin n} (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (real : f∈D.labels.1) (hx : x∈f) (hy : y∈f) (xy : x≠y)
    (short : length (vsub (scaled d y) (scaled d x))≤9/10) : area T d f≤7/8:=by
  let s:=length (vsub (scaled d y) (scaled d x))
  by_cases tiny:s≤7/8
  · exact (face_base M cap T pos real hx hy xy).trans tiny
  have outside : ¬f⊆({x,y}:Finset (Fin n)):=by
    intro h;have bound:=Finset.card_le_card h
    rw [(D.incidences.faces _ real).1,Finset.card_pair xy] at bound;omega
  obtain ⟨z,zf,off⟩:=Finset.not_subset.mp outside
  have nz : z≠x ∧ z≠y:=by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using off
  let θ:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z
  obtain ⟨domain,R,lo,hi,side,price⟩:=DiskCovering.N29.Lower.Classification.FiveLink.corner_data M cap T pos real zf hx hy nz.1 nz.2 xy
  have sq : s^2=sqDist (p d x) (p d y) := by
    change length (vsub (scaled d y) (scaled d x))^2=_
    rw [length_vsub_swap]
    exact length_sq _
  have sn : 0≤Real.sin θ:=Real.sin_nonneg_of_nonneg_of_le_pi domain.1 domain.2
  have sideEq : s=2*R*Real.sin θ:=(sq_eq_sq₀ (length_nonneg _) (mul_nonneg (by linarith only [lo]) sn)).mp
    (by change sqDist (p d x) (p d y)=4*R^2*(Real.sin θ)^2 at side;nlinarith only [sq,side])
  have upper:=mul_le_mul_of_nonneg_right hi sn
  have sinLo:7/16≤Real.sin θ:=by nlinarith only [tiny,sideEq,upper]
  have cosine:Real.cos θ≤91/100:=by
    by_contra! hc
    nlinarith only [(sq_le_sq₀ (by norm_num : (0:ℝ)≤7/16) sn).mpr sinLo,
      mul_self_lt_mul_self (by norm_num : (0:ℝ)≤91/100) hc,Real.sin_sq_add_cos_sq θ]
  have comp:1+Real.cos θ≤191/100:=by linarith only [cosine]
  have factor : R^2*DiskCovering.N29.Lower.Classification.FivePrice.f θ=(s*R/2)*(1+Real.cos θ):=by rw [sideEq,DiskCovering.N29.Lower.Classification.FivePrice.f,Real.sin_two_mul];ring
  have nonneg : 0≤s*R/2 :=
    div_nonneg (mul_nonneg (show 0≤s from length_nonneg _) lo) (by norm_num)
  have bound:=mul_le_mul_of_nonneg_left comp nonneg
  have product:=mul_le_mul_of_nonneg_left hi (show 0≤s from length_nonneg _)
  change area T d f≤R^2*DiskCovering.N29.Lower.Classification.FivePrice.f θ at price
  rw [factor] at price
  change s≤9/10 at short
  nlinarith only [price,bound,product,short]

/-- The two DDS faces consume the excess of the actual 22-face area over
the remaining twenty face capacities. -/
theorem two_ear_length {x y : Fin n} (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=17)
    (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (xy : x≠y)
    (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) (adj : y∈neighbors D.labels.1 x)
    (ec : (origins D hb).card=2) : 9/10<length (vsub (scaled d y) (scaled d x)) := by
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  let F:=innerRows D
  let G:=(onBlock D.labels.1 Q).filter (fun f=>x∈f ∧ y∈f)
  have two : G.card=2 := (two_seams P xy deep adj).1
  have sub : G⊆F := by
    intro g mem
    obtain ⟨block,_,_⟩:=Finset.mem_filter.mp mem
    obtain ⟨real,subsetQ⟩:=Finset.mem_filter.mp block
    have dis : Disjoint g (positiveOwners d) := Finset.disjoint_left.mpr (fun i ig=>Finset.disjoint_left.mp A.nonowners (subsetQ ig))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨real,by simp [Finset.disjoint_iff_inter_eq_empty.mp dis]⟩)
  have actual {g} (mem : g∈F) : g∈D.labels.1 := by
    rcases Finset.mem_union.mp mem with a|b
    · exact (Finset.mem_filter.mp a).1
    · exact (Finset.mem_filter.mp b).1
  have short : BridgeEars.short D hb:=fun i j edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have size : F.card=22:=inside_count A P hb hn short
  have rest : (F\G).card=20 := by have s:=Finset.card_sdiff_add_card_eq_card sub;omega
  have other:=Finset.sum_le_sum (s:=F\G) (fun f mem=>absolute_cap T pos M cap (actual (Finset.mem_sdiff.mp mem).1))
  by_contra! small
  have each (f) (m : f∈G) := face_short_base M cap T pos (actual (sub m))
    (Finset.mem_filter.mp m).2.1 (Finset.mem_filter.mp m).2.2 xy small
  have both:=Finset.sum_le_sum (s:=G) each
  simp only [Finset.sum_const,nsmul_eq_mul,rest,two] at other both
  have sum:=Finset.sum_sdiff (f:=area T d) sub
  have lower:=Twin.Classification.SeventeenTen.TwinBudget.lower_area D M A P hb hn coarse cap T pos ec
  change 22*(12990381056/10000000000:ℝ)-33/40<∑ f∈F,area T d f at lower
  linarith only [sum,lower,other,both]

/-- A half-plane exclusion, uniform in the imaginary part. -/
theorem ratio_cut {X Y : Point} (yp : 0<length Y) (order : length X≤length Y)
    (proj : (ratio X Y).1*length Y<(eccentricity:ℝ)) (chord : 113/200<length (vsub Y X)) :
    (ratio X Y).1<11/16 := by
  by_contra! right
  have yr:=mul_le_mul_of_nonneg_right right yp.le
  norm_num [eccentricity,B18.Classification.Eighteen.Chord.q] at proj
  have upper : length Y<391/550 := by linarith only [yr,proj]
  have norm : 0<sqNorm Y := length_sq Y ▸ sq_pos_of_pos yp
  have real : (ratio X Y).1*sqNorm Y=dot X Y := by
    change dot X Y/sqNorm Y*sqNorm Y=_;field_simp [norm.ne']
  have low:=mul_le_mul_of_nonneg_right right norm.le
  rw [real] at low
  have near:=pow_le_pow_left₀ (length_nonneg _) order 2
  rw [length_sq,length_sq] at near
  have eqn : length (vsub Y X)^2=sqNorm X+sqNorm Y-2*dot X Y := by
    rw [length_sq];dsimp [vsub,sqNorm,dot];ring
  have maxsq:=pow_le_pow_left₀ yp.le upper.le 2;rw [length_sq] at maxsq
  have minsq:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤113/200) chord.le 2
  nlinarith only [low,near,eqn,maxsq,minsq]

def TwoEarChords (D : PhysicalDiagram d mark r) (x y : Fin n) : Prop :=
  ∀ hb : (positiveOwners d).card=17,(origins D hb).card=2 →
    9/10<length (vsub (scaled d y) (scaled d x)) ∧ (ratio (scaled d x) (scaled d y)).1<11/16

theorem two_ear_chords {x y : Fin n} (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hn : n=29) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (xy : x≠y) (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (adj : y∈neighbors D.labels.1 x) (pair : Pair d D.labels.1 x y) (feasible : RatioSector D x y) : TwoEarChords D x y := by
  intro hb ec
  have chord:=two_ear_length M A P hb hn coarse cap xy deep adj ec
  exact ⟨chord,ratio_cut feasible.1 pair.1 feasible.2.2.1 (lt_trans (by norm_num) chord)⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
