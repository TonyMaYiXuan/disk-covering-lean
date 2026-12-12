module

public import DiskCovering.N28.Lower.B15.ChordPrice
public import DiskCovering.N28.Lower.Classification.ActualAnnulus
public import DiskCovering.N28.Lower.Minimality.OwnerChords15
public import DiskCovering.N28.Lower.Minimality.FanArea16
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle

@[expose] public section

namespace DiskCovering.N28.Lower.B15.OwnerChords
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses cell_distance_le)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.OwnerJensen Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open Geometry.Wheel.PolarChordDistance DiskCovering.N28.Lower.B15.ChordPrice Geometry.Radial.BoundaryCenterWinding
open Classification.OwnerCycleRotation (shifted next_shift)
open Minimality.TwoSideCapacity (sides corner_of_edge)
open scoped BigOperators Classical
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}

private abbrev area2 (f : VoronoiFace d) : ℝ :=
  ∑ e ∈ directedEdges (positiveTriangle f), cross (d e.1) (d e.2)

private def price (x y : Point) := cross x y/(2*upperRadius^2)
private def normalizedLength (p : Point) := length p/upperRadius
private def delta (C : BoundaryCycle d) (j : Fin C.count) := 2*Real.pi*edgeTurn C j

private theorem ordinary_angle (hn : NormalizedCover d upperRadius) (j : Fin C.count) :
    delta C j≤Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner j))+
      Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner (C.next j))) := by
  have h := edge_le_mean C hn (by norm_num [upperRadius,upperRadiusQ])
    (by norm_num [upperRadius,upperRadiusQ]) j
  unfold footprint Energy.SupportCapacity.UnitCircleFootprint.share at h
  unfold delta
  field_simp [Real.pi_pos.ne'] at h ⊢
  linarith only [h]

private theorem short (hn : NormalizedCover d upperRadius) (j : Fin C.count) : delta C j≤46/100 := by
  obtain ⟨i,_,hi⟩ := actual_cell C hn j
  obtain ⟨k,_,hk⟩ := actual_cell C hn (C.next j)
  have bound (s : Cell) : (ang s:ℝ)≤23/100 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr (bounds_checked s).2.2.2
  linarith only [ordinary_angle hn j,hi,hk,bound i,bound k]

private theorem split_sum (f : Fin 15 → ℝ) :
    (∑ i,f i)=(∑ k∈Finset.range 13,f (Fin.ofNat 15 k))+f 13+f 14 := by
  let g (k : Nat) := f (Fin.ofNat 15 k)
  have h := Fin.sum_univ_eq_sum_range g 15
  have same (i : Fin 15) : g i.val=f i := congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  simp only [same] at h
  rw [h]
  change (∑ k∈Finset.range (14+1),g k)=_
  rw [Finset.sum_range_succ]
  change (∑ k∈Finset.range (13+1),g k)+g 14=_
  rw [Finset.sum_range_succ]
  rfl

private theorem cut_face (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ)
    (hp : PrivateWitnesses d σ) (h15 : C.count=15) (u : Fin 15)
    {f : VoronoiFace d} (h13 : C.owner (shifted h15 u 13)∈f.val) (h0 : C.owner (shifted h15 u 0)∈f.val) :
    ∃ F : VoronoiFace d, area2 F =
      cross (d (C.owner (shifted h15 u 13))) (d (C.owner (shifted h15 u 14))) +
      cross (d (C.owner (shifted h15 u 14))) (d (C.owner (shifted h15 u 0))) +
      cross (d (C.owner (shifted h15 u 0))) (d (C.owner (shifted h15 u 13))) := by
  let e := shifted h15 u
  let o := C.owner ∘ e
  have inj : Function.Injective o := C.owner_injective.comp e.injective
  have diff : ∀ i : Fin 15,i≠i+1 := by decide +kernel
  have near (i : Fin 15) : VoronoiAdjacent d (o i) (o (i+1)) := by
    obtain ⟨a,b⟩ := C.switch_cells (e i)
    refine ⟨inj.ne (diff i),C.switch (e i),a,?_⟩
    rwa [next_shift h15 u i] at b
  have across : VoronoiAdjacent d (o 0) (o 13) := ⟨inj.ne (by decide),f.witness,
    f.witness_mem hn.no_three_collinear _ h0,f.witness_mem hn.no_three_collinear _ h13⟩
  obtain ⟨F,hF⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face hs hp (near 13) (near 14) across
  change F.val={o 13,o 14,o 0} at hF
  have h14 : o 14∈F.val := by rw [hF]; simp
  have edge := boundary_face_directed C hn (by norm_num [upperRadius,upperRadiusQ]) (e 13) F
    (show o 13∈F.val by rw [hF]; simp) (by rw [next_shift h15 u 13]; exact h14)
  rw [next_shift h15 u 13] at edge
  change (o 13,o 14) ∈ sides F at edge
  obtain ⟨v,K⟩ := corner_of_edge hn F edge
  have hne13 : o 0 ≠ o 13 := inj.ne (by decide)
  have hne14 : o 0 ≠ o 14 := inj.ne (by decide)
  have v0 : o 0 ∈ F.val := by rw [hF]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [K.vertices,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at v0
  have eq : o 0=v := (v0.resolve_left hne13).resolve_left hne14
  refine ⟨F,?_⟩
  change (∑ p ∈ sides F, cross (d p.1) (d p.2)) = _
  rw [K.edges,←eq]
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
    K.ia,hne13.symm,hne14.symm,false_and,or_self,not_false_eq_true,Finset.sum_singleton]
  change _ = cross (d (o 13)) (d (o 14))+cross (d (o 14)) (d (o 0))+cross (d (o 0)) (d (o 13))
  ring

/-- The two-edge cap is one original positive triangle. The complementary
13-edge chain and its closing chord use the same fourteen original sites. -/
theorem no_two_step (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ)
    (hp : PrivateWitnesses d σ) (h15 : C.count=15) (u : Fin 15) (F : VoronoiFace d)
    (h13 : C.owner (shifted h15 u 13)∈F.val) (h0 : C.owner (shifted h15 u 0)∈F.val) : False := by
  let e := shifted h15 u
  let p (i : Fin 15) := d (C.owner (e i))
  let δ (i : Fin 15) := delta C (e i)
  let area (i : Fin 15) := price (p i) (p (i+1))
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  choose s hrad hang using fun i : Fin 15 => actual_cell C hn (e i)
  have lower (i : Fin 15) : (rad (s i):ℝ)≤normalizedLength (p i) := (le_div_iff₀ hu).mpr (hrad i)
  have pos (i : Fin 15) : 0<δ i := mul_pos (by positivity) (Classification.OwnerPositive.turn_pos C hn hh _)
  have angle (i : Fin 15) : δ i≤(ang (s i):ℝ)+ang (s (i+1)) := by
    have b := ordinary_angle hn (e i)
    rw [next_shift h15 u i] at b
    exact b.trans (add_le_add (hang i) (hang (i+1)))
  have val (i : Fin 15) : Geometry.Basic.SignedAngle.value (p i) (p (i+1))=δ i := by
    dsimp [δ,delta,edgeTurn,Geometry.Basic.SignedAngle.turn,p,e]
    rw [next_shift h15 u i]
    field_simp [Real.pi_ne_zero]
  have mass (i : Fin 15) : area i=normalizedLength (p i)*normalizedLength (p (i+1))*Real.sin (δ i)/2 := by
    change cross (p i) (p (i+1))/(2*upperRadius^2)=_
    rw [Geometry.Basic.SignedAngle.cross_value,val]
    unfold normalizedLength
    ring
  let index (k : Nat) := Fin.ofNat 15 k
  have idx (k : Nat) : index (k+1)=index k+1 := by
    apply Fin.ext; change (k+1)%15=(k%15+1)%15; omega
  have ordinary (k : Nat) (_ : k<13) : (energy (s (index k)) (s (index (k+1)))
      (ang (s (index k))+ang (s (index (k+1)))):ℝ) ≤ area (index k)-22*δ (index k) := by
    rw [idx,mass]
    exact cost _ _ (lower _) (lower _) (pos _).le (by exact_mod_cast angle _)
      (by linarith only [(bounds_checked (s (index k))).2.2.2,(bounds_checked (s (index k+1))).2.2.2])
  let tc := δ 13+δ 14
  obtain ⟨t,_,rep⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase ((owner_bounds C hn hu hh (e 13)).1)
  have hb := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=p 14) ((owner_bounds C hn hu hh (e 13)).1) rep
  rw [show Geometry.Basic.SignedAngle.value (p 13) (p 14)=δ 13 from val 13] at hb
  have hc := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=p 0) ((owner_bounds C hn hu hh (e 14)).1) hb
  rw [show Geometry.Basic.SignedAngle.value (p 14) (p 0)=δ 14 from val 14] at hc
  change p 13=polarPoint (length (p 13)) t at rep
  have shiftPhase : t+δ 13+δ 14-t=tc := by dsimp [tc]; ring
  have tc0 : 0≤tc := (add_pos (pos 13) (pos 14)).le
  have tcπ : tc≤Real.pi := by dsimp [tc,δ]; linarith only [short hn (e 13),short hn (e 14),Real.pi_gt_three]
  have near (j : Fin 28) (hj : j∈F.val) : sqDist (d j) F.witness≤upperRadius^2 := by
    rw [sqDist_swap]; exact cell_distance_le hn.covering (F.witness_mem hn.no_three_collinear _ hj)
  have small := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (near _ h13) (near _ h0)
  have hd := sqDist_polar_halfangle rep hc (eta:=tc) (congrArg Real.cos shiftPhase.symm)
  have dsum : (length (p 13)+length (p 0))*Real.sin (tc/2)≤2*upperRadius := by
    apply le_of_sq_le_sq _ (by positivity)
    change sqDist (p 13) (p 0)≤4*upperRadius^2 at small
    nlinarith only [hd,small,mul_nonneg (sq_nonneg (length (p 13)-length (p 0))) (sq_nonneg (Real.cos (tc/2)))]
  have θ := short_angle (s 13) (s 0) (lower 13) (lower 0) tc0 tcπ (by
    unfold normalizedLength
    rw [←add_div,div_mul_eq_mul_div]
    exact (div_le_iff₀ hu).mpr dsum)
  have endprice := cost (s 13) (s 0) (lower 13) (lower 0) tc0 θ (ends_checked _ _).2.1
  have ac : price (p 13) (p 0)=normalizedLength (p 13)*normalizedLength (p 0)*Real.sin tc/2 := by
    unfold price
    rw [show cross (p 13) (p 0)=length (p 13)*length (p 0)*Real.sin tc by
      conv_lhs => rw [rep,hc,Geometry.FiniteComplex.FiniteSectorPacking.cross_polar,shiftPhase]]
    unfold normalizedLength
    ring
  rw [←ac] at endprice
  have ec : (v 0 (s 13):ℝ)+v 0 (s 0) ≤ (energy (s 13) (s 0) (cut (s 13) (s 0)):ℝ) := by
    exact_mod_cast (ends_checked (s 13) (s 0)).2.2.2
  have wrap := e.sum_comp (delta C)
  change (∑ i,δ i)=_ at wrap
  have circ : (∑ i,delta C i)=2*Real.pi := by
    have oneTurn : (∑ i,edgeTurn C i)=1 := boundary_centers_turn_one C hn hh
    simp only [delta,←Finset.mul_sum,oneTurn,mul_one]
  rw [circ,split_sum] at wrap
  have greater := chain (fun k => s (index k)) (fun k => area (index k)) (fun k => δ (index k))
    ordinary (by change (v 0 (s 0):ℝ)+v 0 (s 13)≤price (p 13) (p 0)-22*tc; linarith only [ec,endprice])
    (by change _+(δ 13+δ 14)=_; linarith only [wrap])
  obtain ⟨cap,T⟩ := cut_face hn hs hp h15 u h13 h0
  have area_eq := Classification.FaceBudget.owner_eq_faces C hn hh
  let crossSum (j : Fin C.count) := cross (d (C.owner j)) (d (C.owner (C.next j)))
  have entry (j : Fin 15) : crossSum (e j)=(2*upperRadius^2)*area j := by
    unfold crossSum area price
    rw [next_shift h15 u j]
    field_simp [hu.ne']
    ring
  have left := e.sum_comp crossSum
  rw [show (∑ j,crossSum (e j))=(2*upperRadius^2)*∑ j,area j by simp only [entry,Finset.mul_sum]] at left
  change _=∑ j,crossSum j at left
  change (∑ j,crossSum j)=∑ f : VoronoiFace d,area2 f at area_eq
  have caparea : area2 cap=(2*upperRadius^2)*(area 13+area 14-price (p 13) (p 0)) := by
    rw [T]
    change cross (p 13) (p 14)+cross (p 14) (p 0)+cross (p 0) (p 13)=_
    change _=(2*upperRadius^2)*(price (p 13) (p 14)+price (p 14) (p 0)-price (p 13) (p 0))
    unfold price cross
    field_simp [hu.ne']
    ring
  have faces := face_count C hn hh
  have count : (Finset.univ.erase cap).card=38 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_coe]; omega
  have upper := Finset.sum_le_sum (s:=Finset.univ.erase cap) (fun f _ => Classification.FaceBudget.face_bound hn f)
  change (∑ f∈Finset.univ.erase cap,area2 f)≤_ at upper
  rw [Finset.sum_const,count,nsmul_eq_mul] at upper
  have sum_all := Finset.sum_erase_add (Finset.univ : Finset (VoronoiFace d)) area2 (Finset.mem_univ cap)
  rw [caparea,←area_eq,←left,split_sum] at sum_all
  have mul := mul_lt_mul_of_pos_left greater (by positivity : 0<2*upperRadius^2)
  dsimp only [index] at mul
  nlinarith only [mul,sum_all,upper]

private theorem offsets : ∀ a b : Fin 15,a.val+2≤b.val → b.val≤a.val+13 →
    (a+2=b ∨ b+2=a) ∨
    (3≤(Minimality.OwnerChords15.chain a b).card ∧ 3≤(Minimality.OwnerChords15.chain a b)ᶜ.card) := by decide +kernel
private theorem endpoints : ∀ a : Fin 15,(a+2)+13=a ∧ (a+2)+0=a+2 := by decide +kernel

def Free (C : BoundaryCycle d) (h15 : C.count=15) : Prop :=
  ∀ (a b : Fin 15),a.val+2≤b.val → b.val≤a.val+13 → ∀ f : VoronoiFace d,
    ¬(C.owner (finCongr h15.symm a)∈f.val ∧ C.owner (finCongr h15.symm b)∈f.val)

theorem chordless (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (h15 : C.count=15) : Free C h15 := by
  intro a b hab hba f h
  have two (j : Fin 15) (h1 : C.owner (finCongr h15.symm j)∈f.val)
      (h2 : C.owner (finCongr h15.symm (j+2))∈f.val) : False := by
    apply no_two_step hn hs hp h15 (j+2) f
    · change C.owner (finCongr h15.symm ((j+2)+13))∈f.val
      rwa [(endpoints j).1]
    · change C.owner (finCongr h15.symm ((j+2)+0))∈f.val
      rwa [(endpoints j).2]
  rcases offsets a b hab hba with (e|e)|⟨ca,cb⟩
  · exact two a h.1 (e.symm ▸ h.2)
  · exact two b h.2 (e.symm ▸ h.1)
  · let e := finCongr h15.symm
    let g (j : Fin 15) := edgeTurn C (e j)
    have lim (j : Fin 15) : g j≤3/40 := by
      have bound := short hn (e j)
      change 2*Real.pi*g j≤46/100 at bound
      by_contra! bad
      nlinarith only [bound,mul_pos (show 0<2*Real.pi by positivity) (sub_pos.mpr bad),Real.pi_gt_three,
        Real.pi_gt_d2]
    have lower (s : Finset (Fin 15)) (hs : 3≤s.card) : 12/125<∑ j∈s,g j := by
      have hc : sᶜ.card≤12 := by rw [Finset.card_compl,Fintype.card_fin]; omega
      have upper := Finset.sum_le_sum (s:=sᶜ) (fun j _ => lim j)
      rw [Finset.sum_const,nsmul_eq_mul] at upper
      have tot := (Finset.sum_add_sum_compl s g).trans ((e.sum_comp (edgeTurn C)).trans
        (Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn (by norm_num [upperRadius,upperRadiusQ])))
      have h12 : (sᶜ.card:ℝ)≤12 := by exact_mod_cast hc
      linarith only [upper,tot,h12]
    have far := Minimality.OwnerChords15.far_of_separated_chains (k:=14) C hn h15 a b (by omega)
      (lower _ ca) (lower _ cb)
    have leg {v : Fin 28} (hv : v∈f.val) : sqDist (d v) f.witness≤upperRadius^2 := by
      rw [sqDist_swap]; exact cell_distance_le hn.covering (f.witness_mem hn.no_three_collinear _ hv)
    exact (not_lt_of_ge (Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (leg h.1) (leg h.2))) far

def cyc15 (a b : Fin 15) : Prop := b=a+1 ∨ a=b+1
instance (a b : Fin 15) : Decidable (cyc15 a b) := by unfold cyc15; infer_instance
private theorem sep15 : ∀ a b : Fin 15, a≠b →
    cyc15 a b ∨ (a.val+2≤b.val ∧ b.val≤a.val+13) ∨
      (b.val+2≤a.val ∧ a.val≤b.val+13) := by decide +kernel
private theorem noTri15 : ∀ a b c : Fin 15, cyc15 a b → cyc15 a c → cyc15 b c → False := by decide +kernel

theorem chord_step (hB : C.count=15) (hc : Free C hB)
    (f : VoronoiFace d) {a b : Fin 15} (hne : a≠b)
    (ha : C.owner (finCongr hB.symm a)∈f.val) (hb : C.owner (finCongr hB.symm b)∈f.val) : cyc15 a b := by
  rcases sep15 a b hne with h|h|h
  · exact h
  · exact (hc a b h.1 h.2 f ⟨ha,hb⟩).elim
  · exact (hc b a h.1 h.2 f ⟨hb,ha⟩).elim

theorem no_outer_triangle (hB : C.count=15) (hc : Free C hB) : IsEmpty (Classification.ActualCentral.OwnerFace d) := by
  refine ⟨?_⟩
  rintro ⟨f,hf⟩
  obtain ⟨x,y,z,hxy,hxz,hyz,hface⟩ := Finset.card_eq_three.mp f.card
  have ow {t : Fin 28} (ht : t∈f.val) : ∃ j : Fin 15, C.owner (finCongr hB.symm j)=t := by
    obtain ⟨j,hj⟩ := (C.owner_range _).mp (hf ht)
    exact ⟨(finCongr hB.symm).symm j,by simpa using hj⟩
  have mx : x∈f.val := by rw [hface]; simp
  have my : y∈f.val := by rw [hface]; simp
  have mz : z∈f.val := by rw [hface]; simp
  obtain ⟨a,rfl⟩ := ow mx
  obtain ⟨b,rfl⟩ := ow my
  obtain ⟨c,rfl⟩ := ow mz
  exact noTri15 a b c (chord_step hB hc f (fun h => hxy (h ▸ rfl)) mx my)
    (chord_step hB hc f (fun h => hxz (h ▸ rfl)) mx mz)
    (chord_step hB hc f (fun h => hyz (h ▸ rfl)) my mz)

end
end DiskCovering.N28.Lower.B15.OwnerChords
