module

public import DiskCovering.N28.Lower.Minimality.EarTrim16
public import DiskCovering.N28.Lower.Minimality.FiveStarFacePrices
public import DiskCovering.N28.Lower.Minimality.FiveStarPrices
public import DiskCovering.N28.Lower.Minimality.OwnerPrice16

@[expose] public section

/-! The cut at an original two-step chord combines the ordinary-edge
charge of the deep budget with the lower price used for the five-star. -/
namespace DiskCovering.N28.Lower.Minimality.EarPayment16
open Root (upperRadius upperRadiusQ)
open Geometry.Circle (sqDist_scale)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (PrivateWitnesses cell_distance_le unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N28.Lower.Minimality.EarCut16 DiskCovering.N28.Lower.Minimality.EarTrim16
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax (A scaled delta)
open DiskCovering.N28.Lower.Minimality.FiveStarSettlement (edgeSquare faceArea scaled_square scaled_cross face_from_side)
open scoped BigOperators Classical

noncomputable section

private def rate : ℝ := 35/100*(5304/100000)+65/100*(13562/100000)
private def rebate : ℝ := 35/100*(15218/100000)+65/100*(A-940936/1000000)
private def slope : ℝ := 35/100*(139286/10000)+65/100*(961601/100000)
private def offset : ℝ := 35/100*(281446/100000)+65/100*(1257/1000)
private def tax (z : ℝ) := rebate - rate*z

private theorem sqrt3_upper : A ≤ 129905/100000 := by
  have h : Real.sqrt 3 ≤ 173206/100000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold A
  linarith only [h]

private theorem no_tax {a b c w : Point} (ha : sqDist w a≤1) (hb : sqDist w b≤1) (hc : sqDist w c≤1) :
    DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea a b c ≤ A := by
  have h := Classification.FaceBudget.triangle_bound (r:=1)
    (by simpa using ha) (by simpa using hb) (by simpa using hc)
  unfold DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea A
  norm_num at h
  linarith only [h]

private theorem one_tax {a b c w : Point} (ha : sqDist w a≤1) (hb : sqDist w b≤1) (hc : sqDist w c≤1) :
    DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea a b c + tax (sqDist a b) ≤ A := by
  have s := (DiskCovering.N28.Lower.Minimality.FiveStar.face_prices ha hb hc).2
  have b := DiskCovering.N28.Lower.Minimality.OwnerBudget16.face_cap ha hb hc
  unfold DiskCovering.N28.Lower.Minimality.OwnerBudget16.capacity at b
  unfold tax rebate rate
  linarith only [s,b]

private theorem two_taxes {a b c w : Point} (ha : sqDist w a≤1) (hb : sqDist w b≤1) (hc : sqDist w c≤1) :
    DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea a b c+tax (sqDist a b)+tax (sqDist b c)≤A := by
  let s := sqDist a b + sqDist b c
  let area := DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea a b c
  have reformulate : area+tax (sqDist a b)+tax (sqDist b c)=area+2*rebate-rate*s := by
    dsimp [tax,s]; ring
  change area+tax (sqDist a b)+tax (sqDist b c)≤_
  rw [reformulate]
  unfold rebate rate
  by_cases hs : s≤5
  · have bound : area≤s/4 := DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.two_edge_area a b c
    linarith only [bound,sqrt3_upper,hs]
  by_cases ht : 5361/1000≤s
  · have bound : area≤A := no_tax ha hb hc
    linarith only [bound,sqrt3_upper,ht]
  have harea : area^2≤(s-2)/2 := DiskCovering.N28.Lower.Minimality.OwnerBudget16.two_edge_square_bound ha hc (by linarith only [hs] : 4≤s)
  have tangent : 2*(1296/1000:ℝ)*area ≤ (s-2)/2+(1296/1000)^2 := by
    nlinarith only [harea,sq_nonneg (area-1296/1000)]
  linarith only [tangent,sqrt3_upper,ht]

private theorem pays_faces {a b c w : Point} (ha : sqDist w a≤1) (hb : sqDist w b≤1) (hc : sqDist w c≤1)
    (X Y Z : Prop) [Decidable X] [Decidable Y] [Decidable Z] (hnot : ¬ (X ∧ Y ∧ Z)) :
    DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea a b c+(if X then tax (sqDist a b) else 0)+
      (if Y then tax (sqDist b c) else 0)+(if Z then tax (sqDist c a) else 0)≤A := by
  have two₁ := two_taxes ha hb hc
  have two₂ := two_taxes hb hc ha
  have two₃ := two_taxes hc ha hb
  have one₁ := one_tax ha hb hc
  have one₂ := one_tax hb hc ha
  have one₃ := one_tax hc ha hb
  rw [←DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.area_cycle a b c] at two₂ one₂
  rw [DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.area_cycle c a b] at two₃ one₃
  have no := no_tax ha hb hc
  by_cases hx : X <;> by_cases hy : Y <;> by_cases hz : Z <;>
    simp_all only [ite_true,ite_false,true_and,and_true,not_true_eq_false] <;> linarith

variable {d : Fin 27 → Point} {C : BoundaryCycle d} {r : ℝ}

private theorem scaled_rod (h : NormalizedCover d upperRadius) (f : VoronoiFace d)
    (i : Fin 27) (hi : i∈f.val) : sqDist (scaled upperRadius f.witness) (scaled upperRadius (d i))≤1 := by
  have hr : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hw := cell_distance_le h.covering (f.witness_mem h.no_three_collinear i hi)
  calc
    _ = upperRadius⁻¹^2*sqDist f.witness (d i) := sqDist_scale _ _ _
    _ ≤ upperRadius⁻¹^2*upperRadius^2 := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
    _ = 1 := by field_simp [hr.ne']

private theorem paid_le (h16 : C.count=16) (hn : NormalizedCover d upperRadius) (f : VoronoiFace d) :
    paid C tax f≤A := by
  let t := positiveTriangle f
  let p (i : Fin 27) := scaled upperRadius (d i)
  have ht := positiveTriangle_valid hn f
  have ha : t.a∈f.val := by rw [←positiveTriangle_vertices]; simp [t,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hb : t.b∈f.val := by rw [←positiveTriangle_vertices]; simp [t,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hc : t.c∈f.val := by rw [←positiveTriangle_vertices]; simp [t,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hab : (t.a,t.b)≠(t.b,t.c) := fun he => ht.1.1 (congrArg Prod.fst he)
  have hac : (t.a,t.b)≠(t.c,t.a) := fun he => ht.2.2.1 (congrArg Prod.fst he).symm
  have hbc : (t.b,t.c)≠(t.c,t.a) := fun he => ht.2.1.1 (congrArg Prod.fst he)
  let X := (t.a,t.b) ∈ Geometry.Radial.BoundaryFaceOrientation.outerEdges C
  let Y := (t.b,t.c) ∈ Geometry.Radial.BoundaryFaceOrientation.outerEdges C
  let Z := (t.c,t.a) ∈ Geometry.Radial.BoundaryFaceOrientation.outerEdges C
  have hpay := pays_faces (scaled_rod hn f _ ha) (scaled_rod hn f _ hb) (scaled_rod hn f _ hc)
    X Y Z (DiskCovering.N28.Lower.Minimality.OwnerBudget16.not_three h16 _ _ _)
  simp only [scaled_square] at hpay
  have area_eq : faceArea f=DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea (p t.a) (p t.b) (p t.c) := by
    unfold faceArea Geometry.UnitDiskVoronoi.VoronoiStarArea.area DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.faceArea
    change ((∑ e∈directedEdges t,cross (d e.1) (d e.2))/2)/upperRadius^2 = _
    simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
      hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton,p,scaled_cross]
    ring
  unfold paid
  rw [area_eq]
  change _ + (∑ e∈directedEdges t,DiskCovering.N28.Lower.Minimality.EarTrim16.edgeTax C tax e) ≤ _
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton]
  unfold DiskCovering.N28.Lower.Minimality.EarTrim16.edgeTax
  change _+(if X then _ else _)+_+_≤_ at hpay
  linarith only [hpay]

private theorem opposite_face (hn : NormalizedCover d upperRadius) (i : Fin C.count) (f : VoronoiFace d)
    (he : (C.owner i,C.owner (C.next (C.next i)))∈directedEdges (positiveTriangle f)) :
    chordSquare C i≤4 ∧ faceArea f+chordSquare C i/2≤1549/500 := by
  obtain ⟨k,ha,hb,hk,area_eq⟩ := face_from_side hn f he
  obtain ⟨x,y,hz,h4,hx,hy,harea⟩ := DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.one_edge_data
    (scaled_rod hn f _ ha) (scaled_rod hn f _ hb) (scaled_rod hn f _ hk)
  change 0≤chordSquare C i at hz
  change chordSquare C i≤4 at h4
  change x^2≤chordSquare C i at hx
  change y^2≤4*chordSquare C i-chordSquare C i^2 at hy
  exact ⟨h4,by
    rw [area_eq] at harea
    have ht₁ : 2*(196418/100000:ℝ)*x≤chordSquare C i+(196418/100000:ℝ)^2 := by
      nlinarith only [hx,sq_nonneg (x-196418/100000)]
    have ht₂ : 2*(74016/100000:ℝ)*y≤(4-2*(1929/500:ℝ))*chordSquare C i+
        (1929/500:ℝ)^2+(74016/100000:ℝ)^2 := by
      nlinarith only [hy,sq_nonneg (y-74016/100000),sq_nonneg (chordSquare C i-1929/500)]
    linarith only [ht₁,ht₂,hz,h4,harea]⟩

/-- A price on every ordinary original owner edge suffices to remove the
short chord. The long chord was excluded independently on the same cover. -/
private theorem exclude_of_price (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d r)
    (hp : PrivateWitnesses d r) (h16 : C.count=16)
    (price : ∀ i, slope*delta C i ≤ offset-rebate+edgeCost C tax i)
    (i : Fin C.count) (f : VoronoiFace d) (ha : C.owner i∈f.val)
    (hb : C.owner (C.next (C.next i))∈f.val) : False := by
  obtain ⟨ear,back,hne,ea,side⟩ := DiskCovering.N28.Lower.Minimality.OwnerChords16.cap_faces hn hs hp h16 i f ha hb
  obtain ⟨h4,opp⟩ := opposite_face hn i back side
  obtain ⟨angles,lower⟩ := cap_lower C hn i h4
  have upper := trimmed_budget C hn h16 i ear back hne ea side tax (paid_le h16 hn) opp
  let O := (Finset.univ.erase i).erase (C.next i)
  have hi : C.next i∈Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨C.next_ne_self (by omega) i,Finset.mem_univ _⟩
  have card : O.card=14 := by
    unfold O
    rw [Finset.card_erase_of_mem hi,Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ,Fintype.card_fin,h16]
  have turn_sum : (∑ j∈O,delta C j)=2*Real.pi-turn C i := by
    have e₁ := Finset.sum_erase_add (Finset.univ.erase i) (delta C) hi
    have e₂ := Finset.sum_erase_add Finset.univ (delta C) (Finset.mem_univ i)
    have hr : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
    have hw : ∑ j,Classification.OwnerJensen.edgeTurn C j=1 :=
      Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn hr
    have t : ∑ j,delta C j=2*Real.pi := by simp only [delta,←Finset.mul_sum,hw,mul_one]
    rw [t] at e₂
    change (∑ j∈O,delta C j)+_=_ at e₁
    unfold turn
    linarith only [e₁,e₂]
  have selected := Finset.sum_le_sum (s:=O) (fun j _ => price j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,turn_sum,card,
    Nat.cast_ofNat] at selected
  have impossible := scalar angles.1 angles.2
  change (∑ j∈O,edgeCost C tax j)+_+_≤_ at upper
  unfold slope offset rebate at selected
  linarith only [upper,lower,selected,impossible]

private theorem mixed_price (C : BoundaryCycle d) (hn : NormalizedCover d upperRadius) (i : Fin C.count) :
    slope*delta C i ≤ offset-rebate+edgeCost C tax i := by
  have h₁ := DiskCovering.N28.Lower.Minimality.FiveStar.price_row 1 C hn i
  have h₂ := DiskCovering.N28.Lower.Minimality.OwnerPrice16.price C hn i
  norm_num [FiveStar.Secant.row] at h₁
  rw [scaled_square] at h₁ h₂
  unfold slope offset DiskCovering.N28.Lower.Minimality.EarTrim16.edgeCost tax rate
  linarith only [h₁,h₂]

private theorem separated : ∀ a b : Fin 16, a≠b → b≠a+1 → a≠b+1 →
    (a.val+3≤b.val ∧ b.val≤a.val+13) ∨ (b.val+3≤a.val ∧ a.val≤b.val+13) ∨
      b=a+2 ∨ a=b+2 := by decide +kernel

/-- In a 27-site, sixteen-owner cover every original face containing
two different owner labels uses an original boundary edge. -/
theorem consecutive (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d r)
    (hp : PrivateWitnesses d r) (h16 : C.count=16) {a b : Fin C.count} (hne : a≠b)
    (f : VoronoiFace d) (ha : C.owner a∈f.val) (hb : C.owner b∈f.val) :
    b=C.next a ∨ a=C.next b := by
  by_contra! hh
  let E := finCongr h16.symm
  let u := E.symm a
  let v := E.symm b
  have eu : E u=a := E.apply_symm_apply a
  have ev : E v=b := E.apply_symm_apply b
  have next (k : Fin 16) : E (k+1)=C.next (E k) := by
    apply Fin.ext
    change (k.val+1)%16=(k.val+1)%C.count
    rw [h16]
  have two (k : Fin 16) : E (k+2)=C.next (C.next (E k)) := by
    rw [show k+2=(k+1)+1 by abel,next,next]
  have hv : v≠u+1 := fun eq => hh.1 (by rw [←ev,eq,next,eu])
  have hu : u≠v+1 := fun eq => hh.2 (by rw [←eu,eq,next,ev])
  have hae : C.owner (E u)∈f.val := eu ▸ ha
  have hbe : C.owner (E v)∈f.val := ev ▸ hb
  have noLong := DiskCovering.N28.Lower.Minimality.OwnerChords16.no_long (C:=C) hn h16
  rcases separated u v (fun eq => hne (by rw [←eu,←ev,eq])) hv hu with
    ⟨hl,hr⟩ | ⟨hl,hr⟩ | eq | eq
  · exact noLong _ _ hl hr f ⟨hae,hbe⟩
  · exact noLong _ _ hl hr f ⟨hbe,hae⟩
  · rw [eq,two] at hbe
    exact exclude_of_price hn hs hp h16 (mixed_price C hn) (E u) f hae hbe
  · rw [eq,two] at hae
    exact exclude_of_price hn hs hp h16 (mixed_price C hn) (E v) f hbe hae

private theorem triangle_free : ∀ a b c : Fin 16,
    (b=a+1 ∨ a=b+1) → (c=a+1 ∨ a=c+1) → (c=b+1 ∨ b=c+1) → False := by decide +kernel

/-- No original face is made of three of the sixteen actual owner labels. -/
theorem no_owner_face (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d r)
    (hp : PrivateWitnesses d r) (h16 : C.count=16) (f : VoronoiFace d)
    (hf : f.val ⊆ unitBoundaryCells d) : False := by
  obtain ⟨x,y,z,hxy,hxz,hyz,hface⟩ := Finset.card_eq_three.mp f.card
  have mx : x∈f.val := by rw [hface]; simp
  have my : y∈f.val := by rw [hface]; simp
  have mz : z∈f.val := by rw [hface]; simp
  obtain ⟨a,rfl⟩ := (C.owner_range x).mp (hf mx)
  obtain ⟨b,rfl⟩ := (C.owner_range y).mp (hf my)
  obtain ⟨c,rfl⟩ := (C.owner_range z).mp (hf mz)
  let e := finCongr h16
  have next (k : Fin C.count) : e (C.next k)=e k+1 := by
    apply Fin.ext
    change (k.val+1)%C.count=(k.val+1)%16
    exact congrArg (fun n => (k.val+1)%n) h16
  have near {u v : Fin C.count} (hh : v=C.next u ∨ u=C.next v) :
      e v=e u+1 ∨ e u=e v+1 := by
    rcases hh with hh | hh
    · rw [hh]; exact Or.inl (next _)
    · rw [hh]; exact Or.inr (next _)
  apply triangle_free (e a) (e b) (e c)
  · exact near (consecutive hn hs hp h16 (ne_of_apply_ne C.owner hxy) f mx my)
  · exact near (consecutive hn hs hp h16 (ne_of_apply_ne C.owner hxz) f mx mz)
  · exact near (consecutive hn hs hp h16 (ne_of_apply_ne C.owner hyz) f my mz)

end
end DiskCovering.N28.Lower.Minimality.EarPayment16
