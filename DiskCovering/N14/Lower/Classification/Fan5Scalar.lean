module

public import DiskCovering.N14.Lower.Classification.CapacityScalar
public import DiskCovering.N14.Lower.Classification.Fan5Input

@[expose] public section

/-! Whole-domain scalar part of the actual three-witness long-fan proof.
The direction and edge-length maximizations use the same square exchange
lemma.  All statements include zero square-root slack.  D is compared
only on its real geometric domain; H1 is never substituted into D. -/
namespace DiskCovering.N14.Lower.Classification.Fan5Scalar
open DiskCovering.N14.Lower.Classification.CapacityScalar
noncomputable section

def H0 : ℝ := 2309/5000
def Hs : ℝ := 467/1000
def H1 : ℝ := 293/625
def S (H : ℝ) : ℝ := Real.sin (Real.pi*H)
def C (H : ℝ) : ℝ := Real.cos (Real.pi*H)
def K (H : ℝ) : ℝ := Real.sqrt (4*radiusMajorant^2-(S H-radiusMajorant)^2)
def D (H : ℝ) : ℝ := Real.sqrt 3*radiusMajorant-C H+K H
def Domain (H : ℝ) : Prop := H0 ≤ H ∧ H ≤ H1 ∧ S H ≤ 3*radiusMajorant

theorem nonneg_square_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra hn
  have hlt := lt_of_not_ge hn
  have hp := mul_pos (sub_pos.mpr hlt) (show 0<a+b by linarith)
  nlinarith only [h,hp]

theorem nonneg_square_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2=b^2) : a=b :=
  le_antisymm (nonneg_square_le ha hb h.le) (nonneg_square_le hb ha h.symm.le)

/-- Moving squared length from a larger root to a smaller root cannot
decrease the sum.  No reciprocal root or positive-slack assumption occurs. -/
theorem square_exchange {A B C D : ℝ}
    (hB : 0 ≤ B) (hDB : B ≤ D) (hCD : D ≤ C) (_hAC : C ≤ A)
    (hexchange : A^2-C^2 ≤ D^2-B^2) : A+B ≤ C+D := by
  by_contra hn
  have hn' : C+D < A+B := lt_of_not_ge hn
  have hfactor : 0 < A+C := by linarith
  have hpos := mul_pos (show 0 < (A-C)-(D-B) by linarith) hfactor
  have hnonneg := mul_nonneg (sub_nonneg.mpr hDB)
    (show 0 ≤ A+C-D-B by linarith)
  nlinarith only [hexchange,hpos,hnonneg]

theorem sin_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    S a ≤ S b := by
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · have hp := mul_nonneg Real.pi_pos.le ha
    linarith [Real.pi_pos]
  · have hp := mul_le_mul_of_nonneg_left hb Real.pi_pos.le
    nlinarith only [hp]
  · exact mul_le_mul_of_nonneg_left hab Real.pi_pos.le

theorem cos_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    C b ≤ C a := by
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · exact mul_nonneg Real.pi_pos.le ha
  · have hp := mul_le_mul_of_nonneg_left hb Real.pi_pos.le
    nlinarith only [hp,Real.pi_pos]
  · exact mul_le_mul_of_nonneg_left hab Real.pi_pos.le

theorem unit (H : ℝ) : C H^2+S H^2=1 := by
  dsimp only [C,S]
  nlinarith only [Real.sin_sq_add_cos_sq (Real.pi*H)]

theorem domain_enclosures {H : ℝ} (hH : Domain H) :
    (DiskCovering.N14.Lower.Classification.Fan5Input.sinLo 0 : ℝ) ≤ S H ∧
    99/100 < S H ∧ S H ≤ 1 ∧
    19/200 < C H ∧ C H < 1/8 := by
  rcases of_decide_eq_true DiskCovering.N14.Lower.Classification.Fan5Input.check_true with
    ⟨htrig,hroots,hthree,hleft,hopp,hs0,hc0,hc1,hK,hD0,hDs,ht0,hts⟩
  have ht0' := DiskCovering.N14.Lower.Classification.Fan5Input.trig 0
  have ht1' := DiskCovering.N14.Lower.Classification.Fan5Input.trig 2
  have e0 : (DiskCovering.N14.Lower.Classification.Fan5Input.angle 0 : ℝ)=H0 := by norm_num [DiskCovering.N14.Lower.Classification.Fan5Input.angle,H0]
  have e1 : (DiskCovering.N14.Lower.Classification.Fan5Input.angle 2 : ℝ)=H1 := by
    norm_num [DiskCovering.N14.Lower.Classification.Fan5Input.angle,H1,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  rw [e0] at ht0'
  rw [e1] at ht1'
  have hH0 : 0 ≤ H := (show 0 ≤ H0 by norm_num [H0]).trans hH.1
  have hHhalf : H ≤ 1/2 := hH.2.1.trans (by norm_num [H1])
  have hs := sin_mono (show 0 ≤ H0 by norm_num [H0]) hH.1 hHhalf
  have hc0' := cos_antitone (show 0 ≤ H0 by norm_num [H0]) hH.1 hHhalf
  have hc1' := cos_antitone hH0 hH.2.1 (show H1 ≤ 1/2 by norm_num [H1])
  have hs0R : (99/100 : ℝ) < (DiskCovering.N14.Lower.Classification.Fan5Input.sinLo 0 : ℝ) := by
    convert! (Rat.cast_lt (K:=ℝ)).mpr hs0 using 1; norm_num
  have hc0R : (DiskCovering.N14.Lower.Classification.Fan5Input.cosHi 0 : ℝ) < (1/8 : ℝ) := by
    convert! (Rat.cast_lt (K:=ℝ)).mpr hc0 using 1; norm_num
  have hc1R : (19/200 : ℝ) < (DiskCovering.N14.Lower.Classification.Fan5Input.cosLo 2 : ℝ) := by
    convert! (Rat.cast_lt (K:=ℝ)).mpr hc1 using 1; norm_num
  exact ⟨ht0'.1.trans hs,hs0R.trans_le (ht0'.1.trans hs),Real.sin_le_one _,
    hc1R.trans_le (ht1'.2.2.1.trans hc1'),(hc0'.trans ht0'.2.2.2).trans_lt hc0R⟩

theorem K_sq {H : ℝ} (hH : Domain H) :
    K H^2=4*radiusMajorant^2-(S H-radiusMajorant)^2 := by
  have hs := domain_enclosures hH
  have hl : 0 ≤ S H-radiusMajorant := by linarith [hs.2.1,radiusMajorant_lt_one_third]
  have hu : S H-radiusMajorant ≤ 2*radiusMajorant := by linarith [hH.2.2]
  have hsq := pow_le_pow_left₀ hl hu 2
  exact Real.sq_sqrt (by nlinarith only [hsq])

theorem K_nonneg (H : ℝ) : 0 ≤ K H := Real.sqrt_nonneg _

theorem K_lt {H : ℝ} (hH : Domain H) : K H < 3/50 := by
  rcases of_decide_eq_true DiskCovering.N14.Lower.Classification.Fan5Input.check_true with
    ⟨htrig,hroots,hthree,hleft,hopp,hs0,hc0,hc1,hK,hD0,hDs,ht0,hts⟩
  have he := domain_enclosures hH
  have hl := hleft (0 : Fin 2)
  have hpos : 0 < (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper 1 : ℝ) := by exact_mod_cast hroots 1
  have hbase : radiusMajorant < (DiskCovering.N14.Lower.Classification.Fan5Input.sinLo 0 : ℝ) := by
    convert! (Rat.cast_lt (K:=ℝ)).mpr hl.1 using 1
  have hupper : 4*radiusMajorant^2-((DiskCovering.N14.Lower.Classification.Fan5Input.sinLo 0 : ℝ)-radiusMajorant)^2 ≤
      (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper 1 : ℝ)^2 := by
    convert! (Rat.cast_le (K:=ℝ)).mpr hl.2.2 using 1 <;>
      norm_num only [radiusMajorant,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat] <;> rfl
  have hsquare := pow_le_pow_left₀ (sub_pos.mpr hbase).le
    (sub_le_sub_right he.1 radiusMajorant) 2
  have hle : K H ≤ (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper 1 : ℝ) :=
    nonneg_square_le (K_nonneg H) hpos.le (by nlinarith only [K_sq hH,hsquare,hupper])
  apply hle.trans_lt
  convert! (Rat.cast_lt (K:=ℝ)).mpr hK using 1; norm_num

/-- The monotonicity comparison stays inside the real geometric domain.
It is obtained by eliminating a common sine difference from two squared
identities, so simultaneous or individual zero-root endpoints are valid. -/
theorem D_antitone {a b : ℝ} (ha : Domain a) (hb : Domain b) (hab : a ≤ b) :
    D b ≤ D a := by
  have ea := domain_enclosures ha
  have eb := domain_enclosures hb
  have ha0 : 0 ≤ a := (show 0 ≤ H0 by norm_num [H0]).trans ha.1
  have hbhalf : b ≤ 1/2 := hb.2.1.trans (by norm_num [H1])
  have hs := sin_mono ha0 hab hbhalf
  have hc := cos_antitone ha0 hab hbhalf
  have hsa : 0 ≤ S a-radiusMajorant := by linarith [ea.2.1,radiusMajorant_lt_one_third]
  have hsquare := pow_le_pow_left₀ hsa (sub_le_sub_right hs radiusMajorant) 2
  have hk : K b ≤ K a := nonneg_square_le (K_nonneg b) (K_nonneg a)
    (by nlinarith only [K_sq ha,K_sq hb,hsquare])
  have hcosdiff : (C a-C b)*(C a+C b)=(S b-S a)*(S a+S b) := by
    nlinarith only [unit a,unit b]
  have hkdiff : (K a-K b)*(K a+K b)=
      (S b-S a)*(S a+S b-2*radiusMajorant) := by
    nlinarith only [K_sq ha,K_sq hb]
  let P := (C a+C b)*(S a+S b-2*radiusMajorant)
  let Q := (K a+K b)*(S a+S b)
  have hS : 99/50 < S a+S b := by linarith [ea.2.1,eb.2.1]
  have hC : 19/100 < C a+C b := by linarith [ea.2.2.2.1,eb.2.2.2.1]
  have hK : K a+K b < 3/25 := by linarith [K_lt ha,K_lt hb]
  have hS0 : 0 ≤ S a+S b := by linarith
  have hSU : 0 < S a+S b-2*radiusMajorant := by
    linarith [radiusMajorant_lt_one_third]
  have hP : 0 < P := mul_pos (by linarith) hSU
  have hQP : Q ≤ P := by
    have h1 := mul_le_mul_of_nonneg_right hK.le hS0
    have h2 := mul_le_mul_of_nonneg_right hC.le hSU.le
    have h3 : (3/25)*(S a+S b) ≤
        (19/100)*(S a+S b-2*radiusMajorant) := by
      linarith [radiusMajorant_lt_one_third]
    dsimp [P,Q]
    linarith
  have hid : (C a-C b)*P=(K a-K b)*Q := by
    dsimp [P,Q]
    linear_combination (S a+S b-2*radiusMajorant)*hcosdiff-
      (S a+S b)*hkdiff
  have hprod := mul_le_mul_of_nonneg_left hQP (sub_nonneg.mpr hk)
  rw [← hid] at hprod
  have hdiff := (mul_le_mul_iff_left₀ hP).mp hprod
  dsimp [D]
  linarith

theorem fixed_left_domain (j : Fin 2) : Domain (DiskCovering.N14.Lower.Classification.Fan5Input.angle ⟨j.val,by omega⟩ : ℝ) := by
  rcases of_decide_eq_true DiskCovering.N14.Lower.Classification.Fan5Input.check_true with
    ⟨htrig,hroots,hthree,hleft,hopp,hs0,hc0,hc1,hK,hD0,hDs,ht0,hts⟩
  refine ⟨?_,?_,?_⟩
  · fin_cases j <;> norm_num [H0,DiskCovering.N14.Lower.Classification.Fan5Input.angle]
  · fin_cases j <;> norm_num [H1,DiskCovering.N14.Lower.Classification.Fan5Input.angle]
  · exact (DiskCovering.N14.Lower.Classification.Fan5Input.trig _).2.1.trans
      (show (DiskCovering.N14.Lower.Classification.Fan5Input.sinHi ⟨j.val,by omega⟩ : ℝ) ≤ 3*radiusMajorant by
        convert! (Rat.cast_le (K:=ℝ)).mpr (hleft j).2.1.le using 1;
          norm_num only [radiusMajorant,Rat.cast_mul,Rat.cast_ofNat])

theorem fixed_D_upper (j : Fin 2) :
    D (DiskCovering.N14.Lower.Classification.Fan5Input.angle ⟨j.val,by omega⟩ : ℝ) < (![64/125,499/1000] j : ℝ) := by
  rcases of_decide_eq_true DiskCovering.N14.Lower.Classification.Fan5Input.check_true with
    ⟨htrig,hroots,hthree,hleft,hopp,hs0,hc0,hc1,hK,hD0,hDs,ht0,hts⟩
  let h : ℝ := DiskCovering.N14.Lower.Classification.Fan5Input.angle ⟨j.val,by omega⟩
  have hdomain := fixed_left_domain j
  have ht := DiskCovering.N14.Lower.Classification.Fan5Input.trig ⟨j.val,by omega⟩
  have hs0 : radiusMajorant < (DiskCovering.N14.Lower.Classification.Fan5Input.sinLo ⟨j.val,by omega⟩ : ℝ) := by
    convert! (Rat.cast_lt (K:=ℝ)).mpr (hleft j).1 using 1
  have hsquare := pow_le_pow_left₀ (sub_pos.mpr hs0).le
    (sub_le_sub_right ht.1 radiusMajorant) 2
  change ((DiskCovering.N14.Lower.Classification.Fan5Input.sinLo ⟨j.val,by omega⟩ : ℝ)-radiusMajorant)^2 ≤
    (S h-radiusMajorant)^2 at hsquare
  have hKs := K_sq hdomain
  change K h^2=4*radiusMajorant^2-(S h-radiusMajorant)^2 at hKs
  have hrpos : 0 ≤ (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper ⟨j.val+1,by omega⟩ : ℝ) := by
    exact_mod_cast (hroots ⟨j.val+1,by omega⟩).le
  have hnum : 4*radiusMajorant^2-((DiskCovering.N14.Lower.Classification.Fan5Input.sinLo ⟨j.val,by omega⟩ : ℝ)-radiusMajorant)^2 ≤
      (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper ⟨j.val+1,by omega⟩ : ℝ)^2 := by
    convert! (Rat.cast_le (K:=ℝ)).mpr (hleft j).2.2 using 1 <;>
      norm_num only [radiusMajorant,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat]
  have hroot : K h ≤ (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper ⟨j.val+1,by omega⟩ : ℝ) :=
    nonneg_square_le (K_nonneg h) hrpos (by nlinarith only [hKs,hsquare,hnum])
  have hthreeR : (3 : ℝ) ≤ (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper 0 : ℝ)^2 := by exact_mod_cast hthree
  have hr3 : Real.sqrt 3 ≤ (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper 0 : ℝ) :=
    nonneg_square_le (Real.sqrt_nonneg _) (by exact_mod_cast (hroots 0).le)
      (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; exact hthreeR)
  have hmul := mul_le_mul_of_nonneg_right hr3 radiusMajorant_pos.le
  have hnumber : (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper 0 : ℝ)*radiusMajorant-
      (DiskCovering.N14.Lower.Classification.Fan5Input.cosLo ⟨j.val,by omega⟩ : ℝ)+
      (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper ⟨j.val+1,by omega⟩ : ℝ) < (![64/125,499/1000] j : ℝ) := by
    fin_cases j
    · change _ < (64/125 : ℝ)
      convert! (Rat.cast_lt (K:=ℝ)).mpr hD0 using 1 <;>
        norm_num only [radiusMajorant,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]; rfl
    · change _ < (499/1000 : ℝ)
      convert! (Rat.cast_lt (K:=ℝ)).mpr hDs using 1 <;>
        norm_num only [radiusMajorant,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]; rfl
  dsimp [D]
  change Real.sqrt 3*radiusMajorant-C h+K h < _
  have hc : (DiskCovering.N14.Lower.Classification.Fan5Input.cosLo ⟨j.val,by omega⟩ : ℝ) ≤ C h := ht.2.2.1
  linarith

theorem fixed_opposite_physical (j : Fin 2) :
    Physical radiusMajorant (DiskCovering.N14.Lower.Classification.Fan5Input.angle ⟨j.val+3,by omega⟩ : ℝ) := by
  rcases of_decide_eq_true DiskCovering.N14.Lower.Classification.Fan5Input.check_true with
    ⟨htrig,hroots,hthree,hleft,hopp,hs0,hc0,hc1,hK,hD0,hDs,ht0,hts⟩
  let i : Fin 5 := ⟨j.val+3,by omega⟩
  have hi0 : 0 < (DiskCovering.N14.Lower.Classification.Fan5Input.angle i : ℝ) := by
    convert! (Rat.cast_lt (K:=ℝ)).mpr (hopp j).1 using 1; norm_num
  have hi1 : (DiskCovering.N14.Lower.Classification.Fan5Input.angle i : ℝ) ≤ 1/2 := by
    convert! (Rat.cast_le (K:=ℝ)).mpr (htrig i).2.1 using 1; norm_num
  have hsin : Real.sin (Real.pi*(DiskCovering.N14.Lower.Classification.Fan5Input.angle i : ℝ)) ≤ radiusMajorant :=
    (DiskCovering.N14.Lower.Classification.Fan5Input.trig i).2.1.trans (by
      convert! (Rat.cast_le (K:=ℝ)).mpr (hopp j).2.2.1.le using 1)
  have harc := Real.arcsin_le_arcsin hsin
  rw [Real.arcsin_sin (by
      have hp := mul_pos Real.pi_pos hi0
      linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi*(DiskCovering.N14.Lower.Classification.Fan5Input.angle i : ℝ))
    (by have h := mul_le_mul_of_nonneg_left hi1 Real.pi_pos.le; nlinarith only [h])] at harc
  refine ⟨hi0.le,(le_div_iff₀ Real.pi_pos).2 ?_⟩
  nlinarith only [harc]

theorem fixed_t_lower (j : Fin 2) :
    (![129/250,503/1000] j : ℝ) <
      t radiusMajorant (DiskCovering.N14.Lower.Classification.Fan5Input.angle ⟨j.val+3,by omega⟩ : ℝ)-radiusMajorant := by
  rcases of_decide_eq_true DiskCovering.N14.Lower.Classification.Fan5Input.check_true with
    ⟨htrig,hroots,hthree,hleft,hopp,hs0,hc0,hc1,hK,hD0,hDs,ht0,hts⟩
  let i : Fin 5 := ⟨j.val+3,by omega⟩
  let a : ℝ := DiskCovering.N14.Lower.Classification.Fan5Input.angle i
  have ha := fixed_opposite_physical j
  obtain ⟨hx0,hx1,hs0',hs1',hc0'⟩ := physical_data radiusMajorant_pos
    (by linarith [radiusMajorant_lt_one_third]) ha
  have ht := DiskCovering.N14.Lower.Classification.Fan5Input.trig i
  have hsin0 : 0 ≤ (DiskCovering.N14.Lower.Classification.Fan5Input.sinLo i : ℝ) := by exact_mod_cast (hopp j).2.1
  have hsquare := pow_le_pow_left₀ hsin0 ht.1 2
  have hnum : radiusMajorant^2-(DiskCovering.N14.Lower.Classification.Fan5Input.sinLo i : ℝ)^2 ≤
      (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper i : ℝ)^2 := by
    dsimp only [radiusMajorant]
    exact_mod_cast (hopp j).2.2.2
  have hr0 : 0 ≤ radiusMajorant^2-Real.sin (Real.pi*a)^2 := by
    have h := pow_le_pow_left₀ hs0' hs1' 2
    linarith
  have hroot : Real.sqrt (radiusMajorant^2-Real.sin (Real.pi*a)^2) ≤
      (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper i : ℝ) := nonneg_square_le (Real.sqrt_nonneg _)
    (by exact_mod_cast (hroots i).le) (by
      rw [Real.sq_sqrt hr0]
      nlinarith only [hsquare,hnum])
  have hnumber : (![129/250,503/1000] j : ℝ) <
      (DiskCovering.N14.Lower.Classification.Fan5Input.cosLo i : ℝ)-(DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper i : ℝ)-radiusMajorant := by
    fin_cases j
    · change (129/250 : ℝ) < (DiskCovering.N14.Lower.Classification.Fan5Input.cosLo 3 : ℝ)-
        (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper 3 : ℝ)-(radiusMajorantRat : ℝ)
      have h := (Rat.cast_lt (K := ℝ)).mpr ht0
      simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub] using h
    · change (503/1000 : ℝ) < (DiskCovering.N14.Lower.Classification.Fan5Input.cosLo 4 : ℝ)-
        (DiskCovering.N14.Lower.Classification.Fan5Input.rootUpper 4 : ℝ)-(radiusMajorantRat : ℝ)
      have h := (Rat.cast_lt (K := ℝ)).mpr hts
      simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub] using h
  dsimp [t]
  have hc : (DiskCovering.N14.Lower.Classification.Fan5Input.cosLo i : ℝ) ≤ Real.cos (Real.pi*a) := ht.2.2.1
  linarith

/-- The original two wide intervals have a strict 1/250 separation.
The opposite arc is the real responsibility arc, not a free scalar field. -/
theorem excludes {H a r : ℝ} (hH : Domain H) (ha : Physical radiusMajorant a)
    (hbudget : 1-H-4*responsibilityCap ≤ a)
    (hupper : r ≤ D H) (hlower : t radiusMajorant a-radiusMajorant ≤ r) : False := by
  by_cases hs : H ≤ Hs
  · have hleft : D H ≤ D H0 := D_antitone
      (by simpa [DiskCovering.N14.Lower.Classification.Fan5Input.angle,H0] using fixed_left_domain 0) hH hH.1
    have hcap : D H0 < (64/125 : ℝ) := by
      simpa [DiskCovering.N14.Lower.Classification.Fan5Input.angle,H0] using fixed_D_upper 0
    have haphys := fixed_opposite_physical 0
    have hmono := t_mono radiusMajorant_pos
      (by linarith [radiusMajorant_lt_one_third]) haphys ha
      (show (DiskCovering.N14.Lower.Classification.Fan5Input.angle 3 : ℝ) ≤ a by
        norm_num [DiskCovering.N14.Lower.Classification.Fan5Input.angle, Matrix.cons_val_three,
          responsibilityCapRat, Hs] at hs ⊢
        norm_num [responsibilityCap,responsibilityCapRat] at hbudget
        linarith)
    have hfloor := fixed_t_lower 0
    change t radiusMajorant (DiskCovering.N14.Lower.Classification.Fan5Input.angle 3 : ℝ)≤t radiusMajorant a at hmono
    change (129/250 : ℝ) < t radiusMajorant (DiskCovering.N14.Lower.Classification.Fan5Input.angle 3 : ℝ)-radiusMajorant at hfloor
    linarith
  · have hs' : Hs ≤ H := (lt_of_not_ge hs).le
    have hleft : D H ≤ D Hs := D_antitone
      (by simpa [DiskCovering.N14.Lower.Classification.Fan5Input.angle,Hs] using fixed_left_domain 1) hH hs'
    have hcap : D Hs < (499/1000 : ℝ) := by
      simpa [DiskCovering.N14.Lower.Classification.Fan5Input.angle,Hs] using fixed_D_upper 1
    have haphys := fixed_opposite_physical 1
    have hmono := t_mono radiusMajorant_pos
      (by linarith [radiusMajorant_lt_one_third]) haphys ha
      (show (DiskCovering.N14.Lower.Classification.Fan5Input.angle 4 : ℝ) ≤ a by
        norm_num [DiskCovering.N14.Lower.Classification.Fan5Input.angle, Matrix.cons_val_four,responsibilityCapRat] at ⊢
        have hH1 := hH.2.1
        norm_num [H1] at hH1
        norm_num [responsibilityCap,responsibilityCapRat] at hbudget
        linarith)
    have hfloor := fixed_t_lower 1
    change t radiusMajorant (DiskCovering.N14.Lower.Classification.Fan5Input.angle 4 : ℝ)≤t radiusMajorant a at hmono
    change (503/1000 : ℝ) < t radiusMajorant (DiskCovering.N14.Lower.Classification.Fan5Input.angle 4 : ℝ)-radiusMajorant at hfloor
    linarith

end
end DiskCovering.N14.Lower.Classification.Fan5Scalar
