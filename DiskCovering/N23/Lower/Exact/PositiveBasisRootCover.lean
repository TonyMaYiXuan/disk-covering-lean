module

public import DiskCovering.Exact.Root.PolynomialListCertificate
public import Mathlib.Tactic

@[expose] public section

/-!
Root completeness by exact positive-basis identities on the complement.
The checker covers the entire closed parent interval with consecutive
pieces. A piece is either retained as a possible-root interval, or its
polynomial has a checked strictly positive Bernstein representation after
an affine change of variable (possibly after negation).

No root-count oracle, numerical root approximation, or assertion that a
listed interval contains a root is needed: every real root is transported
into one of the retained intervals by `root_covered`.
-/

namespace DiskCovering.N23.Lower.Exact.PositiveBasisRootCover

open DiskCovering.Exact.Root.PolynomialListCertificate

abbrev Poly := List ℚ

noncomputable def eval : Poly → ℝ → ℝ
  | [], _ => 0
  | a::p, x => (a:ℝ)+x*eval p x

theorem eval_add (p q : Poly) (x : ℝ) : eval (add p q) x=eval p x+eval q x := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih =>
      cases q with
      | nil => simp [add,eval]
      | cons b q => simp [add,eval,ih]; ring

theorem eval_scale (a : ℚ) (p : Poly) (x : ℝ) :
    eval (scale a p) x=(a:ℝ)*eval p x := by
  induction p with
  | nil => simp [scale,eval]
  | cons b p ih => simp [scale,eval,ih]; ring

theorem eval_mul (p q : Poly) (x : ℝ) : eval (mul p q) x=eval p x*eval q x := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih => rw [mul,eval_add,eval_scale]; simp [eval,ih]; ring

theorem eval_denote (p : Poly) (x : ℝ) :
    eval p x=Polynomial.eval₂ (Rat.castHom ℝ) x (denote p) := by
  induction p with
  | nil => simp [eval,denote]
  | cons a p ih => simp [eval,denote,ih]

theorem coeffEq_eval {p q : Poly} (h : coeffEq p q=true) (x : ℝ) : eval p x=eval q x := by
  rw [eval_denote,eval_denote,coeffEq_sound h]

def power (p : Poly) : Nat → Poly
  | 0 => [1]
  | n+1 => mul p (power p n)

theorem eval_power (p : Poly) (n : Nat) (x : ℝ) : eval (power p n) x=(eval p x)^n := by
  induction n with
  | zero => simp [power,eval]
  | succ n ih => rw [power,eval_mul,ih,pow_succ]; ring

def affine (a d : ℚ) : Poly → Poly
  | [] => []
  | b::p => add [b] (mul [a,d] (affine a d p))

theorem eval_affine (a d : ℚ) (p : Poly) (x : ℝ) :
    eval (affine a d p) x=eval p ((a:ℝ)+(d:ℝ)*x) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
      rw [affine,eval_add,eval_mul,ih]
      simp only [eval, mul_zero, add_zero]
      ring

def basis (n i : Nat) : Poly := mul (power [0,1] i) (power [1,-1] (n-i))

theorem eval_basis (n i : Nat) (x : ℝ) : eval (basis n i) x=x^i*(1-x)^(n-i) := by
  rw [basis,eval_mul,eval_power,eval_power]
  simp [eval,sub_eq_add_neg]

def basisSum (n : Nat) : Nat → List ℚ → Poly
  | _, [] => []
  | k, b::bs => add (scale b (basis n k)) (basisSum n (k+1) bs)

theorem eval_basisSum_cons (n k : Nat) (b : ℚ) (bs : List ℚ) (x : ℝ) :
    eval (basisSum n k (b::bs)) x=
      (b:ℝ)*x^k*(1-x)^(n-k)+eval (basisSum n (k+1) bs) x := by
  rw [basisSum,eval_add,eval_scale,eval_basis]
  ring

theorem basisSum_nonneg (n k : Nat) (bs : List ℚ) {x : ℝ}
    (hb : ∀ b∈bs,0≤b) (hx : x∈Set.Icc (0:ℝ) 1) :
    0≤eval (basisSum n k bs) x := by
  induction bs generalizing k with
  | nil => simp [basisSum,eval]
  | cons b bs ih =>
      rw [eval_basisSum_cons]
      apply add_nonneg
      · have hbr : (0:ℝ)≤b := by exact_mod_cast hb b (by simp)
        exact mul_nonneg (mul_nonneg hbr (pow_nonneg hx.1 _))
          (pow_nonneg (sub_nonneg.mpr hx.2) _)
      · exact ih (k+1) (fun a ha => hb a (by simp [ha]))

theorem basisSum_pos_of_index (n k : Nat) (bs : List ℚ) {x : ℝ}
    (hb : ∀ b∈bs,0≤b) (hx : x∈Set.Icc (0:ℝ) 1)
    (i : Nat) (hi : i<bs.length)
    (hterm : 0<(bs.getD i 0:ℝ)*x^(k+i)*(1-x)^(n-(k+i))) :
    0<eval (basisSum n k bs) x := by
  induction bs generalizing k i with
  | nil => simp at hi
  | cons b bs ih =>
      rw [eval_basisSum_cons]
      cases i with
      | zero =>
          have hp : 0<(b:ℝ)*x^k*(1-x)^(n-k) := by simpa using hterm
          exact add_pos_of_pos_of_nonneg hp
            (basisSum_nonneg n (k+1) bs (fun a ha => hb a (by simp [ha])) hx)
      | succ i =>
          have hbr : (0:ℝ)≤b := by exact_mod_cast hb b (by simp)
          have hp : 0<eval (basisSum n (k+1) bs) x :=
            ih (k+1) (fun a ha => hb a (by simp [ha])) i (by simpa using hi)
              (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hterm)
          exact add_pos_of_nonneg_of_pos
            (mul_nonneg (mul_nonneg hbr (pow_nonneg hx.1 _))
              (pow_nonneg (sub_nonneg.mpr hx.2) _)) hp

theorem basisSum_positive (n : Nat) (bs : List ℚ)
    (hlen : bs.length=n+1) (hb : ∀ b∈bs,0<b) {x : ℝ}
    (hx : x∈Set.Icc (0:ℝ) 1) : 0<eval (basisSum n 0 bs) x := by
  have hn : ∀ b∈bs,0≤b := fun b hb' => (hb b hb').le
  have getmem (ls : List ℚ) (i : Nat) (hi : i<ls.length) : ls.getD i 0∈ls := by
    induction ls generalizing i with
    | nil => simp at hi
    | cons a ls ih =>
        cases i with
        | zero => simp
        | succ i =>
            have hm := ih i (by simpa using hi)
            simpa using List.mem_cons_of_mem a hm
  have getpos (i : Nat) (hi : i<bs.length) : (0:ℝ)<bs.getD i 0 := by
    exact_mod_cast hb _ (getmem bs i hi)
  by_cases hx1 : x=1
  · apply basisSum_pos_of_index n 0 bs hn hx n (by omega)
    simpa [hx1] using getpos n (by omega)
  · apply basisSum_pos_of_index n 0 bs hn hx 0 (by omega)
    have hp : 0<1-x := by linarith [lt_of_le_of_ne hx.2 hx1]
    simpa using mul_pos (getpos 0 (by omega)) (pow_pos hp n)

/-- Bernstein coefficients are computed, not trusted data. The checker
also recomputes the complete coefficient identity independently. -/
def bernstein (n : Nat) (p : Poly) : List ℚ :=
  (List.range (n+1)).map (fun i =>
    ((List.range (i+1)).map (fun k =>
      p.getD k 0*(Nat.choose i k:ℚ)/(Nat.choose n k:ℚ))).sum*(Nat.choose n i:ℚ))

def positiveCheck (p : Poly) (lo hi : ℚ) : Bool :=
  let n := p.length-1
  let q := affine lo (hi-lo) p
  let bs := bernstein n q
  decide (lo<hi ∧ bs.length=n+1 ∧ ∀ b∈bs,0<b) && coeffEq q (basisSum n 0 bs)

theorem positiveCheck_sound {p : Poly} {lo hi : ℚ}
    (hc : positiveCheck p lo hi=true) {x : ℝ} (hx : x∈Set.Icc (lo:ℝ) hi) :
    0<eval p x := by
  have hp := Bool.and_eq_true_iff.mp hc
  obtain ⟨hlt,hlen,hb⟩ := of_decide_eq_true hp.1
  have hd : (0:ℝ)<(hi:ℝ)-lo := by exact_mod_cast sub_pos.mpr hlt
  let z := (x-(lo:ℝ))/((hi:ℝ)-lo)
  have hz : z∈Set.Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hx.1) hd.le
    · exact (div_le_one hd).mpr (by linarith [hx.2])
  have he : (lo:ℝ)+((hi-lo:ℚ):ℝ)*z=x := by
    dsimp [z]
    push_cast
    field_simp [hd.ne']
    ring
  have hvalue := coeffEq_eval hp.2 z
  rw [eval_affine,he] at hvalue
  rw [hvalue]
  exact basisSum_positive _ _ hlen hb hz

def nonzeroCheck (p : Poly) (lo hi : ℚ) : Bool :=
  positiveCheck p lo hi || positiveCheck (scale (-1) p) lo hi

theorem nonzeroCheck_sound {p : Poly} {lo hi : ℚ}
    (hc : nonzeroCheck p lo hi=true) {x : ℝ} (hx : x∈Set.Icc (lo:ℝ) hi) :
    eval p x≠0 := by
  rcases Bool.or_eq_true_iff.mp hc with hp | hn
  · exact (positiveCheck_sound hp hx).ne'
  · have hh := positiveCheck_sound hn hx
    rw [eval_scale] at hh
    norm_num at hh
    linarith

structure Segment where
  lo : ℚ
  hi : ℚ
  retain : Bool
  deriving Repr, Inhabited, DecidableEq

def checkFrom (p : Poly) (finish : ℚ) : ℚ → List Segment → Bool
  | cursor, [] => decide (cursor=finish)
  | cursor, s::ss =>
      (decide (s.lo=cursor ∧ s.lo≤s.hi) &&
        (s.retain || nonzeroCheck p s.lo s.hi)) && checkFrom p finish s.hi ss

def Covered (segments : List Segment) (x : ℝ) : Prop :=
  ∃ s∈segments,s.retain=true ∧ x∈Set.Icc (s.lo:ℝ) s.hi

theorem root_covered {p : Poly} {start finish : ℚ} {segments : List Segment}
    (hc : checkFrom p finish start segments=true) {x : ℝ}
    (hx : x∈Set.Icc (start:ℝ) finish) (hz : eval p x=0)
    (hnonempty : segments≠[]) : Covered segments x := by
  induction segments generalizing start with
  | nil => exact False.elim (hnonempty rfl)
  | cons s ss ih =>
      have hh := Bool.and_eq_true_iff.mp hc
      have hs := Bool.and_eq_true_iff.mp hh.1
      obtain ⟨hstart,horder⟩ := of_decide_eq_true hs.1
      by_cases hxin : x≤(s.hi:ℝ)
      · have hxseg : x∈Set.Icc (s.lo:ℝ) s.hi := by simpa [hstart] using And.intro hx.1 hxin
        have hret : s.retain=true := by
          rcases Bool.or_eq_true_iff.mp hs.2 with h | h
          · exact h
          · exact False.elim ((nonzeroCheck_sound h hxseg) hz)
        exact ⟨s,by simp,hret,hxseg⟩
      · have hss : ss≠[] := by
          intro hempty
          have he : s.hi=finish := by simpa [checkFrom,hempty] using hh.2
          exact hxin (by simpa [he] using hx.2)
        obtain ⟨t,ht,hret,hxt⟩ := ih hh.2 ⟨(lt_of_not_ge hxin).le,hx.2⟩ hss
        exact ⟨t,by simp [ht],hret,hxt⟩


end DiskCovering.N23.Lower.Exact.PositiveBasisRootCover
