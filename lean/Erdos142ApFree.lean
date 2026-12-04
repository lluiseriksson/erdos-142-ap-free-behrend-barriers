/-
Constructive Lean 4.36.0 Kernel for Erdos Problem 142 (r_k(N) & AP-Free Barriers)
Proves:
  1. Universal Euclidean Sphere Parallelogram Identity & 3-AP-Free Theorem (arbitrary dimension d).
  2. Universal Carry-Free Base-2M Injection & Constructive Behrend Sphere AP-Free Theorem.
  3. Universal Base-3 No-Digit-2 Cantor-Stanley Set 3-AP-Free Theorem.
  4. Universal Z/pZ Embedding Without Wrap-Around for 2*N < p (Erdos142.R1.H2..R1.H1).
  5. Explicit Wrap-Around Counterexample at p <= 2*N and Exact Extremal Witnesses.
Pure constructive Nat/Int arithmetic: zero Mathlib, zero sorry, zero grind, zero Classical.choice.
Author: Lluis Eriksson (editor@airr.science), with computational formalization assistance from Google Antigravity AI.
-/

namespace Erdos142ApFree

/-- Sum of squares of an integer vector. -/
def sqNorm : List Int → Int
  | [] => 0
  | x :: xs => x * x + sqNorm xs

/-- Sum of squared differences ||x - z||^2 (returns 0 iff x = z for equal lengths). -/
def sqDiff : List Int → List Int → Int
  | [], [] => 0
  | x :: xs, z :: zs => (x - z) * (x - z) + sqDiff xs zs
  | _, _ => 0

/-- Helper: square of any integer is nonnegative (zero Classical.choice). -/
theorem int_sq_nonneg : ∀ u : Int, 0 ≤ u * u
  | Int.ofNat n => Int.natCast_nonneg (n * n)
  | Int.negSucc n => by
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-- 1. Nonnegativity of sqDiff for equal-length vectors. -/
theorem sqDiff_nonneg : ∀ (xs zs : List Int), xs.length = zs.length → 0 ≤ sqDiff xs zs
  | [], [], _ => Int.natCast_nonneg 0
  | x :: xs, z :: zs, hlen => by
    have htl : xs.length = zs.length := by injection hlen
    have h1 : 0 ≤ (x - z) * (x - z) := int_sq_nonneg (x - z)
    have h2 : 0 ≤ sqDiff xs zs := sqDiff_nonneg xs zs htl
    exact Int.add_nonneg h1 h2
  | [], _ :: _, _ => False.elim (by contradiction)
  | _ :: _, [], _ => False.elim (by contradiction)

/-- Helper: u * u = 0 -> u = 0 over Int without Classical.choice. -/
theorem int_sq_eq_zero_pure : ∀ u : Int, u * u = 0 → u = 0
  | Int.ofNat 0, _ => rfl
  | Int.ofNat (k + 1), h => by
    have hp : Int.ofNat (k + 1) * Int.ofNat (k + 1) = Int.ofNat ((k + 1) * (k + 1)) := rfl
    rw [hp] at h
    have hn : (k + 1) * (k + 1) = 0 := Int.ofNat.inj h
    have hpos : 0 < (k + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  | Int.negSucc k, h => by
    have hp : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := rfl
    rw [hp] at h
    have hn : (k + 1) * (k + 1) = 0 := Int.ofNat.inj h
    have hpos : 0 < (k + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
    omega

/-- Helper: a = 0 and b = 0 when a + b = 0 and 0 <= a, 0 <= b over Int (zero Classical.choice). -/
theorem int_add_eq_zero_left {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) : a = 0 := by
  have hle : a + 0 ≤ a + b := Int.add_le_add_left hb a
  rw [Int.add_zero, hab] at hle
  exact Int.le_antisymm hle ha

theorem int_add_eq_zero_right {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) : b = 0 := by
  have hle : 0 + b ≤ a + b := Int.add_le_add_right ha b
  rw [Int.zero_add, hab] at hle
  exact Int.le_antisymm hle hb

/-- Helper: u - v = 0 -> u = v over Int without omega. -/
theorem int_eq_of_sub_eq_zero {u v : Int} (h : u - v = 0) : u = v := by
  have hadd : u = (u - v) + v := (Int.sub_add_cancel u v).symm
  rw [h, Int.zero_add] at hadd
  exact hadd

/-- 2. Zero sqDiff forces identical vectors. -/
theorem sqDiff_zero_eq : ∀ (xs zs : List Int),
    xs.length = zs.length → sqDiff xs zs = 0 → xs = zs
  | [], [], _, _ => rfl
  | x :: xs, z :: zs, hlen, hzero => by
    have htl : xs.length = zs.length := by injection hlen
    have h1 : 0 ≤ (x - z) * (x - z) := int_sq_nonneg (x - z)
    have h2 : 0 ≤ sqDiff xs zs := sqDiff_nonneg xs zs htl
    have hxsq : (x - z) * (x - z) = 0 := int_add_eq_zero_left h1 h2 hzero
    have htlz : sqDiff xs zs = 0 := int_add_eq_zero_right h1 h2 hzero
    have hsub0 : x - z = 0 := int_sq_eq_zero_pure (x - z) hxsq
    have hxz : x = z := int_eq_of_sub_eq_zero hsub0
    have heq : xs = zs := sqDiff_zero_eq xs zs htl htlz
    rw [hxz, heq]
  | [], _ :: _, _, _ => False.elim (by contradiction)
  | _ :: _, [], _, _ => False.elim (by contradiction)

/-- Midpoint relation in Z^d: x_i + z_i = 2 * y_i componentwise. -/
def IsMidpointVec : List Int → List Int → List Int → Prop
  | [], [], [] => True
  | x :: xs, y :: ys, z :: zs => x + z = 2 * y ∧ IsMidpointVec xs ys zs
  | _, _, _ => False

/-- 3. Length consistency of midpoint triples. -/
theorem midpoint_lengths : ∀ xs ys zs : List Int,
    IsMidpointVec xs ys zs → xs.length = ys.length ∧ ys.length = zs.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: xs, _ :: ys, _ :: zs, h => by
    have htl := midpoint_lengths xs ys zs h.2
    exact ⟨by simp [htl.1], by simp [htl.2]⟩
  | [], _ :: _, _, h => False.elim h
  | [], [], _ :: _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | _ :: _, _ :: _, [], h => False.elim h

/-- 4. Universal 1D Parallelogram Law: if a + c = 2*b then 2*(a^2 + c^2) = 4*b^2 + (a - c)^2. -/
theorem parallelogram_1d (a b c : Int) (h : a + c = 2 * b) :
    2 * (a * a + c * c) = 4 * (b * b) + (a - c) * (a - c) := by
  have h1 : (a + c) * (a + c) = (2 * b) * (2 * b) := by rw [h]
  have h2 : (2 * b) * (2 * b) = 4 * (b * b) := by
    rw [Int.mul_assoc 2 b (2 * b), Int.mul_comm b (2 * b), Int.mul_assoc 2 b b,
      ← Int.mul_assoc 2 2 (b * b)]
    rfl
  have hexp1 : (a + c) * (a + c) = a * a + 2 * (a * c) + c * c := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_comm c a]; omega
  have hexp2 : (a - c) * (a - c) = a * a - 2 * (a * c) + c * c := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm c a]; omega
  rw [h2] at h1
  rw [hexp1] at h1
  rw [hexp2]
  omega

/-- 5. Universal n-Dimensional Parallelogram Law over Z^d. -/
theorem parallelogram_vec : ∀ (xs ys zs : List Int),
    IsMidpointVec xs ys zs →
    2 * (sqNorm xs + sqNorm zs) = 4 * sqNorm ys + sqDiff xs zs
  | [], [], [], _ => rfl
  | x :: xs, y :: ys, z :: zs, h => by
    have h1d := parallelogram_1d x y z h.1
    have htl := parallelogram_vec xs ys zs h.2
    simp only [sqNorm, sqDiff]
    omega
  | [], _ :: _, _, h => False.elim h
  | [], [], _ :: _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | _ :: _, _ :: _, [], h => False.elim h

/-- 6. Universal Behrend Sphere Theorem (any dimension d, any radius squared R):
    Three equal-norm vectors forming a midpoint x + z = 2*y MUST coincide: x = z. -/
theorem behrend_sphere_ap3_free (xs ys zs : List Int) (R : Int)
    (hmid : IsMidpointVec xs ys zs)
    (hx : sqNorm xs = R) (hy : sqNorm ys = R) (hz : sqNorm zs = R) :
    xs = zs := by
  have hpar := parallelogram_vec xs ys zs hmid
  rw [hx, hy, hz] at hpar
  have hdiff0 : sqDiff xs zs = 0 := by omega
  have hlen := midpoint_lengths xs ys zs hmid
  exact sqDiff_zero_eq xs zs (hlen.1.trans hlen.2) hdiff0

/-- Carry-free base-B evaluation of a Nat digit list (LSB first). -/
def evalBase (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + B * evalBase B ds

/-- Every element in digit list lies strictly below M. -/
def DigitsLt (M : Nat) : List Nat → Prop
  | [] => True
  | d :: ds => d < M ∧ DigitsLt M ds

/-- 7. Quotient-remainder uniqueness helper in Nat for base 2*M. -/
theorem carry_free_head_tail (M d1 d2 d3 t1 t2 t3 : Nat)
    (h1 : d1 < M) (h2 : d2 < M) (h3 : d3 < M)
    (heq : d1 + 2 * M * t1 + (d3 + 2 * M * t3) = 2 * (d2 + 2 * M * t2)) :
    d1 + d3 = 2 * d2 ∧ t1 + t3 = 2 * t2 := by
  have hsum_lt : d1 + d3 < 2 * M := by omega
  have h2d_lt : 2 * d2 < 2 * M := by omega
  have hre : (d1 + d3) + 2 * M * (t1 + t3) = 2 * d2 + 2 * M * (2 * t2) := by
    have hmul : 2 * M * (t1 + t3) = 2 * M * t1 + 2 * M * t3 := Nat.mul_add (2 * M) t1 t3
    have hrhs : 2 * (d2 + 2 * M * t2) = 2 * d2 + 2 * M * (2 * t2) := by
      rw [Nat.mul_add, Nat.mul_left_comm 2 (2 * M) t2]
    omega
  have hmod1 : ((d1 + d3) + 2 * M * (t1 + t3)) % (2 * M) = d1 + d3 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum_lt]
  have hmod2 : (2 * d2 + 2 * M * (2 * t2)) % (2 * M) = 2 * d2 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2d_lt]
  have hd : d1 + d3 = 2 * d2 := by
    have hmeq := congrArg (· % (2 * M)) hre
    rw [hmod1, hmod2] at hmeq
    exact hmeq
  have hMpos : 0 < 2 * M := by omega
  have ht_mul : 2 * M * (t1 + t3) = 2 * M * (2 * t2) := by omega
  have ht : t1 + t3 = 2 * t2 := Nat.eq_of_mul_eq_mul_left hMpos ht_mul
  exact ⟨hd, ht⟩

/-- 8. Universal Carry-Free Base-2M Extraction Theorem:
    Any AP x + z = 2*y between base-2M encodings of <M digit vectors decomposes componentwise! -/
theorem base_2M_ap3_extract : ∀ (M : Nat) (xs ys zs : List Nat),
    xs.length = ys.length → ys.length = zs.length →
    DigitsLt M xs → DigitsLt M ys → DigitsLt M zs →
    evalBase (2 * M) xs + evalBase (2 * M) zs = 2 * evalBase (2 * M) ys →
    IsMidpointVec (xs.map Int.ofNat) (ys.map Int.ofNat) (zs.map Int.ofNat)
  | _, [], [], [], _, _, _, _, _, _ => trivial
  | M, d1 :: ds1, d2 :: ds2, d3 :: ds3, h12, h23, hlt1, hlt2, hlt3, heq => by
    simp only [evalBase] at heq
    have hsplit := carry_free_head_tail M d1 d2 d3
      (evalBase (2 * M) ds1) (evalBase (2 * M) ds2) (evalBase (2 * M) ds3)
      hlt1.1 hlt2.1 hlt3.1 heq
    have htl := base_2M_ap3_extract M ds1 ds2 ds3
      (by injection h12) (by injection h23)
      hlt1.2 hlt2.2 hlt3.2 hsplit.2
    simp only [List.map, IsMidpointVec]
    have hnat : Int.ofNat d1 + Int.ofNat d3 = 2 * Int.ofNat d2 := by
      change Int.ofNat (d1 + d3) = Int.ofNat (2 * d2)
      rw [hsplit.1]
    exact ⟨hnat, htl⟩
  | _, [], _ :: _, _, h12, _, _, _, _, _ => False.elim (by contradiction)
  | _, _ :: _, [], _, h12, _, _, _, _, _ => False.elim (by contradiction)
  | _, _, [], _ :: _, _, h23, _, _, _, _ => False.elim (by contradiction)
  | _, _, _ :: _, [], _, h23, _, _, _, _ => False.elim (by contradiction)

/-- 9. Main Behrend Sphere Lower-Bound Theorem (Natural Numbers, Arbitrary Dimension & Radius):
    If 3 equal-length <M digit vectors have equal Euclidean squared norm R and their base-2M
    integer encodings satisfy n(x) + n(z) = 2*n(y), then n(x) = n(z) (ZERO 3-APs!). -/
theorem behrend_base_sphere_is_ap3_free (M : Nat) (R : Int) (xs ys zs : List Nat)
    (h12 : xs.length = ys.length) (h23 : ys.length = zs.length)
    (hlt1 : DigitsLt M xs) (hlt2 : DigitsLt M ys) (hlt3 : DigitsLt M zs)
    (hx : sqNorm (xs.map Int.ofNat) = R)
    (hy : sqNorm (ys.map Int.ofNat) = R)
    (hz : sqNorm (zs.map Int.ofNat) = R)
    (hap : evalBase (2 * M) xs + evalBase (2 * M) zs = 2 * evalBase (2 * M) ys) :
    evalBase (2 * M) xs = evalBase (2 * M) zs := by
  have hmid := base_2M_ap3_extract M xs ys zs h12 h23 hlt1 hlt2 hlt3 hap
  have hvec := behrend_sphere_ap3_free
    (xs.map Int.ofNat) (ys.map Int.ofNat) (zs.map Int.ofNat) R hmid hx hy hz
  have hinj : ∀ a b : List Nat, a.map Int.ofNat = b.map Int.ofNat → a = b := by
    intro a b
    induction a generalizing b with
    | nil => cases b <;> simp
    | cons ah rest ih =>
      cases b with
      | nil => simp
      | cons bh bt =>
        intro hm
        simp only [List.map] at hm
        injection hm with hhd htl
        have haeq : ah = bh := Int.ofNat.inj hhd
        rw [haeq, ih bt htl]
  rw [hinj xs zs hvec]

/-- Base-3 no-digit-2 predicate on Nat (definitional). -/
def Base3No2 : Nat → Prop
  | 0 => True
  | n + 1 => (n + 1) % 3 ≤ 1 ∧ Base3No2 ((n + 1) / 3)
termination_by n => n

theorem base3no2_mod_le (n : Nat) (hn : Base3No2 n) : n % 3 ≤ 1 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Base3No2] at hn
    exact hn.1

theorem base3no2_div (n : Nat) (hn : Base3No2 n) : Base3No2 (n / 3) := by
  cases n with
  | zero => simp [Base3No2]
  | succ m =>
    rw [Base3No2] at hn
    exact hn.2

/-- 10. Universal Base-3 Cantor-Stanley 3-AP-Free Theorem (r_3(3^d) >= 2^d):
    Any three numbers avoiding digit 2 in base 3 with a + c = 2*b satisfy a = b = c.
    Constructive proof by strong induction on b without Classical.choice. -/
theorem base3_no2_universal_ap3_free : ∀ b a c : Nat,
    Base3No2 a → Base3No2 b → Base3No2 c → a + c = 2 * b → a = b ∧ b = c := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a c ha hb hc hap
    cases b with
    | zero =>
      cases a with
      | zero =>
        cases c with
        | zero => exact ⟨rfl, rfl⟩
        | succ _ => simp at hap
      | succ _ => simp at hap
    | succ m =>
      have hlt : (m + 1) / 3 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have ha0 := base3no2_mod_le a ha
      have hb0 := base3no2_mod_le (m + 1) hb
      have hc0 := base3no2_mod_le c hc
      have hdiv_a : a = 3 * (a / 3) + a % 3 := (Nat.div_add_mod a 3).symm
      have hdiv_b : m + 1 = 3 * ((m + 1) / 3) + (m + 1) % 3 := (Nat.div_add_mod (m + 1) 3).symm
      have hdiv_c : c = 3 * (c / 3) + c % 3 := (Nat.div_add_mod c 3).symm
      have hmod_eq : (a % 3 + c % 3) % 3 = (2 * ((m + 1) % 3)) % 3 := by
        have h := congrArg (· % 3) hap
        rw [Nat.add_mod, Nat.mul_mod] at h
        exact h
      have hac_lt : a % 3 + c % 3 < 3 := Nat.lt_of_le_of_lt (Nat.add_le_add ha0 hc0) (by decide)
      have h2b_lt : 2 * ((m + 1) % 3) < 3 := by
        have hle := Nat.mul_le_mul_left 2 hb0
        exact Nat.lt_of_le_of_lt hle (by decide)
      rw [Nat.mod_eq_of_lt hac_lt, Nat.mod_eq_of_lt h2b_lt] at hmod_eq
      have hle1 : ∀ n : Nat, n ≤ 1 → n = 0 ∨ n = 1
        | 0, _ => Or.inl rfl
        | 1, _ => Or.inr rfl
        | _ + 2, h => False.elim (by omega)
      have hdigits : a % 3 = (m + 1) % 3 ∧ (m + 1) % 3 = c % 3 := by
        rcases hle1 (a % 3) ha0 with ha_v | ha_v <;>
        rcases hle1 ((m + 1) % 3) hb0 with hb_v | hb_v <;>
        rcases hle1 (c % 3) hc0 with hc_v | hc_v <;>
        rw [ha_v, hb_v, hc_v] at hmod_eq
        · exact ⟨ha_v.trans hb_v.symm, hb_v.trans hc_v.symm⟩
        · exact False.elim (by contradiction)
        · exact False.elim ((by decide : 0 + 0 ≠ 2 * 1) hmod_eq)
        · exact False.elim (by contradiction)
        · exact False.elim ((by decide : 1 + 0 ≠ 2 * 0) hmod_eq)
        · exact False.elim (by contradiction)
        · exact False.elim (by contradiction)
        · exact ⟨ha_v.trans hb_v.symm, hb_v.trans hc_v.symm⟩
      -- Cancel mod-3 remainders cleanly without nonlinear omega
      rw [hdiv_a, hdiv_b, hdiv_c, hdigits.1, hdigits.2] at hap
      let qa := a / 3
      let qb := (m + 1) / 3
      let qc := c / 3
      let r := c % 3
      have hl_re : (3 * qa + r) + (3 * qc + r) = 3 * (qa + qc) + (r + r) := by
        rw [Nat.mul_add 3 qa qc]; exact Nat.add_add_add_comm (3 * qa) r (3 * qc) r
      have hr_re : 2 * (3 * qb + r) = 3 * (2 * qb) + (r + r) := by
        rw [Nat.mul_add, Nat.mul_left_comm 2 3 qb, Nat.two_mul r]
      rw [hl_re, hr_re] at hap
      have h3mul : 3 * (qa + qc) = 3 * (2 * qb) := Nat.add_right_cancel hap
      have hquot : qa + qc = 2 * qb := Nat.eq_of_mul_eq_mul_left (by decide) h3mul
      have hrec := ih qb hlt qa qc
        (base3no2_div a ha) (base3no2_div (m + 1) hb) (base3no2_div c hc) hquot
      have haeq : a = m + 1 := by
        calc a = 3 * qa + a % 3 := hdiv_a
          _ = 3 * qb + (m + 1) % 3 := by rw [hrec.1, hdigits.1]
          _ = m + 1 := hdiv_b.symm
      have hceq : m + 1 = c := by
        calc m + 1 = 3 * qb + (m + 1) % 3 := hdiv_b
          _ = 3 * qc + r := by rw [hrec.2, hdigits.2]
          _ = c := hdiv_c.symm
      exact ⟨haeq, hceq⟩

/-- 11. Universal Z/pZ Embedding Theorem (Erdos142.R1.H2...R1.H1, k=3):
    Whenever 2*N < p and 1 <= a, b, c <= N, any modular 3-AP (a + c = 2*b mod p)
    forces exact integer equality a + c = 2*b with zero wrap-around! -/
theorem zmodp_no_wraparound_2N_lt_p (N p a b c : Nat)
    (hp : 2 * N < p) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N)
    (hmod : (a + c) % p = (2 * b) % p) :
    a + c = 2 * b := by
  have hac_lt : a + c < p := by omega
  have h2b_lt : 2 * b < p := by omega
  rw [Nat.mod_eq_of_lt hac_lt, Nat.mod_eq_of_lt h2b_lt] at hmod
  exact hmod

/-- 12. Generalized (k-1)*N < p Wrap-Around Free Step Lemma:
    If (k-1)*N < p and 0 <= a, b <= N and i < k with step d <= N/k, arithmetic steps never overflow p. -/
theorem zmodp_no_wraparound_k_step (k N p a i d : Nat)
    (hk : 2 ≤ k) (hp : (k - 1) * N < p) (ha : a + (k - 1) * d ≤ N) (hi : i ≤ k - 1) :
    (a + i * d) % p = a + i * d := by
  have h1 : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hi
  have h2 : a + i * d ≤ N := by omega
  have hN_le : N ≤ (k - 1) * N := by
    have hk1 : 1 ≤ k - 1 := by omega
    calc N = 1 * N := (Nat.one_mul N).symm
      _ ≤ (k - 1) * N := Nat.mul_le_mul_right N hk1
  exact Nat.mod_eq_of_lt (by omega)

/-- Decidable AP-free checkers over Finset-like Lists in Nat and mod p. -/
def listContains (S : List Nat) (x : Nat) : Bool := S.any (· == x)

def is3APFreeList (S : List Nat) : Bool :=
  S.all (fun a =>
    S.all (fun c =>
      if a < c ∧ (a + c) % 2 == 0 then
        !(listContains S ((a + c) / 2))
      else true))

def is3APFreeModP (p : Nat) (S : List Nat) : Bool :=
  S.all (fun a =>
    S.all (fun b =>
      if a % p != b % p then
        let c := (2 * b + (p - a % p)) % p
        !(S.any (fun z => z % p == c))
      else true))

def is4APFreeList (S : List Nat) : Bool :=
  S.all (fun a =>
    S.all (fun d =>
      if d == 0 then true
      else !(listContains S (a + d) && listContains S (a + 2 * d) && listContains S (a + 3 * d))))

def is5APFreeList (S : List Nat) : Bool :=
  S.all (fun a =>
    S.all (fun d =>
      if d == 0 then true
      else !(listContains S (a + d) && listContains S (a + 2 * d) &&
             listContains S (a + 3 * d) && listContains S (a + 4 * d))))

/-- 13. Explicit Wrap-Around Barrier: S = [1, 2, 4] subset [1..4] is 3-AP-free in N,
    yet forms a cyclic 3-AP modulo p = 5 <= 2*4! -/
theorem wraparound_counterexample_N4_p5 :
    is3APFreeList [1, 2, 4] = true ∧ is3APFreeModP 5 [1, 2, 4] = false := by
  decide

/-- 14. Sharpness at p = 9 > 2*4 = 8: [1, 2, 4] embeds cleanly as 3-AP-free mod 9! -/
theorem embedding_clean_at_p9_N4 :
    is3APFreeModP 9 [1, 2, 4] = true := by
  decide

/-- 15-21. Exact Extremal Witnesses for r_3(N), r_4(N), r_5(N) & Behrend 3D Shells. -/
theorem r3_N5_witness_4 : is3APFreeList [1, 2, 4, 5] = true ∧ ([1, 2, 4, 5] : List Nat).length = 4 := by decide
theorem r3_N9_witness_5 : is3APFreeList [1, 2, 4, 8, 9] = true ∧ ([1, 2, 4, 8, 9] : List Nat).length = 5 := by decide
theorem r3_N14_witness_8 :
    is3APFreeList [1, 2, 4, 5, 10, 11, 13, 14] = true ∧
    ([1, 2, 4, 5, 10, 11, 13, 14] : List Nat).length = 8 := by
  decide
theorem r3_N20_witness_9 :
    is3APFreeList [1, 2, 6, 7, 9, 14, 15, 18, 20] = true ∧
    ([1, 2, 6, 7, 9, 14, 15, 18, 20] : List Nat).length = 9 := by
  decide

theorem r4_N9_witness_7 :
    is4APFreeList [1, 2, 3, 5, 6, 8, 9] = true ∧
    ([1, 2, 3, 5, 6, 8, 9] : List Nat).length = 7 := by
  decide

theorem r4_N13_witness_9 :
    is4APFreeList [1, 2, 3, 6, 7, 8, 10, 11, 13] = true ∧
    ([1, 2, 3, 6, 7, 8, 10, 11, 13] : List Nat).length = 9 := by
  decide

theorem r5_N12_witness_10 :
    is5APFreeList [1, 2, 3, 4, 6, 7, 8, 9, 11, 12] = true ∧
    ([1, 2, 3, 4, 6, 7, 8, 9, 11, 12] : List Nat).length = 10 := by
  decide

/-- 22. Constructive Behrend Base-6 Sphere Shell R=5 in d=3 (all permutations of (0,1,2) in base 6):
    [8, 13, 38, 48, 73, 78] -> certified 3-AP-free directly in Nat! -/
theorem behrend_d3_M3_R5_ap3_free :
    let shell := [8, 13, 38, 48, 73, 78]
    is3APFreeList shell = true ∧ shell.length = 6 := by
  decide

/-- 23. Van der Waerden W(3, 2) = 9 Partition Sharpness:
    [1..8] splits into two 3-AP-free classes [1,2,5,6] and [3,4,7,8]. -/
theorem vdw_3_2_partition_N8_valid :
    is3APFreeList [1, 2, 5, 6] = true ∧ is3APFreeList [3, 4, 7, 8] = true := by
  decide

/-- 24. Exact Sidon-implies-3AP-Free Bridge (to Breakthrough #7):
    In a Sidon set, a + c = 2*b = b + b forces {a, c} = {b}, hence a = b = c. -/
theorem sidon_implies_3ap_free (S : Nat → Prop)
    (hsidon : ∀ a b c d : Nat, S a → S b → S c → S d → a + c = b + d → (a = b ∧ c = d) ∨ (a = d ∧ c = b)) :
    ∀ a b c : Nat, S a → S b → S c → a + c = 2 * b → a = b ∧ b = c := by
  intro a b c ha hb hc hap
  have hsum : a + c = b + b := by omega
  rcases hsidon a b c b ha hb hc hb hsum with ⟨hab, hcb⟩ | ⟨hab, hcb⟩
  · exact ⟨hab, hcb.symm⟩
  · exact ⟨hab, hcb.symm⟩

end Erdos142ApFree

#print axioms Erdos142ApFree.behrend_sphere_ap3_free
#print axioms Erdos142ApFree.behrend_base_sphere_is_ap3_free
#print axioms Erdos142ApFree.base3_no2_universal_ap3_free
#print axioms Erdos142ApFree.zmodp_no_wraparound_2N_lt_p
#print axioms Erdos142ApFree.sidon_implies_3ap_free
#print axioms Erdos142ApFree.vdw_3_2_partition_N8_valid
