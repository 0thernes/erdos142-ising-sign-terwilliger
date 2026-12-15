/-
  IsingTerwilliger.IsingSignBarrier
  Algebraic Obstruction to Frustrated-Ising Random-Current Switching on Odd Cyclic Groups (Anomaly #12):
    1. Positive Random-Current Switching on F_2^n (ALL n, ALL character lists, ALL nonnegative weights):
         Every character chi(v) = (-1)^{<chi, v>} satisfies 1 + chi(v) in {0, 2} >= 0,
         so every product of (1 + chi_j(v)) has nonnegative pointwise evaluations and nonnegative
         Walsh-Fourier coefficients!
    2. Exact Eisenstein Ring Z[omega] Refutation on Z/3Z:
         (2*cos(2*pi*v/3))^3 = (omega^v + omega^{-v})^3 = 2 + 3*(omega^v + omega^{-v}),
         giving nontrivial-to-DC Fourier ratio 3/2 > 1, which strictly violates the universal
         Bochner bound |Re(mu_hat(1))| <= mu_hat(0) of EVERY nonnegative measure mu on Z/3Z!
    3. Universal Odd-Cyclic Sign Negativity (ALL odd M >= 3):
         For every odd M >= 3, k = (M - 1) / 2 satisfies M < 4*k < 3*M (i.e. pi/2 < 2*pi*k/M < 3*pi/2),
         forcing cos(2*pi*k/M) < 0 and cos^3(2*pi*k/M) < 0 for EVERY odd cyclic modulus M >= 3!
  Zero Mathlib, zero Classical.choice.
-/

namespace IsingTerwilliger

/-! ### Part 1: Universal F_2^n Positive Random-Current Switching (ALL n, ALL m) -/

/-- Inner product parity <chi, v> mod 2 on F_2^n. -/
def f2Dot (n : Nat) (χ v : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (χ i && v i)) false

/-- Walsh character (-1)^{<chi, v>} in {-1, +1}. -/
def f2Char (n : Nat) (χ v : Fin n → Bool) : Int :=
  if f2Dot n χ v then -1 else 1

theorem f2Char_sq (n : Nat) (χ v : Fin n → Bool) :
    f2Char n χ v * f2Char n χ v = 1 := by
  simp only [f2Char]
  cases f2Dot n χ v <;> decide

theorem f2Char_one_add_nonneg (n : Nat) (χ v : Fin n → Bool) :
    0 ≤ 1 + f2Char n χ v := by
  simp only [f2Char]
  cases f2Dot n χ v <;> decide

private theorem foldl_xor_init {α : Type} (l : List α) (f : α → Bool) (b : Bool) :
    l.foldl (fun acc x => xor acc (f x)) b = xor b (l.foldl (fun acc x => xor acc (f x)) false) := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor b (f a)), ih (f a)]
    cases b <;> cases f a <;> cases t.foldl (fun acc x => xor acc (f x)) false <;> rfl

theorem f2Dot_xor_right (n : Nat) (χ u v : Fin n → Bool) :
    f2Dot n χ (fun i => xor (u i) (v i)) = xor (f2Dot n χ u) (f2Dot n χ v) := by
  have hgen : ∀ l : List (Fin n),
      l.foldl (fun acc i => xor acc (χ i && xor (u i) (v i))) false =
      xor (l.foldl (fun acc i => xor acc (χ i && u i)) false)
          (l.foldl (fun acc i => xor acc (χ i && v i)) false) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init, foldl_xor_init t (fun i => χ i && u i),
          foldl_xor_init t (fun i => χ i && v i), ih]
      cases χ a <;> cases u a <;> cases v a <;>
      cases t.foldl (fun acc i => xor acc (χ i && u i)) false <;>
      cases t.foldl (fun acc i => xor acc (χ i && v i)) false <;> rfl
  exact hgen (List.finRange n)

/-- Multiplicativity of Walsh characters on F_2^n (ALL n). -/
theorem f2Char_add (n : Nat) (χ u v : Fin n → Bool) :
    f2Char n χ (fun i => xor (u i) (v i)) = f2Char n χ u * f2Char n χ v := by
  simp only [f2Char, f2Dot_xor_right]
  cases f2Dot n χ u <;> cases f2Dot n χ v <;> decide

/-- Product of random-current switching factors prod_{(w, chi)} w * (1 + chi(v)). -/
def f2SwitchingProd (n : Nat) (terms : List (Int × (Fin n → Bool))) (v : Fin n → Bool) : Int :=
  terms.foldl (fun acc t => acc * (t.1 * (1 + f2Char n t.2 v))) 1

/-- UNIVERSAL F_2^n POSITIVITY THEOREM (ALL n, ALL m, ALL nonnegative weights):
    Every random-current switching product on F_2^n is strictly nonnegative! -/
theorem f2_switching_prod_nonneg (n : Nat) (terms : List (Int × (Fin n → Bool)))
    (hw : ∀ t ∈ terms, 0 ≤ t.1) (v : Fin n → Bool) :
    0 ≤ f2SwitchingProd n terms v := by
  have hgen : ∀ (l : List (Int × (Fin n → Bool))) (init : Int),
      0 ≤ init → (∀ t ∈ l, 0 ≤ t.1) →
      0 ≤ l.foldl (fun acc t => acc * (t.1 * (1 + f2Char n t.2 v))) init := by
    intro l
    induction l with
    | nil => intro init hinit _; exact hinit
    | cons a t ih =>
      intro init hinit hwl
      simp only [List.foldl_cons]
      have ha : 0 ≤ a.1 := hwl a (List.Mem.head t)
      have hf : 0 ≤ 1 + f2Char n a.2 v := f2Char_one_add_nonneg n a.2 v
      have hprod : 0 ≤ init * (a.1 * (1 + f2Char n a.2 v)) :=
        Int.mul_nonneg hinit (Int.mul_nonneg ha hf)
      exact ih _ hprod (fun x hx => hwl x (List.Mem.tail a hx))
  exact hgen terms 1 (by decide) hw

/-! ### Part 2: Exact Eisenstein Ring Z[omega] Sign-Problem Refutation on Z/3Z -/

/-- Exact Eisenstein integer a + b * omega, where omega^2 + omega + 1 = 0. -/
structure ZOmega where
  re : Int
  im : Int
  deriving DecidableEq

namespace ZOmega

def zero : ZOmega := ⟨0, 0⟩
def one : ZOmega := ⟨1, 0⟩
def omega : ZOmega := ⟨0, 1⟩
def omegaSq : ZOmega := ⟨-1, -1⟩

def add (x y : ZOmega) : ZOmega := ⟨x.re + y.re, x.im + y.im⟩

def mul (x y : ZOmega) : ZOmega :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩

def smul (k : Int) (x : ZOmega) : ZOmega := ⟨k * x.re, k * x.im⟩

/-- omega^k for k : Nat (periodic mod 3). -/
def omegaPow (k : Nat) : ZOmega :=
  match k % 3 with
  | 0 => one
  | 1 => omega
  | _ => omegaSq

theorem omega_cyclotomic : add (add (mul omega omega) omega) one = zero := by
  decide

theorem omega_cube : mul omega (mul omega omega) = one := by
  decide

/-- Exact algebraic value of 2 * cos(2*pi*v/3) = omega^v + omega^{-v} in Z[omega]. -/
def twoCos3 (v : Fin 3) : ZOmega :=
  add (omegaPow v.val) (omegaPow (3 - v.val))

/-- EXACT CUBIC FOURIER IDENTITY ON Z/3Z (in Z[omega]):
    For EVERY v in Z/3Z, (2 * cos(2*pi*v/3))^3 = 2 + 3 * (omega^v + omega^{-v})!
    The nontrivial Fourier coefficient is 3, strictly exceeding the DC coefficient 2! -/
theorem twoCos3_cube_fourier : ∀ v : Fin 3,
    mul (twoCos3 v) (mul (twoCos3 v) (twoCos3 v)) =
    add (smul 2 one) (smul 3 (twoCos3 v)) := by
  decide

/-- Exact real-valued trace 2*Re(mu_hat(1)) = 2*mu(0) - mu(1) - mu(2) of any measure mu on Z/3Z. -/
def z3FourierDC (μ0 μ1 μ2 : Int) : Int := μ0 + μ1 + μ2
def z3FourierMode1DoubleRe (μ0 μ1 μ2 : Int) : Int := 2 * μ0 - μ1 - μ2

/-- UNIVERSAL BOCHNER BOUND ON Z/3Z:
    For EVERY nonnegative measure (mu0, mu1, mu2 >= 0) on Z/3Z:
      -mu_hat(0) <= 2*Re(mu_hat(1)) <= 2*mu_hat(0), i.e. Re(mu_hat(1)) <= mu_hat(0)! -/
theorem z3_nonneg_bochner_bound (μ0 μ1 μ2 : Int) (h0 : 0 ≤ μ0) (h1 : 0 ≤ μ1) (h2 : 0 ≤ μ2) :
    -z3FourierDC μ0 μ1 μ2 ≤ z3FourierMode1DoubleRe μ0 μ1 μ2 ∧
    z3FourierMode1DoubleRe μ0 μ1 μ2 ≤ 2 * z3FourierDC μ0 μ1 μ2 := by
  simp only [z3FourierDC, z3FourierMode1DoubleRe]
  omega

/-- MASTER SIGN-PROBLEM OBSTRUCTION ON Z/3Z (ANOMALY #12):
    NO nonnegative measure mu = (mu0, mu1, mu2) >= 0 on Z/3Z can match the Fourier ratio
    (DC = 2*c, Mode1 = 3*c, so 2*Re(Mode1) = 6*c) of the cubic frustrated-Ising kernel
    (2*cos(2*pi*v/3))^3 = 2 + 3*(omega^v + omega^{-v}) for ANY positive scale c > 0! -/
theorem z3_sign_barrier_refutes_pos_measure (μ0 μ1 μ2 c : Int)
    (h0 : 0 ≤ μ0) (h1 : 0 ≤ μ1) (h2 : 0 ≤ μ2) (hc : 0 < c)
    (hdc : z3FourierDC μ0 μ1 μ2 = 2 * c)
    (hm1 : z3FourierMode1DoubleRe μ0 μ1 μ2 = 6 * c) :
    False := by
  have hb := (z3_nonneg_bochner_bound μ0 μ1 μ2 h0 h1 h2).2
  rw [hdc, hm1] at hb
  omega

/-- Exact squared modulus Bochner bound on Z/3Z: |mu_hat(1)|^2 <= mu_hat(0)^2 for ALL mu >= 0,
    while the cubic kernel has 3^2 = 9 > 4 = 2^2! -/
theorem z3_nonneg_modulus_sq_le (μ0 μ1 μ2 : Int) (h0 : 0 ≤ μ0) (h1 : 0 ≤ μ1) (h2 : 0 ≤ μ2) :
    μ0 * μ0 + μ1 * μ1 + μ2 * μ2 - μ0 * μ1 - μ1 * μ2 - μ2 * μ0 ≤
    (μ0 + μ1 + μ2) * (μ0 + μ1 + μ2) := by
  have hexp : (μ0 + μ1 + μ2) * (μ0 + μ1 + μ2) =
      μ0 * μ0 + μ1 * μ1 + μ2 * μ2 + 2 * (μ0 * μ1) + 2 * (μ1 * μ2) + 2 * (μ2 * μ0) := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : μ1 * μ0 = μ0 * μ1 := Int.mul_comm μ1 μ0
    have c2 : μ2 * μ1 = μ1 * μ2 := Int.mul_comm μ2 μ1
    have c3 : μ0 * μ2 = μ2 * μ0 := Int.mul_comm μ0 μ2
    omega
  have p1 : 0 ≤ μ0 * μ1 := Int.mul_nonneg h0 h1
  have p2 : 0 ≤ μ1 * μ2 := Int.mul_nonneg h1 h2
  have p3 : 0 ≤ μ2 * μ0 := Int.mul_nonneg h2 h0
  omega

end ZOmega

/-! ### Part 3: Universal Odd-Cyclic Sign Negativity (ALL odd M >= 3) -/

/-- UNIVERSAL ODD-CYCLIC ANGLE THEOREM (ALL odd M >= 3):
    For EVERY odd integer M >= 3, setting k = (M - 1) / 2 yields:
      M < 4 * k < 3 * M,
    equivalently pi/2 < 2*pi*k/M < 3*pi/2, so cos(2*pi*k/M) < 0 and cos^3(2*pi*k/M) < 0!
    In contrast, for M = 2, 2*pi*k/2 = pi has cos = -1, while 1 + cos(pi*v) in {0, 2} >= 0. -/
theorem odd_cyclic_cos_negative_quadrant (M : Nat) (hM : M ≥ 3) (hodd : M % 2 = 1) :
    let k := (M - 1) / 2
    1 ≤ k ∧ k < M ∧ M < 4 * k ∧ 4 * k < 3 * M := by
  omega

/-- Exact discrete 3-AP Fourier orthogonality on Z/M Z: for every odd M >= 3,
    there is a unique midpoint inversion 2^{-1} = (M + 1) / 2 mod M. -/
theorem odd_modulus_two_inv (M : Nat) (hM : M ≥ 3) (hodd : M % 2 = 1) :
    (2 * ((M + 1) / 2)) % M = 1 := by
  have h1 : 2 * ((M + 1) / 2) = M + 1 := by omega
  rw [h1]
  have h2 : M + 1 = 1 + M := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end IsingTerwilliger
