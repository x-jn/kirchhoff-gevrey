module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Gevrey data and finite-time blow-up for the unforced classical Kirchhoff string

Read gevrey_string for the joint result at every logarithmic exponent p > 1.
The frequency of mode n is n+1. All integrals use Lebesgue measure.
The terminal coefficient limits specify the weak limit in the energy space,
since the whole path has bounded energy. Both dichotomies include necessity.

The physical definitions and classical_blowup are adapted from Jianuo Xu,
kirchhoff-blowup, 4b330a2d82b80b1d2d35148af923ff28271aed96, CC BY 4.0.
The independent Solution module proves every statement below.
-/

@[expose] public section

/-- A named proof for the ordinary numeral two. This keeps the implicit
proof in real and extended-real literals identical across module boundaries. -/
theorem Kirchhoff.numeralTwo : Nat.AtLeastTwo 2 := inferInstance

noncomputable section

namespace Kirchhoff

open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- A zero-based index enumerates the positive integer frequencies. -/
def freq (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Normalized Dirichlet eigenfunction with eigenvalue `freq n ^ 2`. -/
def sine (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin (freq n * x)

/-- Real sine coefficient with respect to Lebesgue measure. -/
def coeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioo 0 Real.pi, f x * sine n x

/-- Coefficient of the spectral power `A^s f`. -/
def mode (s : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  freq n ^ (2 * s) * coeff f n

/-- Power domain for the positive Dirichlet Laplacian. -/
def InDomain (s : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) ∧
    Summable (fun n => mode s f n ^ 2)

/-- Squared norm of `A^s f`, used together with `InDomain s f`. -/
def normSq (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' n, mode s f n ^ 2

/-- Differentiation in time is from the right at the initial time. -/
def velocity (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (fun r => u r x) (Ici 0) t

/-- Second time derivative. -/
def acceleration (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  velocity (velocity u) t x

/-- Positive Laplacian in the interior. The solution imposes zero endpoint values. -/
def laplacian (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv f) x

/-- Squared norm of the spatial derivative. -/
def strain (f : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo 0 Real.pi, deriv f x ^ 2

/-- The conserved quantity uses the same spatial derivative as the equation. -/
def doubledEnergy (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in Ioo 0 Real.pi, velocity u t x ^ 2) + strain (u t) + strain (u t) ^ 2 / 2

/-- Smoothness includes the initial time and both endpoints. The derivative and
integrability conditions make the meaning of every term of the equation explicit. -/
structure SmoothSolution (u : ℝ → ℝ → ℝ) (T : ℝ) (u₀ u₁ : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 Real.pi)
  initial : ∀ x ∈ Icc 0 Real.pi, u 0 x = u₀ x ∧ velocity u 0 x = u₁ x
  boundary : ∀ t ∈ Ico 0 T, u t 0 = 0 ∧ u t Real.pi = 0
  time : ∀ t ∈ Ico 0 T, ∀ x ∈ Icc 0 Real.pi,
    HasDerivWithinAt (fun r => u r x) (velocity u t x) (Ici 0) t ∧
    HasDerivWithinAt (fun r => velocity u r x) (acceleration u t x) (Ici 0) t
  space : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    HasDerivAt (u t) (deriv (u t) x) x ∧
    HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x
  integrable : ∀ t ∈ Ico 0 T,
    IntegrableOn (fun x => deriv (u t) x ^ 2) (Ioo 0 Real.pi) ∧
    IntegrableOn (fun x => velocity u t x ^ 2) (Ioo 0 Real.pi)
  equation : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    acceleration u t x + (1 + strain (u t)) * laplacian (u t) x = 0

/-- Contribution to squared energy-space distance from the pair `(a,b)`.
Here `a` represents coefficients of the half-power of the limiting displacement. -/
def energyDiff (u : ℝ → ℝ → ℝ) (t : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (freq n * coeff (u t) n - a n) ^ 2 + (coeff (velocity u t) n - b n) ^ 2

/-- No strong left limit in the product of the half-power domain and real L². -/
def NoStrongTrace (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, Summable (fun n => a n ^ 2 + b n ^ 2) →
    (∀ t ∈ Ico 0 T, Summable (energyDiff u t a b)) ∧
    ¬ Tendsto (fun t => ∑' n, energyDiff u t a b n) (𝓝[<] T) (𝓝 0)

/-- One set of smooth data and one classical solution exhibit the full left-limit
divergence simultaneously for every strictly positive real exponent. -/
def ClassicalBlowup : Prop :=
  ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
    0 < T ∧
    (∀ k : ℕ, InDomain (k : ℝ) u₀ ∧ InDomain (k : ℝ) u₁) ∧
    SmoothSolution u T u₀ u₁ ∧
    (∀ t ∈ Ico 0 T, ∀ s : ℝ, 0 ≤ s → InDomain s (u t) ∧ InDomain s (velocity u t)) ∧
    (∀ t ∈ Ico 0 T, doubledEnergy u t = doubledEnergy u 0) ∧
    NoStrongTrace u T ∧
    ∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop

/-- The baseline assertion without a prescribed decay rate. -/
theorem classical_blowup : ClassicalBlowup := by sorry

section
attribute [local instance] Kirchhoff.numeralTwo

/-- Summability at Gevrey order s and radius r, weighted by the modal energy. -/
def GevreyData (s r : ℝ) (u₀ u₁ : ℝ → ℝ) : Prop :=
  Summable (fun n => Real.exp (2*r*freq n ^ (1/s:ℝ)) *
    ((freq n)^2 * (coeff u₀ n)^2 + (coeff u₁ n)^2))

end

/-- A unique maximal smooth wave with conserved energy and full higher-norm divergence. -/
structure SmoothBreakdown (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  positive : 0 < T
  data : ∀ k : ℕ, InDomain k u₀ ∧ InDomain k u₁
  smooth : SmoothSolution u T u₀ u₁
  domains : ∀ t ∈ Ico 0 T, ∀ b : ℝ, InDomain b (u t) ∧ InDomain b (velocity u t)
  conserved : ∀ t ∈ Ico 0 T, doubledEnergy u t = doubledEnergy u 0
  noTrace : NoStrongTrace u T
  diverges : ∀ σ : ℝ, 0 < σ →
    Tendsto (fun t => normSq (1/2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop
  unique : ∀ (S : ℝ) (v : ℝ → ℝ → ℝ), SmoothSolution v S u₀ u₁ →
    ∀ t ∈ Ico 0 T, t ∈ Ico 0 S → ∀ y ∈ Icc 0 Real.pi,
      u t y = v t y ∧ velocity u t y = velocity v t y
  maximal : IsGreatest {S | 0 < S ∧ ∃ v, SmoothSolution v S u₀ u₁} T

/-- Existence of such a wave at one positive Gevrey radius. -/
def GevreyBreakdown (s : ℝ) : Prop :=
  ∃ T u₀ u₁ u, SmoothBreakdown T u₀ u₁ u ∧ ∃ r : ℝ, 0 < r ∧ GevreyData s r u₀ u₁

/-- The data may depend on the order. -/
def G1 : Prop := ∀ s : ℝ, 1 < s → GevreyBreakdown s

/-- One wave works for every order greater than one. -/
def G2 : Prop :=
  ∃ T u₀ u₁ u, SmoothBreakdown T u₀ u₁ u ∧
    ∀ s : ℝ, 1 < s → ∃ r : ℝ, 0 < r ∧ GevreyData s r u₀ u₁

namespace Gevrey.Scale
open Real

/-- The near-analytic weight at a physical frequency x. -/
def phi (p x : ℝ) := x / log (exp 1 + x) ^ p

section
attribute [local instance] Kirchhoff.numeralTwo

/-- Finite weighted energy at logarithmic order p and radius r. -/
def PhiData (p r : ℝ) (v₀ v₁ : ℝ → ℝ) : Prop :=
  Summable (fun n => exp (2*r*phi p (freq n)) *
    (freq n ^ 2 * coeff v₀ n ^ 2 + coeff v₁ n ^ 2))

end

/-- Weighted sine energy for a prescribed weight on the modes. -/
def WeightedData (W : ℕ → ℝ) (f g : ℝ → ℝ) : Prop :=
  Summable (fun n => W n * (freq n ^ 2 * coeff f n ^ 2 + coeff g n ^ 2))

/-- The exact orders admitting some or every positive radius. -/
def ExactOrder (p : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ q : ℝ,
    ((∃ r : ℝ, 0 < r ∧ PhiData q r f g) ↔ p ≤ q) ∧
    ((∀ r : ℝ, 0 < r → PhiData q r f g) ↔ p < q)

end Gevrey.Scale
open Gevrey.Scale (PhiData ExactOrder WeightedData)

/-- Existence of a breakdown with positive logarithmic radius. -/
def LogBreakdown (p : ℝ) : Prop :=
  ∃ T u₀ u₁ u, SmoothBreakdown T u₀ u₁ u ∧ ∃ r : ℝ, 0 < r ∧ PhiData p r u₀ u₁

namespace Sobolev
attribute [local instance] Kirchhoff.numeralTwo
open Real
open scoped ENNReal

/-- Squared fractional seminorm intrinsic to the open interval. -/
def gagliardoSq (s : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo 0 π, ∫⁻ y in Ioo 0 π,
    ENNReal.ofReal ((f x - f y) ^ 2 / |x - y| ^ (1 + 2 * s))

/-- Squared derivative and Slobodeckij norm at order s. -/
def ordinarySq (s : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  (∑ k ∈ Finset.range (⌊s⌋₊ + 1),
    ∫⁻ x in Ioo 0 π, ENNReal.ofReal ((iteratedDeriv k f x) ^ 2)) +
  if s = ⌊s⌋₊ then 0 else gagliardoSq (s - ⌊s⌋₊) (iteratedDeriv ⌊s⌋₊ f)

/-- Product norm at orders 1+s and s whenever both terms are finite. -/
def pairNorm (s : ℝ) (f g : ℝ → ℝ) : ℝ :=
  √((ordinarySq (1 + s) f + ordinarySq s g).toReal)

end Sobolev

/-- Theorem 1 and Corollary 2. All conclusions hold for the same solution and terminal pair. -/
theorem gevrey_string (p : ℝ) (hp : 1 < p) :
    ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (f g : ℝ → ℝ),
      SmoothBreakdown T u₀ u₁ u ∧
      (∀ t ∈ Ico 0 T, doubledEnergy u t = 2002000) ∧
      (ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g) ∧
      (f 0 = 0 ∧ f Real.pi = 0 ∧ g 0 = 0 ∧ g Real.pi = 0) ∧
      (∀ b : ℝ, InDomain b f ∧ InDomain b g) ∧
      (∀ n : ℕ,
        Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (freq n * coeff f n)) ∧
        Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (coeff g n))) ∧
      (∀ t ∈ Ico 0 T, 1001000 ≤ doubledEnergy u t -
        ((∫ y in Ioo 0 Real.pi, g y ^ 2) + strain f + strain f ^ 2 / 2)) ∧
      (∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[<] T) → ∀ a b : ℕ → ℝ,
        Summable (fun n => a n ^ 2 + b n ^ 2) →
          ¬ Tendsto (fun k => ∑' n, energyDiff u (r k) a b n) atTop (𝓝 0)) ∧
      (∀ s : ℝ, 0 < s →
        (∀ t ∈ Ico 0 T, Sobolev.ordinarySq (1 + s) (u t) +
          Sobolev.ordinarySq s (velocity u t) ≠ ⊤) ∧
        Tendsto (fun t => Sobolev.pairNorm s (u t) (velocity u t)) (𝓝[<] T) atTop) ∧
      (∀ σ : ℝ, 0 < σ → ∃ c > 0, ∃ C > 0, ∀ᶠ t in 𝓝[<] T,
        let z := normSq (1/2 + σ) (u t) + normSq σ (velocity u t)
        0 < z ∧ c * (1 / (T-t)) ^ (1 / (p-1) : ℝ) ≤ Real.log z ∧
          Real.log z ≤ C * (1 / (T-t)) ^ (1 / (p-1) : ℝ)) ∧
      (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → GevreyData s r u₀ u₁ ∧
        (∀ t ∈ Ico 0 T, GevreyData s r (u t) (velocity u t)) ∧ GevreyData s r f g) ∧
      (∃ r R : ℝ, 0 < r ∧ r < R ∧
        (PhiData p r u₀ u₁ ∧ (∀ t ∈ Ico 0 T, PhiData p r (u t) (velocity u t)) ∧
          PhiData p r f g) ∧
        ∀ d ≥ R, ¬ PhiData p d u₀ u₁ ∧
          (∀ t ∈ Ico 0 T, ¬ PhiData p d (u t) (velocity u t)) ∧ ¬ PhiData p d f g) ∧
      ExactOrder p u₀ u₁ ∧ (∀ t ∈ Ico 0 T, ExactOrder p (u t) (velocity u t)) ∧
      ExactOrder p f g ∧
      (∀ t ∈ Ico 0 T, ∀ W : ℕ → ℝ, (∀ n, 0 ≤ W n) →
        (WeightedData W (u t) (velocity u t) ↔ WeightedData W u₀ u₁)) := by sorry

/-- The literal weighted series for the common initial pair at every positive radius. -/
theorem gevrey_common_data :
    ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ), SmoothBreakdown T u₀ u₁ u ∧
      ∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r →
        Summable (fun n : ℕ => Real.exp (2 * r * ((n : ℝ) + 1) ^ (1 / s : ℝ)) *
          (((n : ℝ) + 1)^2 * coeff u₀ n ^ 2 + coeff u₁ n ^ 2)) := by sorry

/-- Simultaneous Gevrey existence. -/
theorem gevrey_G2 : G2 := by sorry

/-- Existence at each prescribed Gevrey order greater than one. -/
theorem gevrey_G1 : G1 := by sorry

/-- Sharp Gevrey threshold. -/
theorem gevrey_breakdown_iff (s : ℝ) (hs : 0 < s) :
    GevreyBreakdown s ↔ 1 < s := by sorry

/-- Sharp logarithmic threshold. -/
theorem log_breakdown_iff (p : ℝ) : LogBreakdown p ↔ 1 < p := by sorry

/-- A second construction realizes a power rate with one radius for all orders at least three. -/
theorem gevrey_power_clock :
    ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (r : ℝ) (f g : ℝ → ℝ),
      SmoothBreakdown T u₀ u₁ u ∧ 0 < r ∧
      (∀ s : ℝ, 3 ≤ s → GevreyData s r u₀ u₁ ∧
        (∀ t ∈ Ico 0 T, GevreyData s r (u t) (velocity u t)) ∧ GevreyData s r f g) ∧
      (∀ σ : ℝ, 0 < σ → ∃ l > 0, ∃ h > 0, ∀ᶠ t in 𝓝[<] T,
        l * (1 / (T - t)) ^ (6 * σ) ≤ normSq (1/2 + σ) (u t) + normSq σ (velocity u t) ∧
        normSq (1/2 + σ) (u t) + normSq σ (velocity u t) ≤ h * (1 / (T - t)) ^ (6 * σ)) ∧
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      f 0 = 0 ∧ f Real.pi = 0 ∧ g 0 = 0 ∧ g Real.pi = 0 ∧
      (∀ b : ℝ, InDomain b f ∧ InDomain b g) ∧
      (∀ n, Tendsto (fun t => freq n * coeff (u t) n) (𝓝[<] T) (𝓝 (freq n * coeff f n)) ∧
        Tendsto (fun t => coeff (velocity u t) n) (𝓝[<] T) (𝓝 (coeff g n))) ∧
      ∃ D > 0, ∀ t ∈ Ico 0 T, doubledEnergy u t -
        ((∫ y in Ioo 0 Real.pi, g y ^ 2) + strain f + strain f ^ 2 / 2) = D := by sorry

/-- Common positive radius at and above order three. -/
theorem gevrey_three_and_above :
    ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ), SmoothBreakdown T u₀ u₁ u ∧
      ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 3 ≤ s →
        Summable (fun n : ℕ => Real.exp (2 * r * ((n : ℝ) + 1) ^ (1 / s : ℝ)) *
          (((n : ℝ) + 1)^2 * coeff u₀ n ^ 2 + coeff u₁ n ^ 2)) := by sorry

namespace Gevrey.Scale
variable {T t : ℝ} {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

/-- Weighted membership is invariant on any smooth interval. -/
theorem weighted_iff (hu : SmoothSolution u T u₀ u₁) (ht : t ∈ Ico 0 T)
    {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n) :
    WeightedData W (u t) (velocity u t) ↔ WeightedData W u₀ u₁ := by sorry

end Gevrey.Scale

namespace Necessary
open Real

section
attribute [local instance] Kirchhoff.numeralTwo

/-- Squared norm at one additional derivative. -/
def massSq (u : ℝ → ℝ → ℝ) (t : ℝ) :=
  normSq (1/2) (velocity u t) + normSq 1 (u t)

/-- Norm at one additional derivative. -/
def M (u : ℝ → ℝ → ℝ) (t : ℝ) := √(massSq u t)

/-- Integral of the squared norm up to time T-h. -/
def I (T : ℝ) (u : ℝ → ℝ → ℝ) (h : ℝ) := ∫ v in (0:ℝ)..(T-h), massSq u v

/-- Unboundedness on the half-open lifespan. -/
def unbounded (T : ℝ) (u : ℝ → ℝ → ℝ) :=
  ∀ A : ℝ, ∃ t ∈ Ico 0 T, A < M u t

/-- Power for the upper limit of the rescaled norm. -/
def power (s : ℝ) := s / (s - 1)

/-- Power for the lower limit of the rescaled integral. -/
def exponent (s : ℝ) := 2 * power s - 1

/-- Lower bound for the rescaled integral in terms of doubled energy E. -/
def threshold (E s r : ℝ) :=
  (exponent s / E) ^ exponent s * (4*r) ^ (exponent s + 1)

/-- Lower bound for the rescaled logarithm of the integral. -/
def logThreshold (E p r : ℝ) := (2:ℝ)^(p+2) * r / (E * (p-1))

/-- Lower bound for the upper limit of the rescaled logarithm of M. -/
def logPoint (E p r : ℝ) := (8*r / (E * (p-1))) ^ (1 / (p-1) : ℝ)

end

variable {T s p r : ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}

/-- The two-time estimate in physical coordinates, including modes initially zero. -/
theorem two_time_sine (hu : SmoothSolution u T u₀ u₁) {h t : ℝ}
    (hh : 0 < h) (hhT : h < T) (n : ℕ) (ht : t ∈ Ico 0 T) :
    let c := fun v => 1 + strain (u v)
    let b₀ := derivWithin c (Ici 0) 0 / (2 * c 0 * √(c 0))
    let C := √(1 + 2 * doubledEnergy u 0)
    coeff (velocity u t) n ^ 2 + freq n ^ 2 * coeff (u t) n ^ 2 ≤
      C * (coeff u₁ n ^ 2 + freq n ^ 2 * coeff u₀ n ^ 2) *
        exp ((|b₀| + I T u h) / freq n + (C - 1) * freq n * h) := by sorry

/-- The two quantitative necessary bounds at Gevrey order s. -/
theorem growth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hs : 1 < s) (hr : 0 < r) (hw : GevreyData s r u₀ u₁) (hm : unbounded T u) :
    let B := threshold (doubledEnergy u 0) s r
    0 < B ∧
    (∀ b : ℝ, b < B → ∀ᶠ h in 𝓝[>] (0:ℝ), b ≤ h ^ exponent s * I T u h) ∧
    (∀ b : ℝ, b < √(exponent s * B) →
      ∃ᶠ h in 𝓝[>] (0:ℝ), b < h ^ power s * M u (T-h)) := by sorry

/-- The rescaled norm has positive upper limit. -/
theorem positive_limsup (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hs : 1 < s) (hr : 0 < r) (hw : GevreyData s r u₀ u₁) (hm : unbounded T u) :
    ∃ b : ℝ, 0 < b ∧ ∃ᶠ h in 𝓝[>] (0:ℝ), b < h ^ (s / (s-1)) * M u (T-h) := by sorry

/-- For simultaneous data the upper limit dominates every power. -/
theorem every_power (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hw : ∀ s : ℝ, 1 < s → ∃ r : ℝ, 0 < r ∧ GevreyData s r u₀ u₁)
    (hm : unbounded T u) (m : ℝ) (hm' : 0 < m) (b : ℝ) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), b < h ^ m * M u (T-h) := by sorry

/-- The two quantitative necessary bounds at logarithmic order p. -/
theorem log_growth (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hp : 1 < p) (hr : 0 < r) (hw : PhiData p r u₀ u₁) (hm : unbounded T u) :
    let E := doubledEnergy u 0
    0 < logThreshold E p r ∧ 0 < logPoint E p r ∧
    Tendsto (I T u) (𝓝[>] (0:ℝ)) atTop ∧
    (∀ b : ℝ, b < logThreshold E p r →
      ∀ᶠ h in 𝓝[>] (0:ℝ), b ≤ h * (log (I T u h))^(p-1)) ∧
    (∀ b : ℝ, b < logPoint E p r →
      ∃ᶠ h in 𝓝[>] (0:ℝ), b < h ^ (1/(p-1) : ℝ) * log (M u (T-h))) := by sorry

/-- Exclusion of unbounded M at or below logarithmic order one. -/
theorem log_bounded (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hp : p ≤ 1) (hr : 0 < r) (hw : PhiData p r u₀ u₁) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, M u t ≤ C := by sorry

/-- Exclusion for analytic data. -/
theorem analytic_bounded (hu : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (hr : 0 < r) (hw : GevreyData 1 r u₀ u₁) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, M u t ≤ C := by sorry

end Necessary

namespace SineString
attribute [local instance] Kirchhoff.numeralTwo
open Real

/-- The normalized real sine coefficient. -/
def coefficient (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioo 0 π, f x * (√(2 / π) * sin (((n : ℝ) + 1) * x))

/-- The right time derivative at zero and ordinary derivative at positive times. -/
def dt (u : ℝ → ℝ → ℝ) (t x : ℝ) :=
  derivWithin (fun r => u r x) (Ici 0) t

/-- The squared spatial derivative norm. -/
def S (f : ℝ → ℝ) := ∫ x in Ioo 0 π, (deriv f x)^2

/-- Doubled energy of a state. -/
def energy (f g : ℝ → ℝ) := (∫ x in Ioo 0 π, (g x)^2) + S f + (S f)^2 / 2

/-- The unforced classical equation with initial and boundary values. -/
def solution (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 π)) ∧
  (∀ x ∈ Icc 0 π, u 0 x = f x ∧ dt u 0 x = g x) ∧
  (∀ t ∈ Ico 0 T, u t 0 = 0 ∧ u t π = 0) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ Icc 0 π,
    HasDerivWithinAt (fun r => u r x) (dt u t x) (Ici 0) t ∧
    HasDerivWithinAt (fun r => dt u r x) (dt (dt u) t x) (Ici 0) t) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 π,
    HasDerivAt (u t) (deriv (u t) x) x ∧
    HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x) ∧
  (∀ t ∈ Ico 0 T,
    IntegrableOn (fun x => deriv (u t) x ^ 2) (Ioo 0 π) ∧
    IntegrableOn (fun x => dt u t x ^ 2) (Ioo 0 π)) ∧
  (∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 π,
    dt (dt u) t x + (1 + S (u t)) * (-deriv (deriv (u t)) x) = 0)

/-- Finite Gevrey energy. -/
def weighted (s r : ℝ) (f g : ℝ → ℝ) : Prop :=
  Summable (fun n : ℕ => exp (2 * r * ((n : ℝ) + 1) ^ (1 / s : ℝ)) *
    (((n : ℝ) + 1)^2 * coefficient f n ^ 2 + coefficient g n ^ 2))

/-- A squared coefficient after applying a power of A. -/
def powerTerm (b : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  (((n : ℝ) + 1) ^ (2 * b) * coefficient f n)^2

/-- Membership in the power domain. -/
def domain (b : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Ioo 0 π)) ∧ Summable (powerTerm b f)

/-- Squared distance in one energy mode. -/
def distanceTerm (f g : ℝ → ℝ) (a b : ℕ → ℝ) (n : ℕ) :=
  (((n : ℝ) + 1) * coefficient f n - a n)^2 + (coefficient g n - b n)^2

/-- A standalone formulation with the PDE and lifespan comparison written out. -/
def result : Prop :=
  ∃ (T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
    0 < T ∧
    (∀ k : ℕ, domain k f ∧ domain k g) ∧
    (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → weighted s r f g) ∧
    solution T f g u ∧
    (∀ t ∈ Ico 0 T, ∀ b : ℝ, domain b (u t) ∧ domain b (dt u t)) ∧
    (∀ t ∈ Ico 0 T, energy (u t) (dt u t) = energy (u 0) (dt u 0)) ∧
    (∀ (T' : ℝ) (v : ℝ → ℝ → ℝ), solution T' f g v → T' ≤ T ∧
      ∀ t ∈ Ico 0 T, t ∈ Ico 0 T' → ∀ x ∈ Icc 0 π, u t x = v t x ∧ dt u t x = dt v t x) ∧
    (∀ a b : ℕ → ℝ, Summable (fun n => a n ^ 2 + b n ^ 2) →
      (∀ t ∈ Ico 0 T, Summable (distanceTerm (u t) (dt u t) a b)) ∧
      ¬ Tendsto (fun t => ∑' n, distanceTerm (u t) (dt u t) a b n) (𝓝[<] T) (𝓝 0)) ∧
    ∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => (∑' n, powerTerm (1/2 + σ) (u t) n) +
        (∑' n, powerTerm σ (dt u t) n)) (𝓝[<] T) atTop

end SineString

/-- The common-data theorem with the equation and all quantifiers expanded. -/
theorem gevrey_classical : SineString.result := by sorry

end Kirchhoff
