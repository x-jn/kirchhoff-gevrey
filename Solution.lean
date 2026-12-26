module

public import Kirchhoff.Gevrey.Necessary
public import Kirchhoff.Blowup
public import Kirchhoff.Gevrey.Main
public import Kirchhoff.Gevrey.Headline
public import Kirchhoff.Gevrey.PowerHeadline
public import Kirchhoff.Gevrey.TwoTimeSine

/-!
# Physical blowup for all Gevrey orders above one
-/

example : ∃ T u₀ u₁ u, Kirchhoff.SmoothBreakdown T u₀ u₁ u ∧
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 3 ≤ s → Kirchhoff.GevreyData s r u₀ u₁ :=
  Kirchhoff.gevrey_three_and_above

example : Kirchhoff.SineString.result := Kirchhoff.gevrey_classical
