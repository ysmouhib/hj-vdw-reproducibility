import HJBounds.Basic
import HJBounds.LavrovParity
import HJBounds.SOSQuartic
import HJBounds.SpectralBridge
import HJBounds.SimplexReweight
import HJBounds.EquivariantAlgebra
import HJBounds.Witnesses
import HJBounds.HJ3rRecursion
import HJBounds.RadixAndBlowUp
import HJBounds.SymmetricT2Parity
import HJBounds.ExactFejerKappaAll
import HJBounds.HarmonicGapFrame

/-!
# HJBounds (Pure Kernel Core Library)

Root module importing all 12 pure-kernel Lean 4.35.0 modules:
  * ZERO `sorry`
  * ZERO `native_decide` (`Lean.ofReduceBool` absent from all `#print axioms` traces)
  * ZERO custom axioms (pure Lean 4 standard library, zero Mathlib dependency)

For optional `native_decide` verification of the 16 large-prime `m`-fold cyclic zippers
(Conditions (Z) and (G), plus negative control) and 4 higher polychromatic blocks,
see `HJBounds.AlgebraicCertificates`.
-/
