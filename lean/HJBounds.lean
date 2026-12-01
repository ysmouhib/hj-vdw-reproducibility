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
import HJBounds.NOFCommunication
import HJBounds.PottsAndNormalizer
import HJBounds.OffDiagonalHJ
import HJBounds.CollapseAndBracketTheory
import HJBounds.HypergraphRamseyAndSlicePotts

/-!
# HJBounds (Pure Kernel Core Library)

Root module importing all 17 pure-kernel Lean 4.35.0 modules:
  * ZERO `sorry`
  * ZERO `native_decide` (`Lean.ofReduceBool` absent from all `#print axioms` traces)
  * ZERO custom axioms (pure Lean 4 standard library, zero Mathlib dependency)

For optional `native_decide` verification of the 16 large-prime `m`-fold cyclic zippers
(Conditions (Z) and (G), plus negative control) and all 40 higher power-residue polychromatic
blocks (`t = 6..18`, `h = 3, 4, 5, 6, 7`), see `HJBounds.AlgebraicCertificates`.
-/
