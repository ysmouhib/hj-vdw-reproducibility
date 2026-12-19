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
import HJBounds.TwoSidedBlowUp
import HJBounds.CyclicArcBlowUp
import HJBounds.OffDiagonalHJ
import HJBounds.CollapseAndBracketTheory
import HJBounds.HypergraphRamseyAndSlicePotts
import HJBounds.BoundaryAndDichotomyTheorems
import HJBounds.KummerAndParityTheorems
import HJBounds.BreakthroughsFormal
import HJBounds.ChainParityTheorem
import HJBounds.ZetaAndPrimePowerShells
import HJBounds.HJ42ExactAttack
import HJBounds.AsymptoticDHJFocusing
import HJBounds.AsymptoticSubspaceFocusing
import HJBounds.AsymptoticHalfSpaceCylinder
import HJBounds.AsymptoticTorusLift
import HJBounds.AsymptoticExplicitRankin
import HJBounds.AsymptoticSharpnessAndModular
import HJBounds.Round10Breakthroughs
import HJBounds.HJ42ForcingRules
import HJBounds.HJ42StructureAndRankTheorems
import HJBounds.HJ42ZeroSatKappaSym17
import HJBounds.HJGeneralForcingAndAnalogues
import HJBounds.HJDeepForcingFronts
import HJBounds.ForcingGrammarTheorems

/-!
# HJBounds (Pure Kernel Core Library)

Root module importing all 38 pure-kernel Lean 4.35.0 modules:
  * ZERO `sorry`
  * ZERO `native_decide` (`Lean.ofReduceBool` absent from all `#print axioms` traces)
  * ZERO custom axioms (pure Lean 4 standard library, zero Mathlib dependency)

For optional `native_decide` verification of the 23 large-prime `m`-fold cyclic zippers
(Conditions (Z) and (G), plus negative control) and 55 higher power-residue polychromatic
blocks (`t = 6..22`, `h = 3..9`), see `HJBounds.AlgebraicCertificates`.
-/
