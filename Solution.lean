module

public import Kirchhoff.Blowup

/-!
# Classical blow-up for the unforced Dirichlet string

The imported module proves `Kirchhoff.classical_blowup` from the finite
connections and the passage to the classical equation. The following
check uses the exact proposition compared with the separate challenge.
-/

example : Kirchhoff.ClassicalBlowup := Kirchhoff.classical_blowup
