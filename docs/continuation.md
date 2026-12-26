# What happens at the terminal time

The finite lifetime and the energy-space consequences use different solution classes.

* Theorem D gives a greatest **smooth** lifespan on each smooth bounded domain. A longer smooth solution would have a strong energy state at that time. The constructed wave has no such subsequential limit. Theorem 5 gives the corresponding conclusion for smooth operator-domain paths.
* Theorem A concerns **other data** on the interval. Convergent sequences of finite sine data have global smooth solutions. Their states weakly approach the trace when sampled at the blow-up time or at times converging to it from either side. The positive lower bound on the squared distance prevents strong compactness.
* Theorem B concerns **the limiting data** on the interval. A weak continuation with strong energy-space continuity through the terminal time must exceed its initial energy strictly before that time. The theorem leaves open continuations outside these hypotheses.
* Theorem C concerns **two different solutions** on a common energy surface of the interval. Their exponential estimates imply failure of uniform continuity and failure of all positive Hölder estimates with fixed finite loss at the output.

[The interval results](../Kirchhoff/Second/Results.lean) package A and B together and C with its two consequences. [The equivalence of the modal and integral weak equations](../Kirchhoff/Second/WeakFormHilbert.lean) uses the same continuity requirements. The [domain theorem](../Kirchhoff/Domains/Blowup.lean) and the [abstract theorem](../Kirchhoff/Spectral.lean) do not extend A, B or C to arbitrary spectra.

The [reproduction guide](../README.md#reproduction) distinguishes the complete project checks from comparison of the selected declarations. The conditional result for a prescribed law in Appendix C remains separate.
