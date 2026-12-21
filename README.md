# Three-time Bloch measurement probabilities and exact NSIT differences

## Original statement

For the qubit model of Appendix A, the actual sequential measurement probabilities agree with the displayed Markov product and the corresponding one- and two-time formulas. With $u=R_1\hat z$, $t=R_1n_\perp$, $r=R_1 n$, $w=R_2^T\hat z$, the four NSIT differences are exactly Equations A2 through A5. Condition B holds if and only if the longitudinal component of $t$ vanishes.

## Source or original work

Francesco Carli, Dario Melegari, Paolo Solinas, Three-Time Predictability and Quantum Random Number Generators, arXiv:2612.31219v1 (December 18, 2026). Page 11, Appendix A, subsection 2, Lemma A.1 and Equations A1 through A5.

## Definitions and assumptions

A qubit initially has a real three-dimensional Bloch vector of norm at most one. Its first rotation is a real orthogonal three-by-three matrix of determinant one. The last measurement after the second rotation is described by a unit readout vector, a real bias and a nonnegative visibility with sum of absolute bias and visibility at most one. The first two measurements are ideal projective measurements in the z direction. All outcomes are binary, with Bool true representing the positive sign. The state is uncorrelated with other systems and induction is implemented by the sequential Born-rule probabilities.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Appendix A. Proof and saturation of the three-time min-entropy bound

https://arxiv.org/pdf/2612.31219v1

Paper 6b298be0003f8976b915f552 / 5 / three-time-bound-appendix

SHA-256: 2f7be92622ad8f72ddd62ba5bd707d07142ae897d0eb6dd69e9c339e865243e0

Page 11, Appendix A, subsection 2, Lemma A.1 and Equations A1 through A5

the sequence of outcomes is a Markov chain
