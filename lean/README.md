<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Theorem 1.1 and Lemma 3.1 are proved given cited results and additional geometric hypotheses. The proofs use zero custom Lean axioms. The construction and identification of the geometric data for the restricted three-body problem remain unformalized.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Checked the proofs of all eight Lean statements under their stated hypotheses. | Passed |
| nanoda | Independently checked the proof export for Theorem 1.1. | Passed |
| Comparator | Checked the Lean statement for Theorem 1.1 against the separate challenge. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_lagrange_neck_horseshoes/

<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Collision-Free Chaos Around Both Primaries for Almost Every Mass–Energy Pair Just Above L1 in the Planar Circular Restricted Three-Body Problem

The paper's link is on the [front page of the repository](../README.md). [Version 1](https://doi.org/10.5281/zenodo.25741558) was published on December 29, 2026.

## What is proved

The central argument concerns two families of curves that can travel for arbitrarily long times. Lean shows how to use a compact circle of finite flights to detect their coincidence by a local analytic equation. A proper analytic exceptional set then has area zero. Except at a locally finite set of masses, its energy sections have no accumulation point inside the band. The proof makes no uniform claim about the width of the band.

The [eight statements](Neck/Paper/Statements.lean) include three implications about the selected dynamics and five mathematical results with their displayed mathematical hypotheses.

| Declaration | Scope |
| --- | --- |
| `theorem_1_1` | The exceptional set is exactly the union of the two coincidence sets. Given the inputs below, at every parameter in the band outside that set each chamber contains infinitely many distinct collision-free transverse homoclinic curves. Each chamber together with the periodic orbit contains a compact collision-free invariant set of positive entropy in physical time. |
| `lemma_3_1` | For sections on a compact metric space, near a parameter without a transverse crossing one analytic equation detects coincidence and absence of crossings, given the local sections, the alternative at the reference parameter and the reversible passage formulas. |
| `whole_circle` | On coincident branches, assume contact and local hitting charts, an open chamber containing both circles, the boundary condition, one confined orbit and disjoint circles with the arrival circle outside the outgoing collar. Then the flights are positive and uniformly bounded, stay inside the chamber and give a degree-one analytic circle diffeomorphism. |
| `stable_trace` | In diagonal coordinates at an analytic hyperbolic return, take a transverse analytic chart through a point with sufficiently small contracting coordinate whose forward iterates stay in a chosen ball of sufficiently small radius. The cone inequality gives a local analytic trace. |
| `unstable_graph` | In diagonal coordinates a locally invertible analytic hyperbolic return map has the corresponding backward-orbit graph. |
| `returning_arc` | The angle and sign-changing radius are analytic on the real line. Both passage coefficients are analytic at zero, with positive logarithmic coefficient there. The phase yields transverse crossings at arbitrarily small positive radius. |
| `fixed_masses` | The measure and fiber conclusions hold for a proper locally analytic zero set in a connected open band. |
| `physical_entropy` | A compact suspension with a full binary shift factor for an iterate retains positive entropy after the specified positive change of speed. |

## What is assumed

Theorem 1.1 uses one compact metric space to represent the regularized levels for all parameters and both sides. The cited results and the geometric data enter as explicit theorem hypotheses. The mathematical sources use their own coordinates. Identifying those coordinates and the actual sections, branches and chambers with all the data below is an additional hypothesis of the application.

- `AboveNeck` says that the given set of mass and absolute energy pairs contains a neighborhood just above each first critical energy, as in Liu and Salomão [9, Theorem 1.2]. The other hypotheses specify the available dynamics there. The proof chooses the open band inside that range and makes it symmetric under exchange of the masses.
- `NeckData` gives the periodic orbit in a saddle-center chart, two connected chambers on the bounded Hill component and local section data. An embedded sphere separates the chambers, with the periodic orbit as equator and on the frontier of both. Each primary in the closure of the projected positions fixes the corresponding label. At each fixed mass, horizontal positions on the sphere approach the equilibrium's horizontal coordinate as the excess decreases to zero. Each tail has a set invariant in its chosen time direction. A continuous positive radius strictly decreases along that flow and its outer level is the designated circle. Subannuli bounded away from radius zero are compact. Below the outer level the flow stays in the collar for a short time in both directions. Approach to the periodic orbit is specified in the next hypothesis. The data also specify transverse annuli, a contact form, clocks, finite transports, return tests and a projection to an annulus at a physical connection. Lean proves local uniqueness of the periodic orbit at each parameter, analytic continuation of the chosen finite flights and persistence of transverse crossings.
- `NoncoincidentDynamics` identifies the supplied branch sets by approach to the periodic orbit and eventual presence in the selected chamber, using a physical chart on an open collision-free set. When the branches differ, it assumes infinitely many transverse regularized orbits in that chamber and a return-map horseshoe in the chamber together with the periodic orbit. All of these must lie in the chart domain. This is the alternative of [9, Proposition 11.2] and the construction in its proof, with additional data for intrinsic arcs, the symbolic return map and the chart. Lean obtains physical variations and constructs the invariant set and its positive-entropy physical flow. The computer-assisted estimates of [9] have not been repeated.
- `Examples` gives symmetric transverse examples at one fixed mass below one half for arbitrarily small positive energy excess, as in [10, Theorems A and B] and [1, Theorems 3 and 4 and Remark 5]. It supplies a departing Sun branch, a saddle chart covering the level near the periodic orbit, an exit sign, a nonexpanding stable coordinate vanishing continuously on the orbit, and the action of reversal on the outgoing axis. For the selected mass `m`, reversal fixes a positive diagonal point at angle zero whose horizontal coordinate belongs to `[a,m)`. The fixed number `a` is strictly between the inner equilibrium and the Sun at `m` in the source axes. At each such example in the range and at its mirror, each dividing sphere has its own coordinate map. On that sphere the product has zero derivative along the field. Where the product is nonnegative on the sphere, the coordinate differential maps energy-level tangents onto the coordinate plane. Where the coordinate pair is nonzero on the sphere, every level tangent splits into a tangent to the sphere and a flow component. Lean proves separation from the spheres, constructs a path on the energy level toward the Sun and proves the chamber labels, reversal and half-turn arguments.

Lemma 3.1 uses a compact metric model and the regularized transverse alternative at the reference parameter and the local reversible passage formulas of [8, §6] at nearby parameters, with changes of coordinates and time. It permits collisions in the middle of a connection. The whole-circle result takes section, contact and chamber boundary data and one orbit in the chamber on the common branch. It does not require a family of flight times as input.

## Scope of the application

The cited results and the simultaneous geometric realization described above are not formalized. In particular the proof does not construct the underlying foliation, the charts satisfying the return tests, the contact and projection data, the horseshoe in the stated coordinates or the source examples and their exit geometry from the Hamiltonian alone. The [guide](WHAT_TO_READ.md) identifies the sources and explains the proofs. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) gives the source lines.

The exceptional set may be empty. The result allows accumulation at either edge of a vertical section. The entropy conclusion concerns topological entropy, with no assertion about metric entropy or positive volume.

## How to verify

Install [Lean with elan](https://lean-lang.org/install/) and Python 3, then run the following in this directory.

```bash
bash scripts/check.sh
```

A successful run ends with `PASS Build, source scan and mapped declaration audit.` See [AUDIT.md](AUDIT.md) for the dependency report and the following command to compare the single main statement in this copy.

```bash
lake --no-cache comparator --config=comparator.json
```

The comparison includes Theorem 1.1 only. Lemma 3.1 and the other six supporting results remain in the library. The challenge is [RegistryChallenge.lean](RegistryChallenge.lean), and [RegistrySolution.lean](RegistrySolution.lean) imports the proofs.

Copyright (C) Dave Goel 2026–now. Licensed under CC-BY-NC-SA-4.0. See [LICENSE](../LICENSE).
