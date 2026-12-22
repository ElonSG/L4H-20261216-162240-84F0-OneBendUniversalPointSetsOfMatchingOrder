# Complete local proof checkpoint for 84F0

This branch preserves the independently checked mathematical source for the admitted proposition, pending integration into the official proof submission route. It does not alter the admitted target, its environment, or the official checker.

- Frozen baseline: `222c809fa7c5dc3337995337edeaf426aa7655e5`
- Frozen target SHA-256: `3ea9379a1d4375bcf72c226e8b1a6a4feb123af5e3dd6fae3b502585b3906c71`
- Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Entry point: [source/Solution.lean](source/Solution.lean).

## Argument

The construction uses a marked two-page book layout with one distinct mark in the spine interval of each edge. The insertion schedule is obtained from a canonical ordering of a near-triangulation. A maximal planar-map supergraph of a connected plane graph is two-connected by chord insertion between consecutive neighbours of any vertex. The Euler formula for the straight-line angular rotation connects the admitted straight drawing to this map model. For nonconnected graphs, each component is labeled and drawn independently; their marked layouts occupy disjoint ordered intervals of integer ranks. A single spacing bound for every labeled planar graph of a fixed order then gives a common set of exactly that order of parabolic sites and the one-bend edge paths.

The new main exact results are `MonotoneBook.marked_connected_straight` in RotationBridge, `MonotoneBook.marked_all_straight` and `MonotoneBook.exact_universal` in Components, and `wishpool_solution` in Solution.

## Source and credit

* Hazel Everett, Sylvain Lazard, Giuseppe Liotta and Stephen Wismath, [Small Universal Point Sets for Planar Graphs](https://doi.org/10.1007/s00454-009-9149-3), Theorems 1 and 3. The book layout and coordinate construction follow this line of work.
* The [prior public discussion](https://github.com/lean4human/L4H-20261216-162240-84F0-OneBendUniversalPointSetsOfMatchingOrder/issues/2) identified the missing planar-graph-to-book-layout bridge (nwnwnw413) and developed the coordinate and canonical-order approach (ElonSG). The present source reconstructs and checks the whole bridge and geometry; the later explicit linear-bit-length site improvement by AlyciaBHZ is separate.
* David Eppstein, Michael T. Goodrich and Abraham M. Illickan, [Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves with Bounded Curvature](https://arxiv.org/abs/2410.12083). We extracted the canonical-ordering definition and adapted the canonical peeling and near-triangulation proof from the [Apache-2.0 formal-papers-2024 Lean source](https://github.com/google-deepmind/formal-papers-2024/tree/ddfd8d4fc6153b3db68d4d48a269a10cba85e6a3/arxiv/2410.12083/Papers/arxiv_2410_12083). The extraction omits the unrelated global Kuratowski route, retaining source attribution. The original authors are credited for the underlying paper, and the formal-papers contributors for its Lean formalization.
* PaperLib at [73c76b4ba5589d4214cc55baeacc7d3984d29c86](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86) and TauCeti at [d91980bdc255e6e50506be147ad9bcb88eb9fcc0](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) supply the source dependency closure. Their original notices remain in the Lean files, and license texts are in [licenses](licenses). The [manifest](source-manifest.json) identifies every dependency, original digest and adapted digest. Adaptations address Lean/Mathlib 4.35 API names, tactic changes and the colliding independently defined dart involution. The two involutions are identified by definitional equality in RotationBridge.

Original research contributions are licensed under CC BY 4.0. Incorporated third-party Lean source retains the upstream Apache-2.0 license and existing notices.

## Reproduce

Use the pinned topic's prepared Mathlib environment to obtain its Lean search path. Run from this directory with no preexisting output directory:

```sh
python3 replay.py --lean-path "$(cd /path/to/pinned/proposition/ && lake env printenv LEAN_PATH)" --output /tmp/one-bend-replay
```

The replay rebuilds each local module with Lean's standard checks, trust zero and warnings as errors, in dependency order. The final printed test is the axiom closure of `wishpool_solution`. The repository's official proof-only CI and second kernel have their own rules and remain a separate delivery step.
