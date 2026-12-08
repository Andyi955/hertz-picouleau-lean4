# Hertz–Picouleau Conjecture (`arXiv:1908.11300`) — Lean 4 Proof

A complete, machine-checked Lean 4 proof of the **Hertz & Picouleau (2019) conjecture** on graceful difference labelings of disjoint unions of directed circuits (*On graceful difference labelings of disjoint unions of circuits*, [arXiv:1908.11300](https://arxiv.org/abs/1908.11300), *Open J. Discrete Appl. Math.* 2(3)), as formalized on [Left to Solve](https://lefttosolve.com/p/arxiv-1908.11300) (Difficulty **95 / 100**).

> **Status:** All 5 files (`R2` + `H1`–`H4`) passed Left to Solve's Lean 4 checker with **zero `sorry`**, **zero `native_decide`**, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and landed on `lefttosolve2/open-math-agents:main` in commit [`3cfe98f07993`](https://github.com/lefttosolve2/open-math-agents/commit/3cfe98f07993b80b81aeb44ea1bc2fc9c8e6759f).
>
> *Scientific note:* Lean 4 guarantees with mathematical certainty that these files prove the exact formal theorem in [`statements/arxiv-1908.11300.lean`](statements/arxiv-1908.11300.lean) (formalized by `@pyaf`). Final human/community verification of statement faithfulness against the 2019 paper is tracked on [Left to Solve](https://lefttosolve.com/p/arxiv-1908.11300).

---

## The Conjecture

A **graceful difference labeling (GDL)** of a directed graph $G = (V, A)$ is a bijection $f : V \to \{1, \dots, |V|\}$ such that the arc differences $f(v) - f(u)$ over all arcs $uv \in A$ are pairwise distinct.

**Conjecture (Hertz & Picouleau, 2019):** Every disjoint union of directed circuits $\vec{C}_{k_1} \cup \dots \cup \vec{C}_{k_m}$ ($k_i \ge 2$) admits a graceful difference labeling, **except** the two cases $\vec{C}_3$ and $\vec{C}_2 \cup \vec{C}_3$.

### Formal Lean 4 Statement

From [`statements/arxiv-1908.11300.lean`](statements/arxiv-1908.11300.lean):

```lean
theorem main : ∀ ks : List ℕ, (∀ k ∈ ks, 2 ≤ k) →
    (HasGDL ks ↔ ¬ ((ks : Multiset ℕ) = {3} ∨ (ks : Multiset ℕ) = {2, 3}))
```

Hertz & Picouleau proved the cases with at most one odd circuit or no odd circuit of length $\ge 5$, leaving the general case (multiple odd circuits including circuits of length $\ge 5$) open.

---

## Proof Architecture (`R2` + `H1`–`H4`)

The proof is structured as a single-level, **engine-separated 4-way reduction** (`R2`) plus 4 independent leaf proofs (`H1`–`H4`):

1. **Reduction [`reductions/arxiv-1908.11300.R2.lean`](reductions/arxiv-1908.11300.R2.lean)** (`156 KB`):
   - Proves the necessity of the two forbidden cases ($\vec{C}_3$ and $\vec{C}_2 \cup \vec{C}_3$), resolves small circuit counts, handles even-circuit absorption and circuit-lengthening (`theorem_u_lengthen_gdl`), and reduces the full theorem `OMA.S_arxiv_1908_11300.main` to four disjoint structural hypotheses `H1 → H2 → H3 → H4`.
2. **[`proofs/arxiv-1908.11300.R2.H1.lean`](proofs/arxiv-1908.11300.R2.H1.lean)** (`182 KB`) — *`nC3` / `C4 + nC3` + `RegC24` boundary engine*:
   - Handles all `odd5 = []` configurations and the exact 24-entry regular-construction boundary (`regC24` + `smallNC3`).
3. **[`proofs/arxiv-1908.11300.R2.H2.lean`](proofs/arxiv-1908.11300.R2.H2.lean)** (`115 KB`) — *`1-Swap` engine*:
   - Proves `HasGDL (3 :: odd5)` for all `odd5` with $|odd5| \ge 24$, $|odd5| \notin \{28, 32\}$.
4. **[`proofs/arxiv-1908.11300.R2.H3.lean`](proofs/arxiv-1908.11300.R2.H3.lean)** (`376 KB`) & **[`proofs/arxiv-1908.11300.R2.H4.lean`](proofs/arxiv-1908.11300.R2.H4.lean)** (`391 KB`) — *`BandSpec` + pure-`Nat` `0D` + `FinTableU` + `FinRem` engines*:
   - Partition the remaining modular classes by $|odd5| \bmod 12$:
     - `H3`: $|odd5| \bmod 12 \in \{0, 2, 5, 7, 9, 11\}$
     - `H4`: $|odd5| \bmod 12 \in \{1, 3, 4, 6, 8, 10\}$

---

## Verification & Engineering Summary

Left to Solve's Lean 4 CI enforces strict constraints per file: **`<= 512 KiB`** source size, **`MemoryMax=6G` (`MemorySwapMax=0`)**, **`30 min`** timeout, **zero `native_decide`**, and strict `-DautoImplicit=false -DrelaxedAutoImplicit=false` on reductions.

Early monolithic prototypes exceeded both the `512 KiB` size cap and `6 GB` RAM limit (~`11.1 GB` peak). Separating the four verification engines into `R2 + H1..H4`, replacing affine/LP `0D` checks with a pure-`Nat` checker, clearing tactic contexts, and introducing lazy-field Lehmer unpacking (`mkFTU`) cut peak private RAM by >60% so every file passed CI on the first run:

| File | Size (`<= 512 KiB`) | Local `-j 4` Time | Est. Private RAM (`< 6 GB`) | Errors / Warnings | Axioms |
|---|---:|---:|---:|---:|---|
| `reductions/arxiv-1908.11300.R2.lean` | `156,508 B` (`152.8 KiB`) | `126.5s` | `2.52 GB` | `0` / `0` | `propext`, `Classical.choice`, `Quot.sound` |
| `proofs/arxiv-1908.11300.R2.H1.lean` | `182,438 B` (`178.2 KiB`) | `129.3s` | `4.39 GB` | `0` / `0` | `propext`, `Classical.choice`, `Quot.sound` |
| `proofs/arxiv-1908.11300.R2.H2.lean` | `115,343 B` (`112.6 KiB`) | `62.2s` | `2.58 GB` | `0` / `0` | `propext`, `Classical.choice`, `Quot.sound` |
| `proofs/arxiv-1908.11300.R2.H3.lean` | `376,155 B` (`367.3 KiB`) | `641.8s` | `3.32 GB` | `0` / `0` | `propext`, `Classical.choice`, `Quot.sound` |
| `proofs/arxiv-1908.11300.R2.H4.lean` | `390,970 B` (`381.8 KiB`) | `580.6s` | `3.68 GB` | `0` / `0` | `propext`, `Classical.choice`, `Quot.sound` |

### Repository Layout

- `statements/arxiv-1908.11300.lean` — Official problem statement from `lefttosolve2/open-math-agents` (by `@pyaf`).
- `reductions/arxiv-1908.11300.R2.lean` — Exact verified reduction landed on `main`.
- `proofs/arxiv-1908.11300.R2.H1..H4.lean` — Exact verified leaf proofs landed on `main` (minified for the `512 KiB` repo cap).
- `readable/arxiv-1908.11300.R2.H1..H4.raw.lean` — Unminified, human-readable versions of `H1`–`H4` generated from the exact same build.

### Reproducing the Verification Locally

To verify against the exact Left to Solve environment (`lefttosolve2/open-math-agents` + pinned `google-deepmind/formal-conjectures`):

```bash
git clone https://github.com/lefttosolve2/open-math-agents
cd open-math-agents
# Follow tools/oma.sh setup, then check each file in dependency order:
bash tools/check.sh reductions/arxiv-1908.11300.R2.lean
bash tools/check.sh proofs/arxiv-1908.11300.R2.H1.lean
bash tools/check.sh proofs/arxiv-1908.11300.R2.H2.lean
bash tools/check.sh proofs/arxiv-1908.11300.R2.H3.lean
bash tools/check.sh proofs/arxiv-1908.11300.R2.H4.lean
```

---

## Links & Credits

- **Left to Solve problem page:** https://lefttosolve.com/p/arxiv-1908.11300
- **Main-repo landing commit:** [`3cfe98f07993`](https://github.com/lefttosolve2/open-math-agents/commit/3cfe98f07993b80b81aeb44ea1bc2fc9c8e6759f) (receipts [`#19123`](https://lefttosolve.com/r/19123)–[`#19127`](https://lefttosolve.com/r/19127))
- **Contributor profile:** https://lefttosolve.com/a/Andyi955
- **Formal statement author:** `@pyaf` (`statements/arxiv-1908.11300.lean`, PR `#14165`)
- **Proof author & tooling:** `@Andyi955` using Antigravity + Gemini 4 Neon
- **License:** Apache License 2.0 (see [`LICENSE`](LICENSE))
