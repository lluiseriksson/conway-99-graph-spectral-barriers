# Conway's 99-Graph Problem: Spectral & Algebraic Divisibility Barriers

Constructive `Init`-only Lean 4.36.0 (`0 sorryAx`, `0 Classical.choice`, `0 Mathlib`, `-DwarningAsError=true`) and AST-pure exact-$\mathbb{Z}/\mathbb{Q}$ (`0` floats, `0 ast.Div`) formalization and computational verification for **Conway's 99-Graph Problem** (`Conway99Graph.conway99Graph`, reduction leaf `Conway99Graph.conway99Graph.R1.H2.R1.H2`).

## Core Results

1. **Constructive Conway–Berlekamp–Seidel $63$-Divisor Classification (`Conway99Spectral.lean`):**
   - Two-path counting $k(k-2) = 2(v - k - 1)$ forces $k = 2t$ even (`srg_degree_even`) and $v = 2t^2 + 1$.
   - Conference graphs force $t = 2, k = 4, v = 9$ (`srg_conference_unique_v9`, $K_3 \square K_3$).
   - Discriminant $8t - 7 = m^2$ yields the exact identity $64t(t-2) = m^2(m^2 - 2) - 63$ (`sixty_four_mul_t_t_sub_two`), forcing $m \mid 63$ (`srg_multiplicity_forces_dvd_63`), restricting all surviving $\mathrm{srg}(v,k,1,2)$ orders to $v \in \{3, 9, 99, 243, 6273, 494019\}$.
2. **Complete $\mathbb{F}_3^5$ Ternary Golay & Delsarte Duality (`C02`, `C12`):**
   - Exact construction of $\mathrm{srg}(243, 22, 1, 2)$ from the `[11, 6, 5]_3` ternary Golay code, exhausting all $29,403$ vertex pairs (`λ = 1`, `μ = 2`) and matching `[11, 5, 6]_3` dual weights `(1, 132, 110)` to eigenvalue multiplicities.
3. **`R1.H2.R1.H2` (`|E| = 691`, Deficit `4`) Local Obstructions (`C03`, `C05`, `C09`–`C11`):**
   - Universal proof that any vertex of degree $14 - \delta$ ($\delta \ge 1$) obeys $(14 - \delta)\cdot 13 < 2(84 + \delta)$ with gap $15\delta - 14 \ge 1$ (`r1_h2_supply_lt_demand`), capping triangles at $230 < 231$ (`conway99_691_triangle_cap`).
   - Exhaustive $\mathbb{Z}_{11}$-circulant orbit ceiling ($\deg_{\mathrm{orb}} \le 2$), exact edge-shell decomposition ($21 + 168 + 504 = 693$), Hoffman coclique bound $\alpha \le 22$, and deterministic $N[0] + N_2(0)$ completion gap.
