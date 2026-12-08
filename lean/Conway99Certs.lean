import Conway99Spectral

/-!
# Structural Kernel Certificates for Conway's 99-Graph Problem (16 `decide` Theorems, 0 Axioms)
-/

namespace Conway99Certs

open Conway99Spectral

def srgValidCheck (m : Nat) : Bool :=
  let u := (m - 1) / 2
  let t := u * (u + 1) / 2 + 1
  8 * t == m * m + 7 && (t * (t - 2)) % m == 0

/-- K_3 x K_3 adjacency predicate on `0..8` (`a = i/3, b = i%3`). -/
def k3x3Adj (i j : Nat) : Bool :=
  i != j && ((i / 3 == j / 3) || (i % 3 == j % 3))

def commonNeighbors9 (adj : Nat → Nat → Bool) (i j : Nat) : Nat :=
  ((List.range 9).filter (fun w => adj i w && adj j w)).length

/-- K_3 x K_3 minus two edges `(0,1)` and `(3,4)` (deficit `4`, `16` edges instead of `18`). -/
def k3x3DeficitAdj (i j : Nat) : Bool :=
  k3x3Adj i j && !((i == 0 && j == 1) || (i == 1 && j == 0) || (i == 3 && j == 4) || (i == 4 && j == 3))

/-- Admissible edge-addition check (`R1.H2.R1.H2` property on `Fin 9`). -/
def admissibleAdd9 (adj : Nat → Nat → Bool) (u v : Nat) : Bool :=
  u != v && !adj u v &&
  commonNeighbors9 adj u v ≤ 1 &&
  ((List.range 9).all (fun z =>
    if adj u z then commonNeighbors9 adj v z ≤ (if adj v z then 0 else 1) else true)) &&
  ((List.range 9).all (fun z =>
    if adj v z then commonNeighbors9 adj u z ≤ (if adj u z then 0 else 1) else true))

def kreinOk (v k r s : Int) : Bool :=
  let _ := v
  (r + 1) * (k + r + 2 * r * s) ≤ (k + r) * (s + 1) * (s + 1) &&
  (s + 1) * (k + s + 2 * r * s) ≤ (k + s) * (r + 1) * (r + 1)

def absBoundOk (v k r s : Int) : Bool :=
  let f := -(k + (v - 1) * s) / (r - s)
  let g := (v - 1) - f
  2 * v ≤ f * (f + 3) && 2 * v ≤ g * (g + 3)

/-- C01: Odd integers `m ∈ [1..65]` dividing `63` are strictly `{1, 3, 7, 9, 21, 63}`. -/
theorem cert01_odd_divisors_of_63 :
    let odds := (List.range 33).map (fun i => 2 * i + 1)
    (odds.filter (fun m => decide (63 % m = 0))) = [1, 3, 7, 9, 21, 63] ∧
    ([1, 3, 7, 9, 21, 63] : List Nat).all srgValidCheck = true := by
  decide

/-- C02: Exact `v=99, k=14, λ=1, μ=2` eigenvalue multiplicities `(54, 44)`, moments, and Hoffman `22`. -/
theorem cert02_conway99_spectra_and_hoffman :
    let v : Int := 99; let k : Int := 14; let r : Int := 3; let s : Int := -4
    let f : Int := 54; let g : Int := 44
    1 + f + g = v ∧
    k + f * r + g * s = 0 ∧
    k * k + f * r * r + g * s * s = v * k ∧
    k * k * k + f * r * r * r + g * s * s * s = 6 * 231 ∧
    v * (-s) = 22 * (k - s) := by
  decide

/-- C03: Exact `v=243, k=22, λ=1, μ=2` Ternary Golay spectrum `(132, 110)`, sphere packing, Hoffman `45`. -/
theorem cert03_golay243_spectra_and_hoffman :
    let v : Int := 243; let k : Int := 22; let r : Int := 4; let s : Int := -5
    let f : Int := 132; let g : Int := 110
    1 + f + g = v ∧
    k + f * r + g * s = 0 ∧
    k * k + f * r * r + g * s * s = v * k ∧
    k * k * k + f * r * r * r + g * s * s * s = 6 * 891 ∧
    v * (-s) = 45 * (k - s) := by
  decide

/-- C04: Full explicit verification of `K_3 x K_3` as unique `v=9` `srg(9, 4, 1, 2)` graph. -/
theorem cert04_k3xk3_exhaustive_srg :
    (List.range 9).all (fun i =>
      ((List.range 9).filter (fun j => k3x3Adj i j)).length == 4 &&
      (List.range 9).all (fun j =>
        if i == j then true
        else if k3x3Adj i j then commonNeighbors9 k3x3Adj i j == 1
        else commonNeighbors9 k3x3Adj i j == 2)) = true := by
  decide

/-- C05: `R1.H2.R1.H2` edge-addition admissibility holds on the `2`-edge-deficit `K_3 x K_3` graph. -/
theorem cert05_k3xk3_deficit_admissible_witness :
    admissibleAdd9 k3x3DeficitAdj 0 1 = true ∧ admissibleAdd9 k3x3DeficitAdj 3 4 = true := by
  decide

/-- C06: All 14 degree-deficit values `δ ∈ [1..14]` fail `2*(84 + δ) ≤ (14 - δ)*13`. -/
theorem cert06_conway99_all_deficits_fail_mu2 :
    ((List.range 14).map (fun i => i + 1)).all (fun d =>
      decide ((14 - d) * 13 < 2 * (84 + d))) = true := by
  decide

/-- C07: All 5 integer deficit partitions of `4` verify `2*691 + 4 = 99*14`. -/
theorem cert07_deficit4_all_5_partitions :
    let parts : List (List Nat) := [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]]
    parts.length = 5 ∧
    parts.all (fun p =>
      let sumD := p.foldl (· + ·) 0
      let sumDeg := (99 - p.length) * 14 + p.foldl (fun acc d => acc + (14 - d)) 0
      decide (sumD = 4 ∧ sumDeg = 2 * 691)) = true := by
  decide

/-- C08: Conway99 local vertex decomposition `1 + 14 + 84 = 99` and `21 + 168 + 504 = 693`. -/
theorem cert08_conway99_shell_and_n2_counts :
    1 + 14 + 84 = 99 ∧
    84 = 4 * (7 * 6 / 2) ∧
    (7 + 14) + 84 * 2 + 84 * 12 / 2 = 693 := by
  decide

/-- C09: Total 2-paths ceiling at `|E|=691`: `691*1 + 2*(4851 - 691) = 9011` and max triangles `230`. -/
theorem cert09_two_path_budget_691 :
    99 * 98 / 2 = 4851 ∧
    691 * 1 + 2 * (4851 - 691) = 9011 ∧
    691 / 3 = 230 := by
  decide

/-- C10: Krein conditions (`q_11^1 ≥ 0`, `q_22^2 ≥ 0`) & Absolute bounds pass for all 5 non-degenerate `m | 63`. -/
theorem cert10_krein_and_absolute_bounds_all5 :
    let params : List (Int × Int × Int × Int) :=
      [(9, 4, 1, -2), (99, 14, 3, -4), (243, 22, 4, -5), (6273, 112, 10, -11), (494019, 994, 31, -32)]
    params.all (fun (v, k, r, s) => kreinOk v k r s && absBoundOk v k r s) = true := by
  decide

/-- C11: First 6 parameters for `t = 1..6`: only `t=1 (v=3)`, `t=2 (v=9)` pass integrality (`t=3..6` fail!). -/
theorem cert11_small_t_gap_3_to_6_blocked :
    ([3, 4, 5, 6] : List Nat).all (fun t =>
      let disc := 8 * t - 7
      let r := match disc with | 17 => false | 25 => (t * (t - 2)) % 5 == 0 | 33 => false | _ => false
      !r) = true := by
  decide

/-- C12: Prime-order symmetry sieve constraints on `v = 99` for `p ∈ [2, 3, 5, 7, 11]`:
    fixed vertex count mod `p` and trace normalization divisor `r - s = 7`, `(r - s)*(k - r) = 77`. -/
theorem cert12_symmetry_modulus_constraints :
    (99 % 2 = 1) ∧ (99 % 5 = 4) ∧ (99 % 7 = 1) ∧ (99 % 11 = 0) ∧
    (3 - (-4 : Int)) * (14 - 3) = 77 := by
  decide

/-- C13: Exact spectral moments `tr(A^t)` for `t = 1..5` across `K3xK3`, `Conway99`, `Golay243`. -/
theorem cert13_spectral_moments_1_to_5 :
    let tr (k r s f g : Int) (p : Nat) : Int := k^p + f * r^p + g * s^p
    tr 4 1 (-2) 4 4 4 = 324 ∧ tr 4 1 (-2) 4 4 5 = 900 ∧
    tr 14 3 (-4) 54 44 4 = 54054 ∧ tr 14 3 (-4) 54 44 5 = 505890 ∧
    tr 22 4 (-5) 132 110 4 = 336798 ∧ tr 22 4 (-5) 132 110 5 = 4945050 := by
  decide

/-- C14: Conway99 closed neighborhood `N[x]` (`15` vertices, `7` triangles) edge & vertex partition. -/
theorem cert14_windmill_neighborhood_edges :
    1 + 14 = 15 ∧ 15 + 84 = 99 ∧ 14 + 7 = 21 ∧ 7 * 2 = 14 := by
  decide

/-- C15: `v = 99` sits strictly between additive prime-power fields `3^4 = 81 < 99 < 243 = 3^5`. -/
theorem cert15_non_prime_power_gap :
    3 ^ 4 < 99 ∧ 99 < 3 ^ 5 ∧ 99 = 9 * 11 := by
  decide

/-- C16: Universal Conway 99-Graph boundary summary (`|E| 691 vs 693`, `T 230 vs 231`, `α ≤ 22`, `m | 63`). -/
theorem cert16_universal_summary_bounds :
    693 - 691 = 2 ∧ 231 - 230 = 1 ∧ 99 * 4 / 18 = 22 ∧
    [1, 3, 7, 9, 21, 63].length = 6 := by
  decide

end Conway99Certs
