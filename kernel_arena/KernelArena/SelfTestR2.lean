/-
Rung 2 polynomial container (`WAnima` / `NuAnima`) self-test suite.
Zero `partial`, zero `sorry`, zero `axiom`.
-/
import KernelArena.AST
import KernelArena.SHA256
import KernelArena.Arena
import KernelArena.Check

namespace KernelArena
namespace SelfTestR2

private def sealCert (c : Cert) : Cert :=
  let flags := Arena.computeStrataFlags c.nodes c.goalTypeNode c.proofTermNode
  let base := { c with strataFlags := flags }
  { base with sha256Arena := SHA256.sha256Hex (Arena.canonicalArenaPayload base) }

private def expectOk (label : String) (res : Except CheckError Unit) : IO Bool := do
  match res with
  | .ok () => return true
  | .error e =>
    IO.eprintln s!"SELF_TEST_FAIL [{label}] unexpected error: {e}"
    return false

private def expectCode (label expected : String) (res : Except CheckError Unit) : IO Bool := do
  match res with
  | .error e =>
    if e.code == expected then return true
    else
      IO.eprintln s!"SELF_TEST_FAIL [{label}] expected {expected}, got {e}"
      return false
  | .ok () =>
    IO.eprintln s!"SELF_TEST_FAIL [{label}] expected {expected}, got OK"
    return false

private def mkNodes (ops : List NodeOp) : Array ArenaNode :=
  let rec go (idx : Nat) : List NodeOp → List ArenaNode
    | [] => []
    | op :: rest => { id := idx, op := op } :: go (idx + 1) rest
  (go 0 ops).toArray

private def baseCert (decl : String) (k fuel : Nat) (ops : List NodeOp) (goal proof : Nat) : Cert :=
  sealCert {
    schema := "kernel-arena.2ltt.v1"
    declName := decl
    universeDepthK := k
    fuelHint := fuel
    strataFlags := {}
    dimContexts := []
    nodes := mkNodes ops
    goalTypeNode := goal
    proofTermNode := proof
    sha256Arena := ""
  }

def runSelfTestR2 : IO Bool := do
  -- 1. WAnima elimination + non-degeneracy separation (Emerald with smallnessReplacement = true)
  let wCert := baseCert "TwoLTT.Rung2.self_wanima" 2 128 [
    .wAnima 0,                  -- 0
    .emptyF,                    -- 1
    .var 0,                     -- 2
    .emptyElimF 0 2,            -- 3
    .lamF 1 3,                  -- 4
    .wSup 0 1 4,                -- 5: empty_m
    .unitF,                     -- 6
    .lamF 6 5,                  -- 7
    .wSup 0 6 7,                -- 8: sing_m
    .univF 0,                   -- 9
    .piF 2 0,                   -- 10
    .var 1,                     -- 11
    .piF 11 0,                  -- 12
    .var 2,                     -- 13
    .wSup 0 13 2,               -- 14
    .lamF 12 14,                -- 15
    .lamF 10 15,                -- 16
    .lamF 9 16,                 -- 17: step
    .wElim 0 0 17 8,            -- 18: WElim sing_m
    .pathType 0 18 8,           -- 19: goal_a
    .pathLam 8,                 -- 20: proof_a
    .pathType 0 8 5,            -- 21: p_ty
    .piF 21 1,                  -- 22: goal_b
    .dim0,                      -- 23
    .dim1,                      -- 24
    .dimVar 0,                  -- 25
    .pathApp 2 8 5 25,          -- 26
    .wDes 0 26,                 -- 27
    .fstF 27,                   -- 28
    .starF,                     -- 29
    .coe 23 24 28 29,           -- 30
    .lamF 21 30,                -- 31: proof_b
    .sigmaF 19 22,              -- 32: goal
    .pairF 20 31                -- 33: proof
  ] 32 33
  if !wCert.strataFlags.smallnessReplacement || wCert.strataFlags.innerCoalgebraNu then
    IO.eprintln s!"SELF_TEST_FAIL wanima strata mismatch: {repr wCert.strataFlags}"
    return false
  unless ← expectOk "wanima" (Check.verifyCert wCert.fuelHint wCert) do return false
  if !Check.checkCert wCert.fuelHint wCert then
    IO.eprintln "SELF_TEST_FAIL wanima checkCert failed"
    return false

  -- 2. NuCorec unfolding (nu_corec=PASS)
  let nuCorecCert := baseCert "TwoLTT.Rung2.self_nu_corec" 2 128 [
    .nuAnima 0,                 -- 0
    .unitF,                     -- 1
    .starF,                     -- 2
    .lamF 1 1,                  -- 3
    .lamF 1 2,                  -- 4
    .lamF 1 4,                  -- 5
    .nuCorec 0 1 3 5 2,         -- 6: q
    .nuDes 0 6,                 -- 7
    .lamF 1 6,                  -- 8
    .pairF 1 8,                 -- 9
    .univF 0,                   -- 10
    .var 0,                     -- 11
    .piF 11 0,                  -- 12
    .sigmaF 10 12,              -- 13: sigTy
    .pathType 13 7 9,           -- 14: goal
    .pathLam 9                  -- 15: proof
  ] 14 15
  if !nuCorecCert.strataFlags.innerCoalgebraNu || !nuCorecCert.strataFlags.smallnessReplacement then
    IO.eprintln s!"SELF_TEST_FAIL nu_corec strata mismatch: {repr nuCorecCert.strataFlags}"
    return false
  unless ← expectOk "nu_corec" (Check.verifyCert nuCorecCert.fuelHint nuCorecCert) do return false

  -- 3. NuUniq bisimulation + PathApp endpoint reduction (nu_uniq=PASS)
  let nuUniqCert := baseCert "TwoLTT.Rung2.self_nu_uniq" 2 128 [
    .nuAnima 0,                 -- 0: N0
    .unitF,                     -- 1
    .starF,                     -- 2
    .lamF 1 1,                  -- 3
    .lamF 1 2,                  -- 4
    .lamF 1 4,                  -- 5
    .nuCorec 0 1 3 5 2,         -- 6: q
    .boolF,                     -- 7
    .trueF,                     -- 8
    .falseF,                    -- 9
    .var 0,                     -- 10
    .boolElimF 7 9 8 10,        -- 11
    .lamF 7 11,                 -- 12: notF
    .lamF 7 1,                  -- 13: tShape
    .var 1,                     -- 14
    .appF 12 14,                -- 15
    .lamF 1 15,                 -- 16
    .lamF 7 16,                 -- 17: tStep
    .nuCorec 0 7 13 17 8,       -- 18: cTwin
    .lamF 7 6,                  -- 19: h
    .lamF 1 6,                  -- 20
    .pairF 1 20,                -- 21
    .pathLam 21,                -- 22
    .lamF 7 22,                 -- 23: homPath
    .nuUniq 0 7 13 17 19 23 8,  -- 24: uniqPath
    .dim0,                      -- 25
    .dim1,                      -- 26
    .pathApp 24 6 18 25,        -- 27: uniqPath @ 0
    .pathApp 24 6 18 26,        -- 28: uniqPath @ 1
    .pathType 0 6 18,           -- 29
    .pathType 0 27 6,           -- 30
    .pathType 0 28 18,          -- 31
    .sigmaF 30 31,              -- 32
    .sigmaF 29 32,              -- 33: goal
    .pathLam 6,                 -- 34
    .pathLam 18,                -- 35
    .pairF 34 35,               -- 36
    .pairF 24 36                -- 37: proof
  ] 33 37
  unless ← expectOk "nu_uniq" (Check.verifyCert nuUniqCert.fuelHint nuUniqCert) do return false

  -- 4. Quine double-loop Z/2Z holonomy & non-triviality (quine_swap=PASS)
  let swapCert := baseCert "TwoLTT.Rung2.self_quine_swap" 2 128 [
    .nuAnima 0,                 -- 0: N0
    .unitF,                     -- 1
    .starF,                     -- 2
    .lamF 1 1,                  -- 3
    .lamF 1 2,                  -- 4
    .lamF 1 4,                  -- 5
    .nuCorec 0 1 3 5 2,         -- 6: q
    .boolF,                     -- 7
    .trueF,                     -- 8
    .falseF,                    -- 9
    .var 0,                     -- 10
    .boolElimF 7 9 8 10,        -- 11
    .lamF 7 11,                 -- 12: notF
    .appF 12 10,                -- 13
    .appF 12 13,                -- 14
    .pathType 7 14 10,          -- 15
    .pathLam 8,                 -- 16
    .pathLam 9,                 -- 17
    .boolElimF 15 16 17 10,     -- 18
    .lamF 7 18,                 -- 19: notInv
    .lamF 7 6,                  -- 20
    .nuIn 0 7 20,               -- 21: qq = [q, q]
    .dimVar 0,                  -- 22: dvar 0
    .vType 22 7 7 12 12 19 19,  -- 23: vLine
    .lamF 23 6,                 -- 24
    .nuIn 0 23 24,              -- 25
    .pathLam 25,                -- 26: swapPath
    .pathLam 21,                -- 27: reflQQ
    .pathType 0 21 21,          -- 28: goalA
    .dim0,                      -- 29
    .dim1,                      -- 30
    .pathApp 26 21 21 22,       -- 31
    .nuDes 0 31,                -- 32
    .fstF 32,                   -- 33
    .coe 29 30 33 9,            -- 34: holo
    .pathType 7 34 8,           -- 35: goalB
    .pathType 28 26 27,         -- 36: Hty
    .emptyF,                    -- 37
    .piF 36 37,                 -- 38: goalC
    .dimVar 1,                  -- 39: dvar 1
    .pathApp 10 26 27 39,       -- 40: H @ j
    .pathApp 40 21 21 22,       -- 41: (H @ j) @ i
    .nuDes 0 41,                -- 42
    .fstF 42,                   -- 43
    .coe 29 30 43 9,            -- 44: innerCoe
    .univF 0,                   -- 45
    .boolElimF 45 1 37 44,      -- 46: discLine
    .coe 29 30 46 2,            -- 47
    .lamF 36 47,                -- 48: proofC
    .sigmaF 35 38,              -- 49
    .sigmaF 28 49,              -- 50: goal
    .pairF 16 48,               -- 51
    .pairF 26 51                -- 52: proof
  ] 50 52
  if !swapCert.strataFlags.innerUnivalenceV || !swapCert.strataFlags.innerCoalgebraNu ||
     !swapCert.strataFlags.smallnessReplacement then
    IO.eprintln s!"SELF_TEST_FAIL quine_swap strata mismatch: {repr swapCert.strataFlags}"
    return false
  unless ← expectOk "quine_swap" (Check.verifyCert swapCert.fuelHint swapCert) do return false
  if !Check.checkCert swapCert.fuelHint swapCert then
    IO.eprintln "SELF_TEST_FAIL quine_swap checkCert failed"
    return false

  -- 5. Negative universe OOB check: NuAnima 1 at universe_depth_k = 2
  let oobNuCert := baseCert "TwoLTT.Rung2.self_nu_oob" 2 64 [
    .univF 1,
    .nuAnima 1
  ] 0 1
  unless ← expectCode "nu_oob" "E_UNIV_OOB" (Check.verifyCert 64 oobNuCert) do return false
  return true

end SelfTestR2
end KernelArena
