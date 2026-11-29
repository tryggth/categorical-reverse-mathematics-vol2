/-
Fuel-bounded bidirectional typing rules for Rung 2 polynomial container fixed points
(`WAnima` = μP_Anima, `NuAnima` = νP_Anima) at universe discipline `ℓ ↦ ℓ + 1`.
Zero `partial`, zero `sorry`, zero `axiom`.
-/
import KernelArena.AST
import KernelArena.Cofib
import KernelArena.ShiftSubst
import KernelArena.DefEq

namespace KernelArena
namespace ContainerCheck

open ShiftSubst

@[inline] private def bindE {α β : Type} (x : Except CheckError α)
    (f : α → Except CheckError β) : Except CheckError β :=
  match x with | .error e => .error e | .ok a => f a

private def expectUnivF (fuel dLen : Nat) (cof : Cof) (ty : Term) : Except CheckError Nat :=
  match Whnf.whnf fuel dLen cof ty with
  | none => .error (.eTypecheckFail "WHNF fuel exhausted in container check")
  | some w => by
    cases w with
    | univF l => exact .ok l
    | univS _ => exact .error (.eLevelFirewall "expected UnivF in container, got UnivS")
    | _ => exact .error (.eTypecheckFail "expected fibrant universe sort UnivF")

private def checkDepth (k l : Nat) : Except CheckError Unit :=
  if l + 1 < k then .ok ()
  else .error (.eUnivOob "container universe level + 1 >= k")

private def checkCoalgCarrier
    (checkFn : Nat → Cof → List Term → Term → Term → Except CheckError Unit)
    (inferFn : Nat → Cof → List Term → Term → Except CheckError Term)
    (fuel k dLen : Nat) (cof : Cof) (ctx : List Term)
    (l : Nat) (s shape step s0 : Term) : Except CheckError Unit :=
  bindE (checkDepth k l) fun () =>
  bindE (inferFn dLen cof ctx s) fun sSort =>
  bindE (expectUnivF fuel dLen cof sSort) fun lS =>
  if lS > l + 1 then .error (.eUnivOob "NuCorec carrier universe level > l + 1")
  else
    bindE (checkFn dLen cof ctx shape (.piF s (.univF l))) fun () =>
    let stepTy := Term.piF s (.piF (.appF (shiftTerm 1 0 shape) (.var 0)) (shiftTerm 2 0 s))
    bindE (checkFn dLen cof ctx step stepTy) fun () =>
    checkFn dLen cof ctx s0 s

def inferWAnima (k l : Nat) : Except CheckError Term :=
  bindE (checkDepth k l) fun () => .ok (.univF (l + 1))

def inferWSup
    (checkFn : Nat → Cof → List Term → Term → Term → Except CheckError Unit)
    (k dLen : Nat) (cof : Cof) (ctx : List Term) (l : Nat) (a f : Term) : Except CheckError Term :=
  bindE (checkDepth k l) fun () =>
  bindE (checkFn dLen cof ctx a (.univF l)) fun () =>
  bindE (checkFn dLen cof ctx f (.piF a (.wAnima l))) fun () =>
  .ok (.wAnima l)

def inferWDes
    (checkFn : Nat → Cof → List Term → Term → Term → Except CheckError Unit)
    (k dLen : Nat) (cof : Cof) (ctx : List Term) (l : Nat) (w : Term) : Except CheckError Term :=
  bindE (checkDepth k l) fun () =>
  bindE (checkFn dLen cof ctx w (.wAnima l)) fun () =>
  .ok (.sigmaF (.univF l) (.piF (.var 0) (.wAnima l)))

def inferWElim
    (checkFn : Nat → Cof → List Term → Term → Term → Except CheckError Unit)
    (inferFn : Nat → Cof → List Term → Term → Except CheckError Term)
    (fuel k dLen : Nat) (cof : Cof) (ctx : List Term)
    (l : Nat) (motive step w : Term) : Except CheckError Term :=
  bindE (checkDepth k l) fun () =>
  bindE (checkFn dLen cof ctx w (.wAnima l)) fun () =>
  bindE (inferFn dLen cof (.wAnima l :: ctx) motive) fun pSort =>
  bindE (expectUnivF fuel dLen cof pSort) fun lP =>
  if lP >= k then .error (.eUnivOob "WElim motive universe >= k")
  else
    let fDom := Term.piF (.var 0) (.wAnima l)
    let ihCod := substTerm 0 (.appF (.var 1) (.var 0)) (shiftTerm 3 1 motive)
    let ihDom := Term.piF (.var 1) ihCod
    let resCod := substTerm 0 (.wSup l (.var 2) (.var 1)) (shiftTerm 3 1 motive)
    let stepTy := Term.piF (.univF l) (.piF fDom (.piF ihDom resCod))
    bindE (checkFn dLen cof ctx step stepTy) fun () =>
    .ok (substTerm 0 w motive)

def inferNuAnima (k l : Nat) : Except CheckError Term :=
  bindE (checkDepth k l) fun () => .ok (.univF (l + 1))

def inferNuIn
    (checkFn : Nat → Cof → List Term → Term → Term → Except CheckError Unit)
    (k dLen : Nat) (cof : Cof) (ctx : List Term) (l : Nat) (a f : Term) : Except CheckError Term :=
  bindE (checkDepth k l) fun () =>
  bindE (checkFn dLen cof ctx a (.univF l)) fun () =>
  bindE (checkFn dLen cof ctx f (.piF a (.nuAnima l))) fun () =>
  .ok (.nuAnima l)

def inferNuDes
    (checkFn : Nat → Cof → List Term → Term → Term → Except CheckError Unit)
    (k dLen : Nat) (cof : Cof) (ctx : List Term) (l : Nat) (c : Term) : Except CheckError Term :=
  bindE (checkDepth k l) fun () =>
  bindE (checkFn dLen cof ctx c (.nuAnima l)) fun () =>
  .ok (.sigmaF (.univF l) (.piF (.var 0) (.nuAnima l)))

def inferNuCorec
    (checkFn : Nat → Cof → List Term → Term → Term → Except CheckError Unit)
    (inferFn : Nat → Cof → List Term → Term → Except CheckError Term)
    (fuel k dLen : Nat) (cof : Cof) (ctx : List Term)
    (l : Nat) (s shape step s0 : Term) : Except CheckError Term :=
  bindE (checkCoalgCarrier checkFn inferFn fuel k dLen cof ctx l s shape step s0) fun () =>
  .ok (.nuAnima l)

def inferNuUniq
    (checkFn : Nat → Cof → List Term → Term → Term → Except CheckError Unit)
    (inferFn : Nat → Cof → List Term → Term → Except CheckError Term)
    (fuel k dLen : Nat) (cof : Cof) (ctx : List Term)
    (l : Nat) (s shape step h homPath s0 : Term) : Except CheckError Term :=
  bindE (checkCoalgCarrier checkFn inferFn fuel k dLen cof ctx l s shape step s0) fun () =>
  bindE (checkFn dLen cof ctx h (.piF s (.nuAnima l))) fun () =>
  let sigTy := Term.sigmaF (.univF l) (.piF (.var 0) (.nuAnima l))
  let shape1 := shiftTerm 1 0 shape
  let h1 := shiftTerm 1 0 h
  let shS := Term.appF shape1 (.var 0)
  let stepApp := Term.appF (.appF (shiftTerm 2 0 step) (.var 1)) (.var 0)
  let lamBody := Term.appF (shiftTerm 2 0 h) stepApp
  let rhs := Term.pairF shS (.lamF shS lamBody)
  let homPathTy := Term.piF s (.pathType sigTy (.nuDes l (.appF h1 (.var 0))) rhs)
  bindE (checkFn dLen cof ctx homPath homPathTy) fun () =>
  .ok (.pathType (.nuAnima l) (.appF h s0) (.nuCorec l s shape step s0))

end ContainerCheck
end KernelArena
