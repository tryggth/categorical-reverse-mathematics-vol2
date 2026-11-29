/-
Pure WHNF step helpers for Rung 2 polynomial container fixed points (`WAnima` and `NuAnima`).
Zero `partial`, zero `sorry`, zero `axiom`.
-/
import KernelArena.AST
import KernelArena.ShiftSubst

namespace KernelArena
namespace ContainerWhnf

open ShiftSubst

def extractWSup (l : Nat) (t : Term) : Option (Term × Term) := by
  cases t with
  | wSup l' a f => exact if l' == l then some (a, f) else none
  | _ => exact none

def extractEmptyElim (t : Term) : Option (Term × Term) := by
  cases t with
  | emptyElimF m s => exact some (m, s)
  | _ => exact none

def extractNuIn (l : Nat) (t : Term) : Option (Term × Term) := by
  cases t with
  | nuIn l' a f => exact if l' == l then some (a, f) else none
  | _ => exact none

def extractNuCorec (l : Nat) (t : Term) : Option (Term × Term × Term × Term) := by
  cases t with
  | nuCorec l' s sh st s0 => exact if l' == l then some (s, sh, st, s0) else none
  | _ => exact none

/-- `WElim ℓ P step (WSup ℓ A f) ⇝ AppF (AppF (AppF step A) f) (LamF A (WElim ℓ P step (AppF f a)))`. -/
def wElimSupStep (l : Nat) (motive step a f : Term) : Term :=
  let recBody := Term.wElim l (shiftTerm 1 1 motive) (shiftTerm 1 0 step) (.appF (shiftTerm 1 0 f) (.var 0))
  .appF (.appF (.appF step a) f) (.lamF a recBody)

/-- Commuting conversion `WElim ℓ P step (EmptyElimF m s) ⇝ EmptyElimF (P[EmptyElimF m a / w]) s`. -/
def wElimEmptyStep (motive m s : Term) : Term :=
  let m' := substTerm 0 (.emptyElimF (shiftTerm 1 1 m) (.var 0)) (shiftTerm 1 1 motive)
  .emptyElimF m' s

/-- `NuDes ℓ (NuCorec ℓ S shape step s0) ⇝ PairF (AppF shape s0) (LamF (AppF shape s0) (NuCorec ℓ S shape step (AppF (AppF step s0) a)))`. -/
def nuDesCorecStep (l : Nat) (s shape step s0 : Term) : Term :=
  let dom := Term.appF shape s0
  let nextS := Term.appF (.appF (shiftTerm 1 0 step) (shiftTerm 1 0 s0)) (.var 0)
  let corecNext := Term.nuCorec l (shiftTerm 1 0 s) (shiftTerm 1 0 shape) (shiftTerm 1 0 step) nextS
  .pairF dom (.lamF dom corecNext)

/-- Endpoint reduction for `NuUniq`: at `r = 0` reduces to `AppF h s0`; at `r = 1` reduces to `NuCorec`. -/
def extractNuUniqEndpoint (isZero : Bool) (t : Term) : Option Term := by
  cases t with
  | nuUniq l s sh st h _ s0 =>
    exact some (if isZero then .appF h s0 else .nuCorec l s sh st s0)
  | _ => exact none

end ContainerWhnf
end KernelArena
