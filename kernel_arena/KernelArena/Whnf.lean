/-
Soundness-Safe Fuel-Bounded WHNF for Rung 1 & Rung 2 Cartesian 2LTT.
Definitional equality congruence lives in `KernelArena.DefEq` (`namespace KernelArena.Whnf`).
Zero `partial`, zero `sorry`, zero `axiom`.
-/
import KernelArena.AST
import KernelArena.Cofib
import KernelArena.ShiftSubst
import KernelArena.ContainerWhnf

namespace KernelArena
namespace Whnf

open ShiftSubst

private def findSatisfiedTube (dLen : Nat) (cof : Cof) : Tubes → Option Term
  | .nil => none
  | .cons phi body rest =>
    if Cofib.entails dLen cof phi then some body
    else findSatisfiedTube dLen cof rest

private def isDiscreteFibrant (t : Term) : Bool := by
  cases t with
  | boolF => exact true
  | unitF => exact true
  | emptyF => exact true
  | _ => exact false

private def extractLamFBody (t : Term) : Option Term := by
  cases t with | lamF _ b => exact some b | _ => exact none

private def extractLamSBody (t : Term) : Option Term := by
  cases t with | lamS _ b => exact some b | _ => exact none

private def extractPairF (t : Term) : Option (Term × Term) := by
  cases t with | pairF a b => exact some (a, b) | _ => exact none

private def extractPairS (t : Term) : Option (Term × Term) := by
  cases t with | pairS a b => exact some (a, b) | _ => exact none

private def extractPathLamBody (t : Term) : Option Term := by
  cases t with | pathLam b => exact some b | _ => exact none

private def extractVInB (t : Term) : Option Term := by
  cases t with | vIn _ _ b => exact some b | _ => exact none

private def extractBoolLit (t : Term) : Option Bool := by
  cases t with | trueF => exact some true | falseF => exact some false | _ => exact none

private def coePiStep (rDim r'Dim : Dim) (dom cod m : Term) : Term :=
  let dom' := substDimInTerm 0 r'Dim dom
  let a1 := shiftTerm 1 0 dom
  let b1 := shiftTerm 1 1 cod
  let f1 := shiftTerm 1 0 m
  let argAtR := Term.coe r'Dim rDim a1 (.var 0)
  let appAtR := Term.appF f1 argAtR
  let xAtI := Term.coe (shiftDimInDim 1 0 r'Dim) (.dvar 0) (shiftDimInTerm 1 1 a1) (.var 0)
  let codLine := substTerm 0 xAtI b1
  .lamF dom' (.coe rDim r'Dim codLine appAtR)

private def coeSigmaStep (rDim r'Dim : Dim) (dom cod m : Term) : Term :=
  let fstP := Term.fstF m
  let sndP := Term.sndF m
  let newFst := Term.coe rDim r'Dim dom fstP
  let fstAtI := Term.coe (shiftDimInDim 1 0 rDim) (.dvar 0) (shiftDimInTerm 1 1 dom) (shiftDimInTerm 1 0 fstP)
  let sndLine := substTerm 0 fstAtI cod
  let newSnd := Term.coe rDim r'Dim sndLine sndP
  .pairF newFst newSnd

/-- Fuel-bounded weak head normal form reduction under `(dLen, cof)`. -/
def whnf : Nat → Nat → Cof → Term → Option Term
  | 0, _, _, _ => none
  | fuel + 1, dLen, cof, t =>
    match t with
    | .appF fn arg =>
      match whnf fuel dLen cof fn with
      | none => none
      | some fn' =>
        match extractLamFBody fn' with
        | some body => whnf fuel dLen cof (substTerm 0 arg body)
        | none => some (.appF fn' arg)
    | .appS fn arg =>
      match whnf fuel dLen cof fn with
      | none => none
      | some fn' =>
        match extractLamSBody fn' with
        | some body => whnf fuel dLen cof (substTerm 0 arg body)
        | none => some (.appS fn' arg)
    | .fstF p =>
      match whnf fuel dLen cof p with
      | none => none
      | some p' =>
        match extractPairF p' with
        | some (a, _) => whnf fuel dLen cof a
        | none => some (.fstF p')
    | .sndF p =>
      match whnf fuel dLen cof p with
      | none => none
      | some p' =>
        match extractPairF p' with
        | some (_, b) => whnf fuel dLen cof b
        | none => some (.sndF p')
    | .fstS p =>
      match whnf fuel dLen cof p with
      | none => none
      | some p' =>
        match extractPairS p' with
        | some (a, _) => whnf fuel dLen cof a
        | none => some (.fstS p')
    | .sndS p =>
      match whnf fuel dLen cof p with
      | none => none
      | some p' =>
        match extractPairS p' with
        | some (_, b) => whnf fuel dLen cof b
        | none => some (.sndS p')
    | .boolElimF motive tCase fCase scrut =>
      match whnf fuel dLen cof scrut with
      | none => none
      | some scrut' =>
        match extractBoolLit scrut' with
        | some true => whnf fuel dLen cof tCase
        | some false => whnf fuel dLen cof fCase
        | none => some (.boolElimF motive tCase fCase scrut')
    | .pathApp p a0 a1 r =>
      if Cofib.dimEqUnder dLen cof r .d0 then
        match whnf fuel dLen cof p with
        | none => none
        | some p' =>
          match ContainerWhnf.extractNuUniqEndpoint true p' with
          | some e0 => whnf fuel dLen cof e0
          | none => whnf fuel dLen cof a0
      else if Cofib.dimEqUnder dLen cof r .d1 then
        match whnf fuel dLen cof p with
        | none => none
        | some p' =>
          match ContainerWhnf.extractNuUniqEndpoint false p' with
          | some e1 => whnf fuel dLen cof e1
          | none => whnf fuel dLen cof a1
      else
        match whnf fuel dLen cof p with
        | none => none
        | some p' =>
          match extractPathLamBody p' with
          | some body => whnf fuel dLen cof (substDimInTerm 0 r body)
          | none => some (.pathApp p' a0 a1 r)
    | .vType r a b f g sec ret =>
      if Cofib.dimEqUnder dLen cof r .d0 then whnf fuel dLen cof a
      else if Cofib.dimEqUnder dLen cof r .d1 then whnf fuel dLen cof b
      else some (.vType r a b f g sec ret)
    | .vIn r a b =>
      if Cofib.dimEqUnder dLen cof r .d0 then whnf fuel dLen cof a
      else if Cofib.dimEqUnder dLen cof r .d1 then whnf fuel dLen cof b
      else some (.vIn r a b)
    | .vProj r a b f v =>
      if Cofib.dimEqUnder dLen cof r .d0 then whnf fuel dLen cof (.appF f v)
      else if Cofib.dimEqUnder dLen cof r .d1 then whnf fuel dLen cof v
      else
        match whnf fuel dLen cof v with
        | none => none
        | some v' =>
          match extractVInB v' with
          | some b' => whnf fuel dLen cof b'
          | none => some (.vProj r a b f v')
    | .hcom r r' ty tubes u0 =>
      if Cofib.dimEqUnder dLen cof r r' then whnf fuel dLen cof u0
      else
        match findSatisfiedTube dLen cof tubes with
        | some body => whnf fuel dLen cof (substDimInTerm 0 r' body)
        | none =>
          match tubes with
          | .nil =>
            match whnf fuel dLen cof ty with
            | none => none
            | some ty' =>
              if isDiscreteFibrant ty' then whnf fuel dLen cof u0
              else some (.hcom r r' ty' .nil u0)
          | .cons _ _ _ => some (.hcom r r' ty tubes u0)
    | .coe r r' tyLine m =>
      if Cofib.dimEqUnder dLen cof r r' then whnf fuel dLen cof m
      else
        match whnf fuel (dLen + 1) (shiftDimInCof 1 0 cof) tyLine with
        | none => none
        | some tyLine' =>
          let saved := tyLine'
          by
          cases tyLine' with
          | boolF => exact whnf fuel dLen cof m
          | unitF => exact whnf fuel dLen cof m
          | emptyF => exact whnf fuel dLen cof m
          | piF dom cod => exact some (coePiStep r r' dom cod m)
          | sigmaF dom cod => exact some (coeSigmaStep r r' dom cod m)
          | vType rV a b f g sec ret =>
            exact
              if beqDim rV (.dvar 0) && !dimOccursInTerm 0 a && !dimOccursInTerm 0 b &&
                 !dimOccursInTerm 0 f && !dimOccursInTerm 0 g then
                let a' := substDimInTerm 0 .d0 a
                let b' := substDimInTerm 0 .d0 b
                let f' := substDimInTerm 0 .d0 f
                let g' := substDimInTerm 0 .d0 g
                if Cofib.dimEqUnder dLen cof r .d0 && Cofib.dimEqUnder dLen cof r' .d1 then
                  whnf fuel dLen cof (.hcom .d0 .d1 b' .nil (.coe .d0 .d1 (shiftDimInTerm 1 0 b') (.appF f' m)))
                else if Cofib.dimEqUnder dLen cof r .d1 && Cofib.dimEqUnder dLen cof r' .d0 then
                  whnf fuel dLen cof (.hcom .d1 .d0 a' .nil (.coe .d1 .d0 (shiftDimInTerm 1 0 a') (.appF g' m)))
                else some (.coe r r' (.vType rV a b f g sec ret) m)
              else some (.coe r r' (.vType rV a b f g sec ret) m)
          | _ => exact some (.coe r r' saved m)
    | .wDes l w =>
      match whnf fuel dLen cof w with
      | none => none
      | some w' =>
        match ContainerWhnf.extractWSup l w' with
        | some (a, f) => whnf fuel dLen cof (.pairF a f)
        | none => some (.wDes l w')
    | .wElim l motive step w =>
      match whnf fuel dLen cof w with
      | none => none
      | some w' =>
        match ContainerWhnf.extractWSup l w' with
        | some (a, f) => whnf fuel dLen cof (ContainerWhnf.wElimSupStep l motive step a f)
        | none =>
          match ContainerWhnf.extractEmptyElim w' with
          | some (m, s) => whnf fuel dLen cof (ContainerWhnf.wElimEmptyStep motive m s)
          | none => some (.wElim l motive step w')
    | .nuDes l c =>
      match whnf fuel dLen cof c with
      | none => none
      | some c' =>
        match ContainerWhnf.extractNuIn l c' with
        | some (a, f) => whnf fuel dLen cof (.pairF a f)
        | none =>
          match ContainerWhnf.extractNuCorec l c' with
          | some (s, sh, st, s0) => whnf fuel dLen cof (ContainerWhnf.nuDesCorecStep l s sh st s0)
          | none => some (.nuDes l c')
    | .univS l => some (.univS l)
    | .univF l => some (.univF l)
    | .boolS => some .boolS
    | .boolF => some .boolF
    | .trueF => some .trueF
    | .falseF => some .falseF
    | .var idx => some (.var idx)
    | .piS d c => some (.piS d c)
    | .piF d c => some (.piF d c)
    | .lamS d b => some (.lamS d b)
    | .lamF d b => some (.lamF d b)
    | .liftFtoS i => some (.liftFtoS i)
    | .innerUnivalence a => some (.innerUnivalence a)
    | .innerCoalgebraNu a => some (.innerCoalgebraNu a)
    | .outerStrictEq l r => some (.outerStrictEq l r)
    | .smallnessReplacement a => some (.smallnessReplacement a)
    | .unitS => some .unitS
    | .starS => some .starS
    | .sigmaS d c => some (.sigmaS d c)
    | .pairS a b => some (.pairS a b)
    | .eqS ty l r => some (.eqS ty l r)
    | .reflS a => some (.reflS a)
    | .uipS ty l r p q => some (.uipS ty l r p q)
    | .emptyF => some .emptyF
    | .emptyElimF m s => some (.emptyElimF m s)
    | .unitF => some .unitF
    | .starF => some .starF
    | .sigmaF d c => some (.sigmaF d c)
    | .pairF a b => some (.pairF a b)
    | .pathType ty a0 a1 => some (.pathType ty a0 a1)
    | .pathLam b => some (.pathLam b)
    | .wAnima l => some (.wAnima l)
    | .wSup l a f => some (.wSup l a f)
    | .nuAnima l => some (.nuAnima l)
    | .nuIn l a f => some (.nuIn l a f)
    | .nuCorec l s sh st s0 => some (.nuCorec l s sh st s0)
    | .nuUniq l s sh st h hp s0 => some (.nuUniq l s sh st h hp s0)

end Whnf
end KernelArena
