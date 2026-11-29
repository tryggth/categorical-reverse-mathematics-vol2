/-
Structural definitional equality modulo WHNF and Cartesian cofibration `cof`.
Kept in `namespace KernelArena.Whnf` so `Whnf.isDefEq` retains its exact ABI path.
Zero `partial`, zero `sorry`, zero `axiom`.
-/
import KernelArena.Whnf

namespace KernelArena
namespace Whnf

open ShiftSubst

private def eqTubes (recEq : Nat → Cof → Term → Term → Bool) (dLen : Nat) (cof : Cof)
    (t1 t2 : Tubes) : Bool :=
  match t1 with
  | .nil =>
    match t2 with
    | .nil => true
    | .cons _ _ _ => false
  | .cons c1 b1 r1 =>
    match t2 with
    | .nil => false
    | .cons c2 b2 r2 =>
      Cofib.entails dLen (Cof.and cof c1) c2 && Cofib.entails dLen (Cof.and cof c2) c1 &&
        recEq (dLen + 1) (shiftDimInCof 1 0 (Cof.and cof c1)) b1 b2 &&
        eqTubes recEq dLen cof r1 r2

private def eqModHead (recEq : Nat → Cof → Term → Term → Bool) (dLen : Nat) (cof : Cof)
    (u1 u2 : Term) : Bool := by
  cases u1 with
  | univS l1 => cases u2 with | univS l2 => exact l1 == l2 | _ => exact false
  | univF l1 => cases u2 with | univF l2 => exact l1 == l2 | _ => exact false
  | boolS => cases u2 with | boolS => exact true | _ => exact false
  | boolF => cases u2 with | boolF => exact true | _ => exact false
  | trueF => cases u2 with | trueF => exact true | _ => exact false
  | falseF => cases u2 with | falseF => exact true | _ => exact false
  | var i1 => cases u2 with | var i2 => exact i1 == i2 | _ => exact false
  | piS d1 c1 => cases u2 with | piS d2 c2 => exact recEq dLen cof d1 d2 && recEq dLen cof c1 c2 | _ => exact false
  | piF d1 c1 => cases u2 with | piF d2 c2 => exact recEq dLen cof d1 d2 && recEq dLen cof c1 c2 | _ => exact false
  | lamS d1 b1 => cases u2 with | lamS d2 b2 => exact recEq dLen cof d1 d2 && recEq dLen cof b1 b2 | _ => exact false
  | lamF d1 b1 => cases u2 with | lamF d2 b2 => exact recEq dLen cof d1 d2 && recEq dLen cof b1 b2 | _ => exact false
  | appS f1 a1 => cases u2 with | appS f2 a2 => exact recEq dLen cof f1 f2 && recEq dLen cof a1 a2 | _ => exact false
  | appF f1 a1 => cases u2 with | appF f2 a2 => exact recEq dLen cof f1 f2 && recEq dLen cof a1 a2 | _ => exact false
  | liftFtoS x1 => cases u2 with | liftFtoS x2 => exact recEq dLen cof x1 x2 | _ => exact false
  | innerUnivalence x1 => cases u2 with | innerUnivalence x2 => exact recEq dLen cof x1 x2 | _ => exact false
  | innerCoalgebraNu x1 => cases u2 with | innerCoalgebraNu x2 => exact recEq dLen cof x1 x2 | _ => exact false
  | outerStrictEq l1 r1 => cases u2 with | outerStrictEq l2 r2 => exact recEq dLen cof l1 l2 && recEq dLen cof r1 r2 | _ => exact false
  | smallnessReplacement x1 => cases u2 with | smallnessReplacement x2 => exact recEq dLen cof x1 x2 | _ => exact false
  | unitS => cases u2 with | unitS => exact true | _ => exact false
  | starS => cases u2 with | starS => exact true | _ => exact false
  | sigmaS d1 c1 => cases u2 with | sigmaS d2 c2 => exact recEq dLen cof d1 d2 && recEq dLen cof c1 c2 | _ => exact false
  | pairS a1 b1 => cases u2 with | pairS a2 b2 => exact recEq dLen cof a1 a2 && recEq dLen cof b1 b2 | _ => exact false
  | fstS p1 => cases u2 with | fstS p2 => exact recEq dLen cof p1 p2 | _ => exact false
  | sndS p1 => cases u2 with | sndS p2 => exact recEq dLen cof p1 p2 | _ => exact false
  | eqS t1 l1 r1 => cases u2 with | eqS t2 l2 r2 => exact recEq dLen cof t1 t2 && recEq dLen cof l1 l2 && recEq dLen cof r1 r2 | _ => exact false
  | reflS a1 => cases u2 with | reflS a2 => exact recEq dLen cof a1 a2 | _ => exact false
  | uipS t1 l1 r1 p1 q1 => cases u2 with
    | uipS t2 l2 r2 p2 q2 =>
      exact recEq dLen cof t1 t2 && recEq dLen cof l1 l2 && recEq dLen cof r1 r2 &&
        recEq dLen cof p1 p2 && recEq dLen cof q1 q2
    | _ => exact false
  | emptyF => cases u2 with | emptyF => exact true | _ => exact false
  | emptyElimF m1 s1 => cases u2 with | emptyElimF m2 s2 => exact recEq dLen cof m1 m2 && recEq dLen cof s1 s2 | _ => exact false
  | unitF => cases u2 with | unitF => exact true | _ => exact false
  | starF => cases u2 with | starF => exact true | _ => exact false
  | boolElimF m1 t1 f1 s1 => cases u2 with
    | boolElimF m2 t2 f2 s2 =>
      exact recEq dLen cof m1 m2 && recEq dLen cof t1 t2 && recEq dLen cof f1 f2 && recEq dLen cof s1 s2
    | _ => exact false
  | sigmaF d1 c1 => cases u2 with | sigmaF d2 c2 => exact recEq dLen cof d1 d2 && recEq dLen cof c1 c2 | _ => exact false
  | pairF a1 b1 => cases u2 with | pairF a2 b2 => exact recEq dLen cof a1 a2 && recEq dLen cof b1 b2 | _ => exact false
  | fstF p1 => cases u2 with | fstF p2 => exact recEq dLen cof p1 p2 | _ => exact false
  | sndF p1 => cases u2 with | sndF p2 => exact recEq dLen cof p1 p2 | _ => exact false
  | pathType t1 a01 a11 => cases u2 with
    | pathType t2 a02 a12 =>
      exact recEq (dLen + 1) (shiftDimInCof 1 0 cof) t1 t2 && recEq dLen cof a01 a02 && recEq dLen cof a11 a12
    | _ => exact false
  | pathLam b1 => cases u2 with
    | pathLam b2 => exact recEq (dLen + 1) (shiftDimInCof 1 0 cof) b1 b2
    | _ => exact false
  | pathApp p1 a01 a11 r1 => cases u2 with
    | pathApp p2 a02 a12 r2 =>
      exact Cofib.dimEqUnder dLen cof r1 r2 && recEq dLen cof p1 p2 &&
        recEq dLen cof a01 a02 && recEq dLen cof a11 a12
    | _ => exact false
  | coe r1 r1' t1 m1 => cases u2 with
    | coe r2 r2' t2 m2 =>
      exact Cofib.dimEqUnder dLen cof r1 r2 && Cofib.dimEqUnder dLen cof r1' r2' &&
        recEq (dLen + 1) (shiftDimInCof 1 0 cof) t1 t2 && recEq dLen cof m1 m2
    | _ => exact false
  | hcom r1 r1' t1 tb1 u1 => cases u2 with
    | hcom r2 r2' t2 tb2 u2 =>
      exact Cofib.dimEqUnder dLen cof r1 r2 && Cofib.dimEqUnder dLen cof r1' r2' &&
        recEq dLen cof t1 t2 && eqTubes recEq dLen cof tb1 tb2 && recEq dLen cof u1 u2
    | _ => exact false
  | vType r1 a1 b1 f1 g1 s1 rt1 => cases u2 with
    | vType r2 a2 b2 f2 g2 s2 rt2 =>
      exact Cofib.dimEqUnder dLen cof r1 r2 && recEq dLen cof a1 a2 && recEq dLen cof b1 b2 &&
        recEq dLen cof f1 f2 && recEq dLen cof g1 g2 && recEq dLen cof s1 s2 && recEq dLen cof rt1 rt2
    | _ => exact false
  | vIn r1 a1 b1 => cases u2 with
    | vIn r2 a2 b2 =>
      exact Cofib.dimEqUnder dLen cof r1 r2 && recEq dLen cof a1 a2 && recEq dLen cof b1 b2
    | _ => exact false
  | vProj r1 a1 b1 f1 v1 => cases u2 with
    | vProj r2 a2 b2 f2 v2 =>
      exact Cofib.dimEqUnder dLen cof r1 r2 && recEq dLen cof a1 a2 && recEq dLen cof b1 b2 &&
        recEq dLen cof f1 f2 && recEq dLen cof v1 v2
    | _ => exact false
  | wAnima l1 => cases u2 with | wAnima l2 => exact l1 == l2 | _ => exact false
  | wSup l1 a1 f1 => cases u2 with
    | wSup l2 a2 f2 => exact l1 == l2 && recEq dLen cof a1 a2 && recEq dLen cof f1 f2
    | _ => exact false
  | wDes l1 w1 => cases u2 with | wDes l2 w2 => exact l1 == l2 && recEq dLen cof w1 w2 | _ => exact false
  | wElim l1 m1 s1 w1 => cases u2 with
    | wElim l2 m2 s2 w2 =>
      exact l1 == l2 && recEq dLen cof m1 m2 && recEq dLen cof s1 s2 && recEq dLen cof w1 w2
    | _ => exact false
  | nuAnima l1 => cases u2 with | nuAnima l2 => exact l1 == l2 | _ => exact false
  | nuIn l1 a1 f1 => cases u2 with
    | nuIn l2 a2 f2 => exact l1 == l2 && recEq dLen cof a1 a2 && recEq dLen cof f1 f2
    | _ => exact false
  | nuDes l1 c1 => cases u2 with | nuDes l2 c2 => exact l1 == l2 && recEq dLen cof c1 c2 | _ => exact false
  | nuCorec l1 s1 sh1 st1 z1 => cases u2 with
    | nuCorec l2 s2 sh2 st2 z2 =>
      exact l1 == l2 && recEq dLen cof s1 s2 && recEq dLen cof sh1 sh2 &&
        recEq dLen cof st1 st2 && recEq dLen cof z1 z2
    | _ => exact false
  | nuUniq l1 s1 sh1 st1 h1 hp1 z1 => cases u2 with
    | nuUniq l2 s2 sh2 st2 h2 hp2 z2 =>
      exact l1 == l2 && recEq dLen cof s1 s2 && recEq dLen cof sh1 sh2 &&
        recEq dLen cof st1 st2 && recEq dLen cof h1 h2 && recEq dLen cof hp1 hp2 && recEq dLen cof z1 z2
    | _ => exact false

/-- Fuel-bounded definitional equality modulo WHNF and Cartesian cofibration `cof`. -/
def isDefEq : Nat → Nat → Cof → Term → Term → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, dLen, cof, t1, t2 =>
    if Cofib.isInconsistent dLen cof then true
    else if beqTerm t1 t2 then true
    else
      match whnf fuel dLen cof t1 with
      | none => false
      | some u1 =>
        match whnf fuel dLen cof t2 with
        | none => false
        | some u2 =>
          if beqTerm u1 u2 then true
          else eqModHead (isDefEq fuel) dLen cof u1 u2

end Whnf
end KernelArena
