/-
Pure structural de Bruijn shifting and substitution for term variables (`Term`/`Tubes`).
Dimension variable operations live in `KernelArena.DimSubst`.
Zero `partial`, zero `sorry`, zero `axiom`.
-/
import KernelArena.AST
import KernelArena.DimSubst

namespace KernelArena
namespace ShiftSubst

mutual
  /-- Shift free term de Bruijn indices `≥ cutoff` by `d`. -/
  def shiftTerm (d cutoff : Nat) : Term → Term
    | .univS l => .univS l
    | .univF l => .univF l
    | .boolS => .boolS
    | .boolF => .boolF
    | .trueF => .trueF
    | .falseF => .falseF
    | .var idx => if idx >= cutoff then .var (idx + d) else .var idx
    | .piS dom cod => .piS (shiftTerm d cutoff dom) (shiftTerm d (cutoff + 1) cod)
    | .piF dom cod => .piF (shiftTerm d cutoff dom) (shiftTerm d (cutoff + 1) cod)
    | .lamS dom body => .lamS (shiftTerm d cutoff dom) (shiftTerm d (cutoff + 1) body)
    | .lamF dom body => .lamF (shiftTerm d cutoff dom) (shiftTerm d (cutoff + 1) body)
    | .appS fn arg => .appS (shiftTerm d cutoff fn) (shiftTerm d cutoff arg)
    | .appF fn arg => .appF (shiftTerm d cutoff fn) (shiftTerm d cutoff arg)
    | .liftFtoS i => .liftFtoS (shiftTerm d cutoff i)
    | .innerUnivalence a => .innerUnivalence (shiftTerm d cutoff a)
    | .innerCoalgebraNu a => .innerCoalgebraNu (shiftTerm d cutoff a)
    | .outerStrictEq l r => .outerStrictEq (shiftTerm d cutoff l) (shiftTerm d cutoff r)
    | .smallnessReplacement a => .smallnessReplacement (shiftTerm d cutoff a)
    | .unitS => .unitS
    | .starS => .starS
    | .sigmaS dom cod => .sigmaS (shiftTerm d cutoff dom) (shiftTerm d (cutoff + 1) cod)
    | .pairS a b => .pairS (shiftTerm d cutoff a) (shiftTerm d cutoff b)
    | .fstS p => .fstS (shiftTerm d cutoff p)
    | .sndS p => .sndS (shiftTerm d cutoff p)
    | .eqS ty l r => .eqS (shiftTerm d cutoff ty) (shiftTerm d cutoff l) (shiftTerm d cutoff r)
    | .reflS a => .reflS (shiftTerm d cutoff a)
    | .uipS ty l r p q => .uipS (shiftTerm d cutoff ty) (shiftTerm d cutoff l)
        (shiftTerm d cutoff r) (shiftTerm d cutoff p) (shiftTerm d cutoff q)
    | .emptyF => .emptyF
    | .emptyElimF m s => .emptyElimF (shiftTerm d (cutoff + 1) m) (shiftTerm d cutoff s)
    | .unitF => .unitF
    | .starF => .starF
    | .boolElimF m t f s => .boolElimF (shiftTerm d (cutoff + 1) m) (shiftTerm d cutoff t)
        (shiftTerm d cutoff f) (shiftTerm d cutoff s)
    | .sigmaF dom cod => .sigmaF (shiftTerm d cutoff dom) (shiftTerm d (cutoff + 1) cod)
    | .pairF a b => .pairF (shiftTerm d cutoff a) (shiftTerm d cutoff b)
    | .fstF p => .fstF (shiftTerm d cutoff p)
    | .sndF p => .sndF (shiftTerm d cutoff p)
    | .pathType ty a0 a1 => .pathType (shiftTerm d cutoff ty) (shiftTerm d cutoff a0) (shiftTerm d cutoff a1)
    | .pathLam b => .pathLam (shiftTerm d cutoff b)
    | .pathApp p a0 a1 r => .pathApp (shiftTerm d cutoff p) (shiftTerm d cutoff a0) (shiftTerm d cutoff a1) r
    | .coe r r' ty m => .coe r r' (shiftTerm d cutoff ty) (shiftTerm d cutoff m)
    | .hcom r r' ty tubes u0 =>
      .hcom r r' (shiftTerm d cutoff ty) (shiftTubesTerm d cutoff tubes) (shiftTerm d cutoff u0)
    | .vType r a b f g sec ret =>
      .vType r (shiftTerm d cutoff a) (shiftTerm d cutoff b) (shiftTerm d cutoff f)
        (shiftTerm d cutoff g) (shiftTerm d cutoff sec) (shiftTerm d cutoff ret)
    | .vIn r a b => .vIn r (shiftTerm d cutoff a) (shiftTerm d cutoff b)
    | .vProj r a b f v =>
      .vProj r (shiftTerm d cutoff a) (shiftTerm d cutoff b) (shiftTerm d cutoff f) (shiftTerm d cutoff v)
    | .wAnima l => .wAnima l
    | .wSup l a f => .wSup l (shiftTerm d cutoff a) (shiftTerm d cutoff f)
    | .wDes l w => .wDes l (shiftTerm d cutoff w)
    | .wElim l m st w =>
      .wElim l (shiftTerm d (cutoff + 1) m) (shiftTerm d cutoff st) (shiftTerm d cutoff w)
    | .nuAnima l => .nuAnima l
    | .nuIn l a f => .nuIn l (shiftTerm d cutoff a) (shiftTerm d cutoff f)
    | .nuDes l c => .nuDes l (shiftTerm d cutoff c)
    | .nuCorec l s sh st s0 =>
      .nuCorec l (shiftTerm d cutoff s) (shiftTerm d cutoff sh)
        (shiftTerm d cutoff st) (shiftTerm d cutoff s0)
    | .nuUniq l s sh st h hp s0 =>
      .nuUniq l (shiftTerm d cutoff s) (shiftTerm d cutoff sh)
        (shiftTerm d cutoff st) (shiftTerm d cutoff h)
        (shiftTerm d cutoff hp) (shiftTerm d cutoff s0)

  def shiftTubesTerm (d cutoff : Nat) : Tubes → Tubes
    | .nil => .nil
    | .cons c b rest => .cons c (shiftTerm d cutoff b) (shiftTubesTerm d cutoff rest)
end

mutual
  /-- Substitute `s` for de Bruijn term variable `j` and shift higher indices down by 1. -/
  def substTerm (j : Nat) (s : Term) : Term → Term
    | .univS l => .univS l
    | .univF l => .univF l
    | .boolS => .boolS
    | .boolF => .boolF
    | .trueF => .trueF
    | .falseF => .falseF
    | .var idx =>
      if idx == j then shiftTerm j 0 s
      else if idx > j then .var (idx - 1)
      else .var idx
    | .piS dom cod => .piS (substTerm j s dom) (substTerm (j + 1) s cod)
    | .piF dom cod => .piF (substTerm j s dom) (substTerm (j + 1) s cod)
    | .lamS dom body => .lamS (substTerm j s dom) (substTerm (j + 1) s body)
    | .lamF dom body => .lamF (substTerm j s dom) (substTerm (j + 1) s body)
    | .appS fn arg => .appS (substTerm j s fn) (substTerm j s arg)
    | .appF fn arg => .appF (substTerm j s fn) (substTerm j s arg)
    | .liftFtoS i => .liftFtoS (substTerm j s i)
    | .innerUnivalence a => .innerUnivalence (substTerm j s a)
    | .innerCoalgebraNu a => .innerCoalgebraNu (substTerm j s a)
    | .outerStrictEq l r => .outerStrictEq (substTerm j s l) (substTerm j s r)
    | .smallnessReplacement a => .smallnessReplacement (substTerm j s a)
    | .unitS => .unitS
    | .starS => .starS
    | .sigmaS dom cod => .sigmaS (substTerm j s dom) (substTerm (j + 1) s cod)
    | .pairS a b => .pairS (substTerm j s a) (substTerm j s b)
    | .fstS p => .fstS (substTerm j s p)
    | .sndS p => .sndS (substTerm j s p)
    | .eqS ty l r => .eqS (substTerm j s ty) (substTerm j s l) (substTerm j s r)
    | .reflS a => .reflS (substTerm j s a)
    | .uipS ty l r p q => .uipS (substTerm j s ty) (substTerm j s l)
        (substTerm j s r) (substTerm j s p) (substTerm j s q)
    | .emptyF => .emptyF
    | .emptyElimF m sc => .emptyElimF (substTerm (j + 1) s m) (substTerm j s sc)
    | .unitF => .unitF
    | .starF => .starF
    | .boolElimF m t f sc => .boolElimF (substTerm (j + 1) s m) (substTerm j s t)
        (substTerm j s f) (substTerm j s sc)
    | .sigmaF dom cod => .sigmaF (substTerm j s dom) (substTerm (j + 1) s cod)
    | .pairF a b => .pairF (substTerm j s a) (substTerm j s b)
    | .fstF p => .fstF (substTerm j s p)
    | .sndF p => .sndF (substTerm j s p)
    | .pathType ty a0 a1 =>
      .pathType (substTerm j (shiftDimInTerm 1 0 s) ty) (substTerm j s a0) (substTerm j s a1)
    | .pathLam b => .pathLam (substTerm j (shiftDimInTerm 1 0 s) b)
    | .pathApp p a0 a1 r => .pathApp (substTerm j s p) (substTerm j s a0) (substTerm j s a1) r
    | .coe r r' ty m => .coe r r' (substTerm j (shiftDimInTerm 1 0 s) ty) (substTerm j s m)
    | .hcom r r' ty tubes u0 =>
      .hcom r r' (substTerm j s ty) (substTubesTerm j (shiftDimInTerm 1 0 s) tubes) (substTerm j s u0)
    | .vType r a b f g sec ret =>
      .vType r (substTerm j s a) (substTerm j s b) (substTerm j s f)
        (substTerm j s g) (substTerm j s sec) (substTerm j s ret)
    | .vIn r a b => .vIn r (substTerm j s a) (substTerm j s b)
    | .vProj r a b f v =>
      .vProj r (substTerm j s a) (substTerm j s b) (substTerm j s f) (substTerm j s v)
    | .wAnima l => .wAnima l
    | .wSup l a f => .wSup l (substTerm j s a) (substTerm j s f)
    | .wDes l w => .wDes l (substTerm j s w)
    | .wElim l m st w =>
      .wElim l (substTerm (j + 1) s m) (substTerm j s st) (substTerm j s w)
    | .nuAnima l => .nuAnima l
    | .nuIn l a f => .nuIn l (substTerm j s a) (substTerm j s f)
    | .nuDes l c => .nuDes l (substTerm j s c)
    | .nuCorec l s' sh st s0 =>
      .nuCorec l (substTerm j s s') (substTerm j s sh)
        (substTerm j s st) (substTerm j s s0)
    | .nuUniq l s' sh st h hp s0 =>
      .nuUniq l (substTerm j s s') (substTerm j s sh)
        (substTerm j s st) (substTerm j s h)
        (substTerm j s hp) (substTerm j s s0)

  def substTubesTerm (j : Nat) (s : Term) : Tubes → Tubes
    | .nil => .nil
    | .cons c b rest => .cons c (substTerm j s b) (substTubesTerm j s rest)
end

end ShiftSubst
end KernelArena
