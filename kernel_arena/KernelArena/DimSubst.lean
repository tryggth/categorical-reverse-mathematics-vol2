/-
Pure structural de Bruijn shifting, substitution, and occurrence checks
for Cartesian dimension variables (`Dim`/`Cof`/`Term`/`Tubes`).
Zero `partial`, zero `sorry`, zero `axiom`.
-/
import KernelArena.AST

namespace KernelArena
namespace ShiftSubst

/-- Shift free dimension variables `≥ cutoff` by `d` in `Dim`. -/
def shiftDimInDim (d cutoff : Nat) : Dim → Dim
  | .d0 => .d0
  | .d1 => .d1
  | .dvar i => if i >= cutoff then .dvar (i + d) else .dvar i

/-- Substitute `s` for dimension variable `j` and shift higher dim vars down by 1. -/
def substDimInDim (j : Nat) (s : Dim) : Dim → Dim
  | .d0 => .d0
  | .d1 => .d1
  | .dvar i =>
    if i == j then shiftDimInDim j 0 s
    else if i > j then .dvar (i - 1)
    else .dvar i

/-- Shift free dimension variables `≥ cutoff` by `d` in `Cof`. -/
def shiftDimInCof (d cutoff : Nat) : Cof → Cof
  | .top => .top
  | .bot => .bot
  | .eq r1 r2 => .eq (shiftDimInDim d cutoff r1) (shiftDimInDim d cutoff r2)
  | .and c1 c2 => .and (shiftDimInCof d cutoff c1) (shiftDimInCof d cutoff c2)
  | .or c1 c2 => .or (shiftDimInCof d cutoff c1) (shiftDimInCof d cutoff c2)

/-- Substitute `s` for dimension variable `j` in `Cof`. -/
def substDimInCof (j : Nat) (s : Dim) : Cof → Cof
  | .top => .top
  | .bot => .bot
  | .eq r1 r2 => .eq (substDimInDim j s r1) (substDimInDim j s r2)
  | .and c1 c2 => .and (substDimInCof j s c1) (substDimInCof j s c2)
  | .or c1 c2 => .or (substDimInCof j s c1) (substDimInCof j s c2)

/-- Check if dimension variable `i` occurs free in `Dim`. -/
def dimOccursInDim (i : Nat) : Dim → Bool
  | .d0 => false
  | .d1 => false
  | .dvar k => k == i

/-- Check if dimension variable `i` occurs free in `Cof`. -/
def dimOccursInCof (i : Nat) : Cof → Bool
  | .top => false
  | .bot => false
  | .eq r1 r2 => dimOccursInDim i r1 || dimOccursInDim i r2
  | .and c1 c2 => dimOccursInCof i c1 || dimOccursInCof i c2
  | .or c1 c2 => dimOccursInCof i c1 || dimOccursInCof i c2

mutual
  /-- Shift free dimension variables `≥ cutoff` by `d` in `Term`. -/
  def shiftDimInTerm (d cutoff : Nat) : Term → Term
    | .univS l => .univS l
    | .univF l => .univF l
    | .boolS => .boolS
    | .boolF => .boolF
    | .trueF => .trueF
    | .falseF => .falseF
    | .var idx => .var idx
    | .piS dom cod => .piS (shiftDimInTerm d cutoff dom) (shiftDimInTerm d cutoff cod)
    | .piF dom cod => .piF (shiftDimInTerm d cutoff dom) (shiftDimInTerm d cutoff cod)
    | .lamS dom body => .lamS (shiftDimInTerm d cutoff dom) (shiftDimInTerm d cutoff body)
    | .lamF dom body => .lamF (shiftDimInTerm d cutoff dom) (shiftDimInTerm d cutoff body)
    | .appS fn arg => .appS (shiftDimInTerm d cutoff fn) (shiftDimInTerm d cutoff arg)
    | .appF fn arg => .appF (shiftDimInTerm d cutoff fn) (shiftDimInTerm d cutoff arg)
    | .liftFtoS i => .liftFtoS (shiftDimInTerm d cutoff i)
    | .innerUnivalence a => .innerUnivalence (shiftDimInTerm d cutoff a)
    | .innerCoalgebraNu a => .innerCoalgebraNu (shiftDimInTerm d cutoff a)
    | .outerStrictEq l r => .outerStrictEq (shiftDimInTerm d cutoff l) (shiftDimInTerm d cutoff r)
    | .smallnessReplacement a => .smallnessReplacement (shiftDimInTerm d cutoff a)
    | .unitS => .unitS
    | .starS => .starS
    | .sigmaS dom cod => .sigmaS (shiftDimInTerm d cutoff dom) (shiftDimInTerm d cutoff cod)
    | .pairS a b => .pairS (shiftDimInTerm d cutoff a) (shiftDimInTerm d cutoff b)
    | .fstS p => .fstS (shiftDimInTerm d cutoff p)
    | .sndS p => .sndS (shiftDimInTerm d cutoff p)
    | .eqS ty l r => .eqS (shiftDimInTerm d cutoff ty) (shiftDimInTerm d cutoff l) (shiftDimInTerm d cutoff r)
    | .reflS a => .reflS (shiftDimInTerm d cutoff a)
    | .uipS ty l r p q => .uipS (shiftDimInTerm d cutoff ty) (shiftDimInTerm d cutoff l)
        (shiftDimInTerm d cutoff r) (shiftDimInTerm d cutoff p) (shiftDimInTerm d cutoff q)
    | .emptyF => .emptyF
    | .emptyElimF m s => .emptyElimF (shiftDimInTerm d cutoff m) (shiftDimInTerm d cutoff s)
    | .unitF => .unitF
    | .starF => .starF
    | .boolElimF m t f s => .boolElimF (shiftDimInTerm d cutoff m) (shiftDimInTerm d cutoff t)
        (shiftDimInTerm d cutoff f) (shiftDimInTerm d cutoff s)
    | .sigmaF dom cod => .sigmaF (shiftDimInTerm d cutoff dom) (shiftDimInTerm d cutoff cod)
    | .pairF a b => .pairF (shiftDimInTerm d cutoff a) (shiftDimInTerm d cutoff b)
    | .fstF p => .fstF (shiftDimInTerm d cutoff p)
    | .sndF p => .sndF (shiftDimInTerm d cutoff p)
    | .pathType ty a0 a1 =>
      .pathType (shiftDimInTerm d (cutoff + 1) ty) (shiftDimInTerm d cutoff a0) (shiftDimInTerm d cutoff a1)
    | .pathLam body => .pathLam (shiftDimInTerm d (cutoff + 1) body)
    | .pathApp p a0 a1 r =>
      .pathApp (shiftDimInTerm d cutoff p) (shiftDimInTerm d cutoff a0)
        (shiftDimInTerm d cutoff a1) (shiftDimInDim d cutoff r)
    | .coe r r' ty m =>
      .coe (shiftDimInDim d cutoff r) (shiftDimInDim d cutoff r')
        (shiftDimInTerm d (cutoff + 1) ty) (shiftDimInTerm d cutoff m)
    | .hcom r r' ty tubes u0 =>
      .hcom (shiftDimInDim d cutoff r) (shiftDimInDim d cutoff r')
        (shiftDimInTerm d cutoff ty) (shiftDimInTubes d cutoff tubes) (shiftDimInTerm d cutoff u0)
    | .vType r a b f g sec ret =>
      .vType (shiftDimInDim d cutoff r) (shiftDimInTerm d cutoff a) (shiftDimInTerm d cutoff b)
        (shiftDimInTerm d cutoff f) (shiftDimInTerm d cutoff g)
        (shiftDimInTerm d cutoff sec) (shiftDimInTerm d cutoff ret)
    | .vIn r a b => .vIn (shiftDimInDim d cutoff r) (shiftDimInTerm d cutoff a) (shiftDimInTerm d cutoff b)
    | .vProj r a b f v =>
      .vProj (shiftDimInDim d cutoff r) (shiftDimInTerm d cutoff a) (shiftDimInTerm d cutoff b)
        (shiftDimInTerm d cutoff f) (shiftDimInTerm d cutoff v)
    | .wAnima l => .wAnima l
    | .wSup l a f => .wSup l (shiftDimInTerm d cutoff a) (shiftDimInTerm d cutoff f)
    | .wDes l w => .wDes l (shiftDimInTerm d cutoff w)
    | .wElim l m st w =>
      .wElim l (shiftDimInTerm d cutoff m) (shiftDimInTerm d cutoff st) (shiftDimInTerm d cutoff w)
    | .nuAnima l => .nuAnima l
    | .nuIn l a f => .nuIn l (shiftDimInTerm d cutoff a) (shiftDimInTerm d cutoff f)
    | .nuDes l c => .nuDes l (shiftDimInTerm d cutoff c)
    | .nuCorec l s sh st s0 =>
      .nuCorec l (shiftDimInTerm d cutoff s) (shiftDimInTerm d cutoff sh)
        (shiftDimInTerm d cutoff st) (shiftDimInTerm d cutoff s0)
    | .nuUniq l s sh st h hp s0 =>
      .nuUniq l (shiftDimInTerm d cutoff s) (shiftDimInTerm d cutoff sh)
        (shiftDimInTerm d cutoff st) (shiftDimInTerm d cutoff h)
        (shiftDimInTerm d cutoff hp) (shiftDimInTerm d cutoff s0)

  def shiftDimInTubes (d cutoff : Nat) : Tubes → Tubes
    | .nil => .nil
    | .cons c b rest =>
      .cons (shiftDimInCof d cutoff c) (shiftDimInTerm d (cutoff + 1) b) (shiftDimInTubes d cutoff rest)
end

mutual
  /-- Substitute `s` for dimension variable `j` in `Term`. -/
  def substDimInTerm (j : Nat) (s : Dim) : Term → Term
    | .univS l => .univS l
    | .univF l => .univF l
    | .boolS => .boolS
    | .boolF => .boolF
    | .trueF => .trueF
    | .falseF => .falseF
    | .var idx => .var idx
    | .piS dom cod => .piS (substDimInTerm j s dom) (substDimInTerm j s cod)
    | .piF dom cod => .piF (substDimInTerm j s dom) (substDimInTerm j s cod)
    | .lamS dom body => .lamS (substDimInTerm j s dom) (substDimInTerm j s body)
    | .lamF dom body => .lamF (substDimInTerm j s dom) (substDimInTerm j s body)
    | .appS fn arg => .appS (substDimInTerm j s fn) (substDimInTerm j s arg)
    | .appF fn arg => .appF (substDimInTerm j s fn) (substDimInTerm j s arg)
    | .liftFtoS i => .liftFtoS (substDimInTerm j s i)
    | .innerUnivalence a => .innerUnivalence (substDimInTerm j s a)
    | .innerCoalgebraNu a => .innerCoalgebraNu (substDimInTerm j s a)
    | .outerStrictEq l r => .outerStrictEq (substDimInTerm j s l) (substDimInTerm j s r)
    | .smallnessReplacement a => .smallnessReplacement (substDimInTerm j s a)
    | .unitS => .unitS
    | .starS => .starS
    | .sigmaS dom cod => .sigmaS (substDimInTerm j s dom) (substDimInTerm j s cod)
    | .pairS a b => .pairS (substDimInTerm j s a) (substDimInTerm j s b)
    | .fstS p => .fstS (substDimInTerm j s p)
    | .sndS p => .sndS (substDimInTerm j s p)
    | .eqS ty l r => .eqS (substDimInTerm j s ty) (substDimInTerm j s l) (substDimInTerm j s r)
    | .reflS a => .reflS (substDimInTerm j s a)
    | .uipS ty l r p q => .uipS (substDimInTerm j s ty) (substDimInTerm j s l)
        (substDimInTerm j s r) (substDimInTerm j s p) (substDimInTerm j s q)
    | .emptyF => .emptyF
    | .emptyElimF m sc => .emptyElimF (substDimInTerm j s m) (substDimInTerm j s sc)
    | .unitF => .unitF
    | .starF => .starF
    | .boolElimF m t f sc => .boolElimF (substDimInTerm j s m) (substDimInTerm j s t)
        (substDimInTerm j s f) (substDimInTerm j s sc)
    | .sigmaF dom cod => .sigmaF (substDimInTerm j s dom) (substDimInTerm j s cod)
    | .pairF a b => .pairF (substDimInTerm j s a) (substDimInTerm j s b)
    | .fstF p => .fstF (substDimInTerm j s p)
    | .sndF p => .sndF (substDimInTerm j s p)
    | .pathType ty a0 a1 =>
      .pathType (substDimInTerm (j + 1) s ty) (substDimInTerm j s a0) (substDimInTerm j s a1)
    | .pathLam body => .pathLam (substDimInTerm (j + 1) s body)
    | .pathApp p a0 a1 r =>
      .pathApp (substDimInTerm j s p) (substDimInTerm j s a0)
        (substDimInTerm j s a1) (substDimInDim j s r)
    | .coe r r' ty m =>
      .coe (substDimInDim j s r) (substDimInDim j s r')
        (substDimInTerm (j + 1) s ty) (substDimInTerm j s m)
    | .hcom r r' ty tubes u0 =>
      .hcom (substDimInDim j s r) (substDimInDim j s r')
        (substDimInTerm j s ty) (substDimInTubes j s tubes) (substDimInTerm j s u0)
    | .vType r a b f g sec ret =>
      .vType (substDimInDim j s r) (substDimInTerm j s a) (substDimInTerm j s b)
        (substDimInTerm j s f) (substDimInTerm j s g)
        (substDimInTerm j s sec) (substDimInTerm j s ret)
    | .vIn r a b => .vIn (substDimInDim j s r) (substDimInTerm j s a) (substDimInTerm j s b)
    | .vProj r a b f v =>
      .vProj (substDimInDim j s r) (substDimInTerm j s a) (substDimInTerm j s b)
        (substDimInTerm j s f) (substDimInTerm j s v)
    | .wAnima l => .wAnima l
    | .wSup l a f => .wSup l (substDimInTerm j s a) (substDimInTerm j s f)
    | .wDes l w => .wDes l (substDimInTerm j s w)
    | .wElim l m st w =>
      .wElim l (substDimInTerm j s m) (substDimInTerm j s st) (substDimInTerm j s w)
    | .nuAnima l => .nuAnima l
    | .nuIn l a f => .nuIn l (substDimInTerm j s a) (substDimInTerm j s f)
    | .nuDes l c => .nuDes l (substDimInTerm j s c)
    | .nuCorec l s' sh st s0 =>
      .nuCorec l (substDimInTerm j s s') (substDimInTerm j s sh)
        (substDimInTerm j s st) (substDimInTerm j s s0)
    | .nuUniq l s' sh st h hp s0 =>
      .nuUniq l (substDimInTerm j s s') (substDimInTerm j s sh)
        (substDimInTerm j s st) (substDimInTerm j s h)
        (substDimInTerm j s hp) (substDimInTerm j s s0)

  def substDimInTubes (j : Nat) (s : Dim) : Tubes → Tubes
    | .nil => .nil
    | .cons c b rest =>
      .cons (substDimInCof j s c) (substDimInTerm (j + 1) s b) (substDimInTubes j s rest)
end

mutual
  /-- Check if dimension variable `i` occurs free in `Term`. -/
  def dimOccursInTerm (i : Nat) : Term → Bool
    | .univS _ => false
    | .univF _ => false
    | .boolS => false
    | .boolF => false
    | .trueF => false
    | .falseF => false
    | .var _ => false
    | .piS d c => dimOccursInTerm i d || dimOccursInTerm i c
    | .piF d c => dimOccursInTerm i d || dimOccursInTerm i c
    | .lamS d b => dimOccursInTerm i d || dimOccursInTerm i b
    | .lamF d b => dimOccursInTerm i d || dimOccursInTerm i b
    | .appS f a => dimOccursInTerm i f || dimOccursInTerm i a
    | .appF f a => dimOccursInTerm i f || dimOccursInTerm i a
    | .liftFtoS x => dimOccursInTerm i x
    | .innerUnivalence x => dimOccursInTerm i x
    | .innerCoalgebraNu x => dimOccursInTerm i x
    | .outerStrictEq l r => dimOccursInTerm i l || dimOccursInTerm i r
    | .smallnessReplacement x => dimOccursInTerm i x
    | .unitS => false
    | .starS => false
    | .sigmaS d c => dimOccursInTerm i d || dimOccursInTerm i c
    | .pairS a b => dimOccursInTerm i a || dimOccursInTerm i b
    | .fstS p => dimOccursInTerm i p
    | .sndS p => dimOccursInTerm i p
    | .eqS t l r => dimOccursInTerm i t || dimOccursInTerm i l || dimOccursInTerm i r
    | .reflS a => dimOccursInTerm i a
    | .uipS t l r p q =>
      dimOccursInTerm i t || dimOccursInTerm i l || dimOccursInTerm i r ||
      dimOccursInTerm i p || dimOccursInTerm i q
    | .emptyF => false
    | .emptyElimF m s => dimOccursInTerm i m || dimOccursInTerm i s
    | .unitF => false
    | .starF => false
    | .boolElimF m t f s =>
      dimOccursInTerm i m || dimOccursInTerm i t || dimOccursInTerm i f || dimOccursInTerm i s
    | .sigmaF d c => dimOccursInTerm i d || dimOccursInTerm i c
    | .pairF a b => dimOccursInTerm i a || dimOccursInTerm i b
    | .fstF p => dimOccursInTerm i p
    | .sndF p => dimOccursInTerm i p
    | .pathType ty a0 a1 =>
      dimOccursInTerm (i + 1) ty || dimOccursInTerm i a0 || dimOccursInTerm i a1
    | .pathLam b => dimOccursInTerm (i + 1) b
    | .pathApp p a0 a1 r =>
      dimOccursInTerm i p || dimOccursInTerm i a0 || dimOccursInTerm i a1 || dimOccursInDim i r
    | .coe r r' ty m =>
      dimOccursInDim i r || dimOccursInDim i r' || dimOccursInTerm (i + 1) ty || dimOccursInTerm i m
    | .hcom r r' ty tubes u0 =>
      dimOccursInDim i r || dimOccursInDim i r' || dimOccursInTerm i ty ||
      dimOccursInTubes i tubes || dimOccursInTerm i u0
    | .vType r a b f g sec ret =>
      dimOccursInDim i r || dimOccursInTerm i a || dimOccursInTerm i b ||
      dimOccursInTerm i f || dimOccursInTerm i g || dimOccursInTerm i sec || dimOccursInTerm i ret
    | .vIn r a b => dimOccursInDim i r || dimOccursInTerm i a || dimOccursInTerm i b
    | .vProj r a b f v =>
      dimOccursInDim i r || dimOccursInTerm i a || dimOccursInTerm i b ||
      dimOccursInTerm i f || dimOccursInTerm i v
    | .wAnima _ => false
    | .wSup _ a f => dimOccursInTerm i a || dimOccursInTerm i f
    | .wDes _ w => dimOccursInTerm i w
    | .wElim _ m st w => dimOccursInTerm i m || dimOccursInTerm i st || dimOccursInTerm i w
    | .nuAnima _ => false
    | .nuIn _ a f => dimOccursInTerm i a || dimOccursInTerm i f
    | .nuDes _ c => dimOccursInTerm i c
    | .nuCorec _ s sh st s0 =>
      dimOccursInTerm i s || dimOccursInTerm i sh || dimOccursInTerm i st || dimOccursInTerm i s0
    | .nuUniq _ s sh st h hp s0 =>
      dimOccursInTerm i s || dimOccursInTerm i sh || dimOccursInTerm i st ||
      dimOccursInTerm i h || dimOccursInTerm i hp || dimOccursInTerm i s0

  def dimOccursInTubes (i : Nat) : Tubes → Bool
    | .nil => false
    | .cons c b rest => dimOccursInCof i c || dimOccursInTerm (i + 1) b || dimOccursInTubes i rest
end

/-- Shift free dimension variables in a term context list when entering a dimension binder. -/
def shiftDimInCtx (d cutoff : Nat) : List Term → List Term
  | [] => []
  | ty :: rest => shiftDimInTerm d cutoff ty :: shiftDimInCtx d cutoff rest

end ShiftSubst
end KernelArena
