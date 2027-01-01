/-
Literal reindexing of named physical sewn end charts along
equal physical compact domains: no chart is reselected. Every
coordinate field used by a later canonical or measured family
is unchanged. Source recovery, unverified.
-/
module
public import GeneralMultibrot.ActualDLDoubleSewnEmbedding
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower
public import GeneralMultibrot.ActualNestedFilledEndInclusion
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualNestedFilledEndInclusion
namespace GeneralMultibrot.ActualDLDoubleSewnEmbedding
set_option autoImplicit false

def reindexFilled {Y Y' K K':Set ℂ}(hY:Y=Y')(hK:K=K')(A:FilledEnd Y K):FilledEnd Y' K':=by
  cases hY
  cases hK
  exact A

@[simp] theorem reindexFilled_D {Y Y' K K':Set ℂ}(hY:Y=Y')(hK:K=K')(A:FilledEnd Y K):
    (reindexFilled hY hK A).D=A.D:=by cases hY;cases hK;rfl
@[simp] theorem reindexFilled_C {Y Y' K K':Set ℂ}(hY:Y=Y')(hK:K=K')(A:FilledEnd Y K):
    (reindexFilled hY hK A).C=A.C:=by cases hY;cases hK;rfl
@[simp] theorem reindexFilled_Q {Y Y' K K':Set ℂ}(hY:Y=Y')(hK:K=K')(A:FilledEnd Y K):
    (reindexFilled hY hK A).Q=A.Q:=by cases hY;cases hK;rfl
@[simp] theorem reindexFilled_H {Y Y' K K':Set ℂ}(hY:Y=Y')(hK:K=K')(A:FilledEnd Y K):
    (reindexFilled hY hK A).H=A.H:=by cases hY;cases hK;rfl
@[simp] theorem reindexFilled_V {Y Y' K K':Set ℂ}(hY:Y=Y')(hK:K=K')(A:FilledEnd Y K):
    (reindexFilled hY hK A).V=A.V:=by cases hY;cases hK;rfl
@[simp] theorem reindexFilled_P {Y Y' K K':Set ℂ}(hY:Y=Y')(hK:K=K')(A:FilledEnd Y K):
    (reindexFilled hY hK A).P=A.P:=by cases hY;cases hK;rfl
@[simp] theorem reindexFilled_h {Y Y' K K':Set ℂ}(hY:Y=Y')(hK:K=K')(A:FilledEnd Y K):
    (reindexFilled hY hK A).h=A.h:=by cases hY;cases hK;rfl
@[simp] theorem reindexFilled_φ {Y Y' K K':Set ℂ}(hY:Y=Y')(hK:K=K')(A:FilledEnd Y K):
    (reindexFilled hY hK A).φ=A.φ:=by cases hY;cases hK;rfl
@[simp] theorem reindexFilled_θ {Y Y' K K':Set ℂ}(hY:Y=Y')(hK:K=K')(A:FilledEnd Y K):
    (reindexFilled hY hK A).θ=A.θ:=by cases hY;cases hK;rfl
@[simp] theorem reindexFilled_J {Y Y' K K':Set ℂ}(hY:Y=Y')(hK:K=K')(A:FilledEnd Y K):
    (reindexFilled hY hK A).J=A.J:=by cases hY;cases hK;rfl

def reindexMarkedReturn {Y Y' K K' Z Z' L L':Set ℂ}
    (hY:Y=Y')(hK:K=K')(hZ:Z=Z')(hL:L=L')
    {A:FilledEnd Y K}{B:FilledEnd Z L}{F:ℂ→ℂ}{d:ℕ}
    (R:MarkedReturn A B F d):
    MarkedReturn (reindexFilled hY hK A) (reindexFilled hZ hL B) F d:=by
  cases hY;cases hK;cases hZ;cases hL;exact R

@[simp] theorem reindexMarkedReturn_G {Y Y' K K' Z Z' L L':Set ℂ}
    (hY:Y=Y')(hK:K=K')(hZ:Z=Z')(hL:L=L')
    {A:FilledEnd Y K}{B:FilledEnd Z L}{F:ℂ→ℂ}{d:ℕ}
    (R:MarkedReturn A B F d):
    (reindexMarkedReturn hY hK hZ hL R).G=R.G:=by cases hY;cases hK;cases hZ;cases hL;rfl

def unindexMarkedReturn {Y Y' K K' Z Z' L L':Set ℂ}
    (hY:Y=Y')(hK:K=K')(hZ:Z=Z')(hL:L=L')
    {A:FilledEnd Y K}{B:FilledEnd Z L}{F:ℂ→ℂ}{d:ℕ}
    (R:MarkedReturn (reindexFilled hY hK A) (reindexFilled hZ hL B) F d):
    MarkedReturn A B F d:=by cases hY;cases hK;cases hZ;cases hL;exact R

def reindexNestedInclusion {Y Y' K K' Z Z' L L':Set ℂ}
    (hY:Y=Y')(hK:K=K')(hZ:Z=Z')(hL:L=L')
    {A:FilledEnd Y K}{B:FilledEnd Z L}
    (R:NestedInclusion A B):
    NestedInclusion (reindexFilled hY hK A) (reindexFilled hZ hL B):=by
  cases hY;cases hK;cases hZ;cases hL;exact R

@[simp] theorem reindexNestedInclusion_G {Y Y' K K' Z Z' L L':Set ℂ}
    (hY:Y=Y')(hK:K=K')(hZ:Z=Z')(hL:L=L')
    {A:FilledEnd Y K}{B:FilledEnd Z L}
    (R:NestedInclusion A B):
    (reindexNestedInclusion hY hK hZ hL R).G=R.G:=by cases hY;cases hK;cases hZ;cases hL;rfl

end GeneralMultibrot.ActualDLDoubleSewnEmbedding
