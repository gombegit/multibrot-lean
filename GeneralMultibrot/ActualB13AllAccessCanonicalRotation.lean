/- Canonical full-access index, with distinct physical residue and
native rotation. The identity d^e d^(p v) A = d^κ A is exact. -/
module
public import GeneralMultibrot.ActualB13CommonFiniteDictionaryForAllAccesses
@[expose] public section
noncomputable section
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd

def actualAccessRotation {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n κ:ℕ):Fin (T.q (n+1)):=
  if h:κ<T.p (n+2) then actualChildOrdinal T (n+1) ⟨κ,h⟩
  else ⟨0,by have:2≤T.q (n+1):=(T.qBound (n+1)).1;omega⟩

theorem actualAccessRotation_exact {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(A:ℕ→ℝ)(n κ:ℕ)(hκ:κ<T.p (n+2)):
    (actualAccessRotation T n κ).val=κ/T.p (n+1)∧
      (d:ℝ)^(κ%T.p (n+1))*rotatedCommonSeed T A n (actualAccessRotation T n κ)=(d:ℝ)^κ*A n:=by
  have hv:(actualAccessRotation T n κ).val=κ/T.p (n+1):=by
    simp[actualAccessRotation,hκ,actualChildOrdinal]
  refine ⟨hv,?_⟩
  rw[rotatedCommonSeed,hv,←mul_assoc,←pow_add,Nat.mod_add_div]

theorem actualAccessRotation_same_two_towers {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd a bound Ba)(Tb:Tower hd b bound Bb)(n κ:ℕ)
    (hp:Ta.p (n+1)=Tb.p (n+1))(hq:Ta.q (n+1)=Tb.q (n+1))
    (hP:Ta.p (n+2)=Tb.p (n+2)):
    Fin.cast hq (actualAccessRotation Ta n κ)=actualAccessRotation Tb n κ:=by
  apply Fin.ext
  by_cases hκ:κ<Ta.p (n+2)
  · have hκ':κ<Tb.p (n+2):=hP ▸ hκ
    simp[actualAccessRotation,hκ,hκ',actualChildOrdinal,hp]
  · have hκ':¬κ<Tb.p (n+2):=by simpa only[←hP] using hκ
    simp[actualAccessRotation,hκ,hκ']

theorem actualAccessDivider_eq_absolute_iterate
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n κ:ℕ):
    phaseDivider T n ⟨κ%T.p n,Nat.mod_lt _ (T.p_pos _)⟩=
      (criticalIter d c)^[κ] (T.cell (n+1)).y:=by
  have hPer:=(actual_next_state_anchor hd (T.qBound n).1 (T.yPeriod n)
    (T.L n) (T.L (n+1)) (T.cell n) (T.cell (n+1))).1.periodic.2
  exact (show Function.IsPeriodicPt (criticalIter d c) (T.p n) (T.cell (n+1)).y from hPer).iterate_mod_apply κ

end GeneralMultibrot.ActualNormalizedFilledEnd
