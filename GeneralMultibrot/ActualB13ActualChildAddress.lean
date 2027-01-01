/-  Canonical absolute address of a real child and actual
same-grid ancestor; no independent branch or access choice. -/
module
public import GeneralMultibrot.ActualB13CommonStagePairedLiteralBridge
@[expose] public section
noncomputable section
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd

def actualChildParent {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(κ:Fin (T.p (n+1))):Fin (T.p n):=
  ⟨κ.val%T.p n,Nat.mod_lt _ (T.p_pos n)⟩

def actualChildOrdinal {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(κ:Fin (T.p (n+1))):Fin (T.q n):=
  ⟨κ.val/T.p n,(Nat.div_lt_iff_lt_mul (T.p_pos n)).2
    (by rw [Nat.mul_comm]; exact κ.isLt)⟩

theorem actualChildParentOrdinal {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(κ:Fin (T.p (n+1))):
    T.child n (actualChildParent T n κ) (actualChildOrdinal T n κ)=κ:=by
  apply Fin.ext
  change κ.val/T.p n*T.p n+κ.val%T.p n=κ.val
  rw[mul_comm _ (T.p n),add_comm]
  exact Nat.mod_add_div _ _

theorem actualChildParentSameResidue {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd a bound Ba)(Tb:Tower hd b bound Bb)(n:ℕ)
    (hp:Ta.p n=Tb.p n)(hP:Ta.p (n+1)=Tb.p (n+1))
    (κ:Fin (Ta.p (n+1))):
    (actualChildParent Ta n κ).val=(actualChildParent Tb n (Fin.cast hP κ)).val:=by
  simp[actualChildParent,hp]

end GeneralMultibrot.ActualNormalizedFilledEnd
