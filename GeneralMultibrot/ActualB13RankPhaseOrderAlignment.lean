/- Exact finite rank list alignment from genuine common model
circle phases. Within one chosen turn the real representatives
are unique, and the sorted finite rank permutation is literally
the identity. Hence no arbitrary d=2 crossover or modulo-only
deck conclusion is used. -/
module
public import GeneralMultibrot.ActualB13RawRankOrder
@[expose] public section
noncomputable section
open Set Function GeneralMultibrot
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1000000

theorem actual_ordered_rank_self_eq {d:ℕ}(j:Fin d→Fin d)(hj:StrictMono j):j=id:=by
  let E:Fin d≃o Fin d:=
    {toEquiv:=Equiv.ofBijective j ⟨hj.injective,Finite.surjective_of_injective hj.injective⟩
     map_rel_iff':=fun {_ _}=>hj.le_iff_le}
  have hE:E=OrderIso.refl _:=Subsingleton.elim _ _
  exact congrArg DFunLike.coe hE

theorem actual_rank_phase_order_alignment {d:ℕ}{A B α:ℝ}(hAB:B<A+1)
    (U V:Fin d→ℝ)(hU:StrictMono U)(hV:StrictMono V)
    (hUB:∀i,U i∈Icc A B)(hVB:∀i,V i∈Icc (A+α) (B+α))
    (hPhase:∀i,∃j,phaseAngle (U i+α)=phaseAngle (V j)):
    ∀i:Fin d,U i+α=V i:=by
  classical
  choose j hj using hPhase
  have hEq(i:Fin d):U i+α=V (j i):=
    actual_rank_real_phase_unique (show B+α<A+α+1 by linarith)
      ⟨by linarith[(hUB i).1],by linarith[(hUB i).2]⟩ (hVB (j i)) (hj i)
  have hjM:StrictMono j:=by
    intro i k hik
    apply hV.lt_iff_lt.1
    rw[←hEq i,←hEq k]
    linarith[hU hik]
  have he:=actual_ordered_rank_self_eq j hjM
  intro i
  simpa[he] using hEq i

theorem actual_aligned_raw_band_right_end {d:ℕ}{D A B A' B' α:ℝ}(hD:0<D)
    (hA:A'=A+α)(hB:B'=B+α)
    (U V U' V':Fin d→ℝ)(k k':Fin d→ℤ)
    (hU:∀i,D*U i=A+k i)(hV:∀i,D*V i=B+k i)
    (hU':∀i,D*U' i=A'+k' i)(hV':∀i,D*V' i=B'+k' i)
    (hEq:∀i,U i+α=U' i):
    ∀i:Fin d,V i+α=V' i:=by
  intro i
  have hWidth:D*(V i-U i)=D*(V' i-U' i):=by
    rw[mul_sub,mul_sub,hV,hU,hV',hU',hA,hB]
    ring
  have he:V i-U i=V' i-U' i:=mul_left_cancel₀ hD.ne' hWidth
  linarith[hEq i]

end GeneralMultibrot.ActualNormalizedFilledEnd
