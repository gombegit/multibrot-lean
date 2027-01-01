/- Exact selected rank alignment under one circular successor seed,
and common-F adapter for a finite global paired rank registry. Every
right cap is shifted at BOTH endpoints by the SAME integer, including
the proper partial terminal cap. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualB13StableBridgeFromPairedRankRegistry
public import GeneralMultibrot.ActualB13CapCommonDeck
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_partial_rank_common_deck {d n m:ℕ}{hd:2≤d}
    {a b x y:ℂ}{A B A' B' H H':ℝ}{K W K' W':Set ℂ}
    (R:RawRankCensus hd a n x A B H K W)
    (S:RawRankCensus hd b m y A' B' H' K' W')
    {k:ℤ}(hA:A'=A+k)(hB:B'=B+k)(hBA:B<A+1)
    (hShift:∀j:Fin d,S.Uall j=R.Uall j+k∧S.Vall j=R.Vall j+k)
    {i j:Fin d}{α β:ℝ}
    (ha:R.Uall i<α∧α<R.Vall i)(hb:S.Uall j<β∧β<S.Vall j)
    (hPhase:phaseAngle α=phaseAngle β):
    i=j∧β=α+k:=by
  have h₁:α+(k:ℝ)∈Icc A' B':=by
    rw[hA,hB]
    exact ⟨by linarith[(R.bounds i).1,ha.1],by linarith[(R.bounds i).2.2,ha.2]⟩
  have h₂:β∈Icc A' B':=
    ⟨(S.bounds j).1.trans hb.1.le,hb.2.le.trans (S.bounds j).2.2⟩
  have hBA':B'<A'+1:=by rw[hA,hB];linarith
  have hp:phaseAngle (α+(k:ℝ))=phaseAngle β:=by rw[phaseAngle_add_int];exact hPhase
  have he:α+(k:ℝ)=β:=actual_rank_angle_phase_inj hBA' h₁ h₂ hp
  have hInside:S.Uall i<β∧β<S.Vall i:=by
    rw[(hShift i).1,(hShift i).2,←he]
    exact ⟨add_lt_add_left ha.1 _,add_lt_add_left ha.2 _⟩
  refine ⟨?_,he.symm⟩
  rcases lt_trichotomy i j with hij|hij|hji
  · have hsep:=S.separation i j hij
    exfalso
    linarith[hInside.2,hsep,hb.1]
  · exact hij
  · have hsep:=S.separation j i hji
    exfalso
    linarith[hb.2,hsep,hInside.1]

theorem actual_forward_rank_cap_common_deck {d:ℕ}(hd:2≤d)
    (c x y:ℂ)(A B H:ℝ)(i:ℕ)(k:ℤ):
    directPhysicalRankCap hd c x y ((d:ℝ)^i*(A+k)) ((d:ℝ)^i*(B+k)) H=
      directPhysicalRankCap hd c x y ((d:ℝ)^i*A) ((d:ℝ)^i*B) H:=by
  let k' : ℤ:=(d:ℤ)^i*k
  have hk':(k':ℝ)=(d:ℝ)^i*(k:ℝ):=by dsimp[k'];push_cast <;> ring
  rw[show (d:ℝ)^i*(A+k)=(d:ℝ)^i*A+(k':ℝ) by rw[hk'];ring,
    show (d:ℝ)^i*(B+k)=(d:ℝ)^i*B+(k':ℝ) by rw[hk'];ring]
  exact actual_direct_cap_common_deck hd c x y ((d:ℝ)^i*A) ((d:ℝ)^i*B) H k'

/-- The label dictionary is the finite actual original/model registry
after one marked original Q and one calibrated F. The same global F
supplies all arcs; the two functions below only point to its existing
registry occurrences, they never choose a replacement cap. -/
theorem actual_stable_bridge_from_common_deck_registry
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}
    {ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (F:ℂ→ℂ)(n i M:ℕ)
    (k:ℤ)(hA:(Tb.cell (n+2)).A=(Ta.cell (n+2)).A+k)
    (hB:(Tb.cell (n+2)).B=(Ta.cell (n+2)).B+k)
    (hBA:(Ta.cell (n+2)).B<(Ta.cell (n+2)).A+1)
    (hShift:∀j:Fin d,
      (Sb.metadata n).Census.Uall j=(Sa.metadata n).Census.Uall j+k∧
      (Sb.metadata n).Census.Vall j=(Sa.metadata n).Census.Vall j+k)
    (hSeed:phaseAngle (Sa.seedAngle (n+1))=phaseAngle (Sb.seedAngle (n+1)))
    {ι:Type*}(X Y:ι→ℂ)(B:ι→ℝ)(L R:Fin d→ι)(e:ι)
    (hL:∀j:Fin d,
      X (L j)=(criticalIter d a)^[i] ((Sa.metadata n).Census.v j)∧
      Y (L j)=(criticalIter d b)^[i] ((Sb.metadata n).Census.v j)∧
      phaseAngle ((d:ℝ)^i*(Sa.metadata n).Census.Uall j)=phaseAngle (B (L j)))
    (hR:∀j:Fin d,
      X (R j)=(criticalIter d a)^[i] ((Sa.metadata n).Census.w j)∧
      Y (R j)=(criticalIter d b)^[i] ((Sb.metadata n).Census.w j)∧
      phaseAngle ((d:ℝ)^i*(Sa.metadata n).Census.Vall j)=phaseAngle (B (R j)))
    (hE:X e=(criticalIter d a)^[i] (Ta.cell (n+3)).y∧
      Y e=(criticalIter d b)^[i] (Tb.cell (n+3)).y∧
      phaseAngle ((d:ℝ)^i*(Sa.metadata n).α)=phaseAngle (B e))
    (hCap:∀u v:ι,∀U V s s':ℝ,phaseAngle U=phaseAngle (B u)→
      phaseAngle V=phaseAngle (B v)→0<s→0<s'→Lnd (finitePostcritical d b M)ᶜ
      (F∘directPhysicalRankCap hd a (X u) (X v) U V s)
      (directPhysicalRankCap hd b (Y u) (Y v) U V s')):
    Lnd (finitePostcritical d b M)ᶜ
      (F∘(criticalIter d a)^[i]∘Sa.bridge n) ((criticalIter d b)^[i]∘Sb.bridge n):=by
  let A:=Sa.metadata n
  let D:=Sb.metadata n
  have hPhase:phaseAngle A.α=phaseAngle D.α:=
    (Sa.metaPhase n).trans (hSeed.trans (Sb.metaPhase n).symm)
  obtain ⟨hK,hα⟩:=actual_partial_rank_common_deck A.Census D.Census hA hB hBA hShift A.alphaInside D.alphaInside hPhase
  let s:ℝ:=(d:ℝ)^i*(1/(d:ℝ)^(Ta.p (n+2)))
  let s':ℝ:=(d:ℝ)^i*(1/(d:ℝ)^(Tb.p (n+2)))
  have hs:0<s:=by dsimp[s];positivity
  have hs':0<s':=by dsimp[s'];positivity
  have hAll(j:Fin d):Lnd (finitePostcritical d b M)ᶜ
      (F∘directPhysicalRankCap hd a ((criticalIter d a)^[i] (A.Census.v j)) ((criticalIter d a)^[i] (A.Census.w j))
        ((d:ℝ)^i*A.Census.Uall j) ((d:ℝ)^i*A.Census.Vall j) s)
      (directPhysicalRankCap hd b ((criticalIter d b)^[i] (D.Census.v j)) ((criticalIter d b)^[i] (D.Census.w j))
        ((d:ℝ)^i*D.Census.Uall j) ((d:ℝ)^i*D.Census.Vall j) s'):=by
    have hh:=hCap (L j) (R j) ((d:ℝ)^i*A.Census.Uall j) ((d:ℝ)^i*A.Census.Vall j) s s'
      (hL j).2.2 (hR j).2.2 hs hs'
    rw[(hL j).1,(hR j).1,(hL j).2.1,(hR j).2.1] at hh
    rw[(hShift j).1,(hShift j).2,actual_forward_rank_cap_common_deck hd b _ _ _ _ _ i k]
    exact hh
  have hPartial:Lnd (finitePostcritical d b M)ᶜ
      (F∘directPhysicalRankCap hd a ((criticalIter d a)^[i] (A.Census.v A.k)) ((criticalIter d a)^[i] (Ta.cell (n+3)).y)
        ((d:ℝ)^i*A.Census.Uall A.k) ((d:ℝ)^i*A.α) s)
      (directPhysicalRankCap hd b ((criticalIter d b)^[i] (D.Census.v D.k)) ((criticalIter d b)^[i] (Tb.cell (n+3)).y)
        ((d:ℝ)^i*D.Census.Uall D.k) ((d:ℝ)^i*D.α) s'):=by
    have hh:=hCap (L A.k) e ((d:ℝ)^i*A.Census.Uall A.k) ((d:ℝ)^i*A.α) s s'
      (hL A.k).2.2 hE.2.2 hs hs'
    rw[(hL A.k).1,hE.1,(hL A.k).2.1,hE.2.1] at hh
    rw[←hK,(hShift A.k).1,hα,actual_forward_rank_cap_common_deck hd b _ _ _ _ _ i k]
    exact hh
  have hj:0<d:=by omega
  have hStart:F ((criticalIter d a)^[i] (Ta.cell (n+2)).y)=
      (criticalIter d b)^[i] (Tb.cell (n+2)).y:=by
    have hh:=(hAll ⟨0,hj⟩).ends.1
    simpa only[Function.comp_apply,directPhysicalRankCap,if_true,if_pos rfl,A.Census.v0,D.Census.v0] using hh
  exact actual_stable_bridge_from_paired_rank_classes Sa Sb F n i M hK hStart
    (fun j _=>hAll j) hPartial
end GeneralMultibrot.ActualNormalizedFilledEnd
