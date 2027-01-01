/- Exact rank descent on the literal physical paired state
through its complete true periodic child cycle. The critical
crossing division occurs once per cycle and no step can
increase the rank. Thus in every actual periodic petal there is a genuine
rank-zero vertical and a same-proper-class simple geometric
vertical avoiding the fixed horizontal family. Only the rank
representative has zero older-cut intersections.
Recovered source pending fresh kernel revalidation. -/
module
public import GeneralMultibrot.ActualALPeriodicPairStep

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualALStageFineSetup GeneralMultibrot.ActualALStageRegistry
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
noncomputable section
open GeneralMultibrot.ActualPhaseARelativeAttachment (ReturnGeom)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2500000

variable {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}
variable {St:StageStep hd c H L a i₀}
variable {B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L)}
variable {X Bad:Set ℂ}{κ:Type*}{δ:κ→C(I,ℂ)}

def PeriodicPairState.changePetal {j k:ℕ}
    (P:PeriodicPairState St B X Bad δ j)
    (hPet:P.x∈(criticalIter d c)^[k] '' littleFill L):
    PeriodicPairState St B X Bad δ k:=
  ⟨P.i,P.x,P.z,P.rank,P.geom,P.α,P.β,P.sameLow,P.sameHigh,P.rankPhys,P.geomPhys,
    hPet,P.coarse,P.safe,P.cutFree,P.cap,P.capFree,P.simple,P.avoid,P.cuts,P.cutExact⟩

theorem actual_AL_periodic_pair_cycle_termination (hp:0<p)(hq:0<q)(R:ReturnGeom L)
    (hStep:∀j<p*q,∀U:PeriodicPairState St B X Bad δ (j+1),
      ∃V:PeriodicPairState St B X Bad δ j,V.cuts.card≤U.cuts.card∧(j=0→d*V.cuts.card≤U.cuts.card))
    {s:ℕ}(hs:s≤p*q)(U:PeriodicPairState St B X Bad δ s):
    ∀t≤p*q,∃V:PeriodicPairState St B X Bad δ t,V.cuts=∅:=by
  classical
  have hCycle:(criticalIter d c)^[p*q] '' littleFill L=littleFill L:=by
    rw [actual_little_phase_image_mod hd L R.Ueq R.Vconn R.Vbounded R.zero,Nat.mod_self]
    simp
  have hDown:∀m k:ℕ,k≤m→m≤p*q→∀P:PeriodicPairState St B X Bad δ m,
      ∃Q:PeriodicPairState St B X Bad δ k,Q.cuts.card≤P.cuts.card:=by
    intro m
    induction m with
    | zero=>
      intro k hk hm P
      have he:k=0:=by omega
      subst k
      exact ⟨P,le_rfl⟩
    | succ m ih=>
      intro k hk hm P
      by_cases he:k=m+1
      · subst k
        exact ⟨P,le_rfl⟩
      · obtain ⟨P',hP',_⟩:=hStep m (by omega) P
        obtain ⟨Q,hQ⟩:=ih k (by omega) (by omega) P'
        exact ⟨Q,hQ.trans hP'⟩
  obtain ⟨U₀,hU₀⟩:=hDown s 0 (by omega) hs U
  let A:ℕ→Prop:=fun r=>∃P:PeriodicPairState St B X Bad δ 0,P.cuts.card=r
  have hA:∃r,A r:=⟨U₀.cuts.card,U₀,rfl⟩
  let r:=Nat.find hA
  obtain ⟨P₀,hP₀⟩:=Nat.find_spec hA
  have hM:∀P:PeriodicPairState St B X Bad δ 0,r≤P.cuts.card:=fun P=>Nat.find_min' hA ⟨P,rfl⟩
  let Ptop:=P₀.changePetal (k:=p*q) (by rw [hCycle];simpa using P₀.petal)
  have hpq:0<p*q:=Nat.mul_pos hp hq
  obtain ⟨P1,hP1⟩:=hDown (p*q) 1 (by omega) le_rfl Ptop
  obtain ⟨P0',_,hGain⟩:=hStep 0 hpq P1
  have hD:d*P0'.cuts.card≤r:=(hGain rfl).trans (by exact hP1.trans hP₀.le)
  have hMin:=hM P0'
  have hr:r=0:=by
    by_contra h
    have hpos:0<r:=Nat.pos_of_ne_zero h
    nlinarith [Nat.mul_le_mul_left d hMin,show 2≤d from hd]
  have hP0:P₀.cuts.card=0:=hP₀.trans hr
  intro t ht
  obtain ⟨V,hV⟩:=hDown (p*q) t ht le_rfl Ptop
  have hV0:V.cuts.card=0:=Nat.eq_zero_of_le_zero (by simpa [Ptop,PeriodicPairState.changePetal,hP0] using hV)
  exact ⟨V,Finset.card_eq_zero.mp hV0⟩

end GeneralMultibrot.ActualALMeasuredSelection
