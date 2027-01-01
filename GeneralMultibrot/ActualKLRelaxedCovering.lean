/-
KL principal-nest numerical descent with an arbitrary larger fixed
universal Covering coefficient. Drach's finite-degree hyperbolic proof
can therefore use relaxed constants without altering the dynamical
theorem or the exact planar quasi-additivity law.
-/
module
public import GeneralMultibrot.ActualKLConditionalBounds
public import GeneralMultibrot.ActualPlanarQuasiAdditivity

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualKLNumericPacking
open GeneralMultibrot.ActualKLFiberTelescope GeneralMultibrot.ActualKLDynastyNest
open GeneralMultibrot.ActualPairedModifiedNest GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualKLPhysicalPackingFull
open GeneralMultibrot.ActualKLConditionalBounds GeneralMultibrot.ActualPlanarQuasiAdditivity
namespace GeneralMultibrot.ActualKLRelaxedCovering
set_option maxHeartbeats 10000000

def RelaxedCoveringLaw (coef:ℕ) : Prop:=
  ∀(eta:ℝ),0 < eta→∀D:ℕ,0<D→∃eps:ℝ,0<eps∧
    ∀(d n:ℕ)(c:ℂ)(U A' A V B' B:Set ℂ)(D':ℕ),2≤d→
      RingTriple U A' A→RingTriple V B' B→
      ActualProperMap ((criticalIter d c)^[n]) U V→
      ActualProperMap ((criticalIter d c)^[n]) A' B'→
      ActualProperMap ((criticalIter d c)^[n]) A B→
      FiberBound ((criticalIter d c)^[n]) U V D→
      FiberBound ((criticalIter d c)^[n]) A' B' D'→
      eta*physicalMod U A<physicalMod B' B→physicalMod U A<eps→
      physicalMod V B<((coef:ℝ)/eta)*(D':ℝ)^2*physicalMod U A

theorem actual_kl_small_mod_descends_of_relaxed_analytic_laws {A d m q:ℕ} (hA:2≤A) (hd:2≤d)
    (hq:5≤q) (hm:m<2^(q-5)) (hmLarge:2048*A^2*d^23<m)
    (hCov:RelaxedCoveringLaw A) (hQA:QuasiAdditivityLaw):
    ∃eps:ℝ,0<eps∧
      ∀(c:ℂ)(V0 B Vq Wq:Set ℂ)(mu:ℕ→ℝ)(P:ActualNumericPacking d m q c V0 B Vq Wq mu),
        mu q<eps→∃p<q,mu p<mu q/2:=by
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hAR:0<(A:ℝ):=by exact_mod_cast (show 0<A by omega)
  let etaC:ℝ:=1/(4*(d:ℝ))
  let etaQ:ℝ:=1/(32*(A:ℝ)*(d:ℝ)^12)
  have hEtaC:0<etaC:=by dsimp [etaC];positivity
  have hEtaQ:0<etaQ:=by dsimp [etaQ];positivity
  obtain ⟨epsC,hEpsC,hCover⟩:=hCov etaC hEtaC (d^(2*q+m)) (by positivity)
  obtain ⟨deltaQ,hDeltaQ,hQuasi⟩:=hQA etaQ hEtaQ (m+1) (by omega)
  let eps:=min epsC (deltaQ/(8*(A:ℝ)*(d:ℝ)^11))
  refine ⟨eps,lt_min hEpsC (by positivity),?_⟩
  intro c V0 B Vq Wq mu P hSmall
  have hMu:0<mu q:=P.modFinal ▸ physicalMod_pos P.Jvq P.Jwq P.finalNest
  by_cases hBad:∃j∈P.J,physicalMod (P.outer j) (P.inner j)<mu q/(2*(d:ℝ))
  · obtain ⟨j,hj,hBad⟩:=hBad
    refine ⟨P.earlier,P.earlier_lt,?_⟩
    have hB:mu P.earlier≤(d:ℝ)*physicalMod (P.outer j) (P.inner j):=(P.geometry j hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hL: (d:ℝ)*physicalMod (P.outer j) (P.inner j)<mu q/2:=by
      calc
        _ < (d:ℝ)*(mu q/(2*(d:ℝ))):=mul_lt_mul_of_pos_left hBad hdR
        _=mu q/2:=by field_simp [hdR.ne',hAR.ne']
    exact hB.trans_lt hL
  push_neg at hBad
  let delta:=8*(A:ℝ)*(d:ℝ)^11*mu q
  have hdelt:0<delta:=by dsimp [delta];positivity
  have hdeltaQ:delta<deltaQ:=by
    dsimp [eps] at hSmall
    dsimp [delta]
    have hx:mu q<deltaQ/(8*(A:ℝ)*(d:ℝ)^11):=hSmall.trans_le (min_le_right _ _)
    have hD:0<8*(A:ℝ)*(d:ℝ)^11:=by positivity
    rw [lt_div_iff₀ hD] at hx
    simpa only [mul_comm] using hx
  have hJPos:0<P.J.card:=by have:=P.many;omega
  have hJLe:P.J.card≤m+1:=by
    simpa only [card_range] using Finset.card_le_card P.subsetRange
  have hScale:etaQ*delta=mu q/(4*(d:ℝ)):=by
    dsimp [etaQ,delta]
    field_simp [hdR.ne',hAR.ne']
    <;> ring
  have hGap:mu q/(4*(d:ℝ))<mu q/(2*(d:ℝ)):=by
    have h2:0<2*(d:ℝ):=by positivity
    have h4:0<4*(d:ℝ):=by positivity
    apply (div_lt_div_iff₀ h4 h2).2
    nlinarith [mul_pos hMu hdR]
  have hTerms(j:ℕ)(hj:j∈P.J):
      RingTriple B (P.outer j) (P.inner j)∧physicalMod V0 (P.inner j)<delta∧
      etaQ*delta<physicalMod (P.outer j) (P.inner j):=by
    obtain ⟨hS,hI,hO,hNestP,hSub,hNestI,hNestB,hPimg,hMimg,hIimg,hPdeg,hMdeg,hPprop,hMprop,hIprop,hSrc,hBuffer⟩:=P.geometry j hj
    have hSrcNest:closure Wq⊆P.source j:=P.midNest.trans (subset_closure.trans hNestP)
    have hSrcPos:=physicalMod_pos hS P.Jwq hSrcNest
    have hTarNest:closure (P.outer j)⊆V0:=hNestB.trans (subset_closure.trans P.baseNest)
    have hCStrict:etaC*physicalMod (P.source j) Wq<physicalMod (P.outer j) (P.inner j):=by
      calc
        _ ≤ etaC*mu q:=mul_le_mul_of_nonneg_left hSrc hEtaC.le
        _ =mu q/(4*(d:ℝ)):=by dsimp [etaC];ring
        _ < mu q/(2*(d:ℝ)):=hGap
        _ ≤ physicalMod (P.outer j) (P.inner j):=hBad j hj
    have hCoverBound:=hCover d (P.ell j) c (P.source j) P.middle Wq V0 (P.outer j) (P.inner j) (d^5) hd
      ⟨hS,P.Jmid,P.Jwq,P.midNest,hNestP⟩ ⟨P.Jv0,hO,hI,hNestI,hTarNest⟩
      ⟨hPimg,hPprop⟩ ⟨hMimg,hMprop⟩ ⟨hIimg,hIprop⟩ hPdeg hMdeg hCStrict
      (hSrc.trans_lt (hSmall.trans_le (min_le_left _ _)))
    have hConst:((A:ℝ)/etaC)*((d^5:ℕ):ℝ)^2=4*(A:ℝ)*(d:ℝ)^11:=by
      dsimp [etaC]
      push_cast
      field_simp [hdR.ne',hAR.ne']
      <;> ring
    rw [hConst] at hCoverBound
    refine ⟨⟨P.Jb,hO,hI,hNestI,hNestB⟩,?_ ,?_⟩
    · calc
        _ < 4*(A:ℝ)*(d:ℝ)^11*physicalMod (P.source j) Wq:=hCoverBound
        _ ≤ 4*(A:ℝ)*(d:ℝ)^11*mu q:=mul_le_mul_of_nonneg_left hSrc (by positivity)
        _ < delta:=by dsimp [delta];nlinarith [mul_pos (show 0<(d:ℝ)^11 by positivity) hMu]
    · rw [hScale]
      exact hGap.trans_le (hBad j hj)
  have hFinal:=hQuasi V0 B P.inner P.outer P.J delta P.Jv0 P.Jb P.baseNest hJPos hJLe hdelt hdeltaQ hTerms P.disjoint
  have hCardBig:1024*A^2*d^23<P.J.card:=by
    have hM : 2048*A^2*d^23=2*(1024*A^2*d^23):=by ring
    rw [hM] at hmLarge
    have := P.many
    omega
  have hCardBigR:1024*(A:ℝ)^2*(d:ℝ)^23<(P.J.card:ℝ):=by exact_mod_cast hCardBig
  have hCardR:0<(P.J.card:ℝ):=by exact_mod_cast hJPos
  have hConst:(2/etaQ)*delta=512*(A:ℝ)^2*(d:ℝ)^23*mu q:=by
    dsimp [etaQ,delta]
    field_simp [hdR.ne',hAR.ne']
    <;> ring
  rw [P.modBase,hConst] at hFinal
  refine ⟨0,by omega,hFinal.trans ?_⟩
  apply (div_lt_iff₀ hCardR).2
  nlinarith [mul_pos (sub_pos.mpr hCardBigR) hMu]

theorem actual_kl_dynasty_uniform_bounds_of_relaxed_analytic_laws {A d n:ℕ} (hA:2≤A) (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i))
    (hCov:RelaxedCoveringLaw A) (hQA:QuasiAdditivityLaw):
    let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
    ∃delta:ℝ,0<delta∧∀q:ℕ,delta≤physicalMod (Y ((V q).1+1)) (Y ((W q).1+1)):=by
  let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
  let mu:=fun i:ℕ=>physicalMod (Y ((V i).1+1)) (Y ((W i).1+1))
  let m:=2048*A^2*d^23+1
  let N:=m+5
  have hN:5≤N:=by dsimp [N];omega
  have hm:m<2^(N-5):=by simpa only [N,Nat.add_sub_cancel] using m.lt_two_pow_self
  have hmLarge:2048*A^2*d^23<m:=by dsimp [m];omega
  obtain ⟨eps,he,hDesc⟩:=actual_kl_small_mod_descends_of_relaxed_analytic_laws hA hd hN hm hmLarge hCov hQA
  have hPos(i:ℕ):0<mu i:=(actual_kl_first_child_mod_pos hd (h i)).2.2.2
  apply uniform_positive_of_small_descent mu hPos N he
  intro q hq hSmall
  let shift:=q-N
  let V':ℕ→PrincipalState C R R':=fun i=>V (i+shift)
  let W':ℕ→PrincipalState C R R':=fun i=>W (i+shift)
  let mu':ℕ→ℝ:=fun i=>mu (i+shift)
  have hStep(i:ℕ):PairedKLDynastyStep (V' i) (W' i) (V' (i+1)) (r (i+shift)) (k (i+shift)) (t (i+shift)):=by
    simpa only [V',W',show i+1+shift=i+shift+1 by omega] using h (i+shift)
  obtain ⟨P⟩:=actual_kl_numeric_packing hd hStep hN hm
  have heq:N+shift=q:=by dsimp [shift];omega
  have hSmall':mu' N<eps:=by change mu (N+shift)<eps; rwa [heq]
  obtain ⟨p,hp,hHalf⟩:=hDesc C.Ca.a _ _ _ _ mu' P hSmall'
  refine ⟨p+shift,by omega,?_⟩
  change mu (p+shift)<mu (N+shift)/2 at hHalf
  simpa only [heq] using hHalf


theorem actual_kl_dynasty_uniform_bounds_of_relaxed_covering {A d n:ℕ} (hA:2≤A) (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i))
    (hCov:RelaxedCoveringLaw A):
    let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
    ∃delta:ℝ,0<delta∧∀q:ℕ,delta≤physicalMod (Y ((V q).1+1)) (Y ((W q).1+1)):=
  actual_kl_dynasty_uniform_bounds_of_relaxed_analytic_laws hA hd h hCov actual_planar_quasi_additivity

end GeneralMultibrot.ActualKLRelaxedCovering
