/-
KL Annals 170 (2009), §3 and §4.1. Genuine numeric P1-P4 are
already kernel checked. The ONLY additional analytic inputs here
are explicitly separated forms of the two general annular laws.
No assertion of either general analytic law as a Lean theorem.
-/
module
public import GeneralMultibrot.ActualKLNumericPacking

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualKLNumericPacking
open GeneralMultibrot.ActualKLFiberTelescope GeneralMultibrot.ActualKLDynastyNest
open GeneralMultibrot.ActualPairedModifiedNest GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualKLPhysicalPackingFull
namespace GeneralMultibrot.ActualKLConditionalBounds
set_option maxHeartbeats 10000000

def RingTriple (U A' A:Set ℂ):Prop:=
  TauCeti.IsJordanDomain U∧TauCeti.IsJordanDomain A'∧TauCeti.IsJordanDomain A∧
    closure A⊆A'∧closure A'⊆U

def ActualProperMap (F:ℂ→ℂ) (U V:Set ℂ):Prop:=
  F '' U=V∧∀D:Set ℂ,IsCompact D→D⊆V→IsCompact (U∩F ⁻¹' D)

/-- The exact version of the KL Covering Lemma needed here.
Degree bounds instead of exact degrees use a finite minimum of
the source-law smallness thresholds. This is a hypothesis, NOT
a theorem established by the present formal development. -/
def CoveringLaw : Prop:=
  ∀(eta:ℝ),0 < eta→∀D:ℕ,0<D→∃eps:ℝ,0<eps∧
    ∀(d n:ℕ)(c:ℂ)(U A' A V B' B:Set ℂ)(D':ℕ),2≤d→
      RingTriple U A' A→RingTriple V B' B→
      ActualProperMap ((criticalIter d c)^[n]) U V→
      ActualProperMap ((criticalIter d c)^[n]) A' B'→
      ActualProperMap ((criticalIter d c)^[n]) A B→
      FiberBound ((criticalIter d c)^[n]) U V D→
      FiberBound ((criticalIter d c)^[n]) A' B' D'→
      eta*physicalMod U A<physicalMod B' B→physicalMod U A<eps→
      physicalMod V B<(2/eta)*(D':ℝ)^2*physicalMod U A

/-- The exact restricted form of the KL Quasi-Additivity Law
for genuine compactly nested Jordan disks. Uniform thresholds
over smaller finite families likewise follow by finite minimum.
This remains an explicit analytic hypothesis. -/
def QuasiAdditivityLaw : Prop:=
  ∀(eta:ℝ),0<eta→∀M:ℕ,0<M→∃delta0:ℝ,0<delta0∧
    ∀(V W:Set ℂ)(I O:ℕ→Set ℂ)(J:Finset ℕ)(delta:ℝ),
      TauCeti.IsJordanDomain V→TauCeti.IsJordanDomain W→closure W⊆V→
      0<J.card→J.card≤M→0<delta→delta<delta0→
      (∀j∈J,RingTriple W (O j) (I j)∧physicalMod V (I j)<delta∧eta*delta<physicalMod (O j) (I j))→
      (∀i∈J,∀j∈J,i≠j→Disjoint (closure (O i)) (closure (O j)))→
      physicalMod V W<(2/eta)*delta/(J.card:ℝ)

/-- Genuine numeric KL §4.1 descent from actual P1-P4 and the
two explicitly named analytic laws. Constants are intentionally
nonoptimized; each depends only on fixed d,m,q. -/
theorem actual_kl_small_mod_descends_of_analytic_laws {d m q:ℕ} (hd:2≤d)
    (hq:5≤q) (hm:m<2^(q-5)) (hmLarge:8192*d^23<m)
    (hCov:CoveringLaw) (hQA:QuasiAdditivityLaw):
    ∃eps:ℝ,0<eps∧
      ∀(c:ℂ)(V0 B Vq Wq:Set ℂ)(mu:ℕ→ℝ)(P:ActualNumericPacking d m q c V0 B Vq Wq mu),
        mu q<eps→∃p<q,mu p<mu q/2:=by
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  let etaC:ℝ:=1/(4*(d:ℝ))
  let etaQ:ℝ:=1/(64*(d:ℝ)^12)
  have hEtaC:0<etaC:=by dsimp [etaC];positivity
  have hEtaQ:0<etaQ:=by dsimp [etaQ];positivity
  obtain ⟨epsC,hEpsC,hCover⟩:=hCov etaC hEtaC (d^(2*q+m)) (by positivity)
  obtain ⟨deltaQ,hDeltaQ,hQuasi⟩:=hQA etaQ hEtaQ (m+1) (by omega)
  let eps:=min epsC (deltaQ/(16*(d:ℝ)^11))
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
        _=mu q/2:=by field_simp [hdR.ne']
    exact hB.trans_lt hL
  push_neg at hBad
  let delta:=16*(d:ℝ)^11*mu q
  have hdelt:0<delta:=by dsimp [delta];positivity
  have hdeltaQ:delta<deltaQ:=by
    dsimp [eps] at hSmall
    dsimp [delta]
    have hx:mu q<deltaQ/(16*(d:ℝ)^11):=hSmall.trans_le (min_le_right _ _)
    have hD:0<16*(d:ℝ)^11:=by positivity
    rw [lt_div_iff₀ hD] at hx
    simpa only [mul_comm] using hx
  have hJPos:0<P.J.card:=by have:=P.many;omega
  have hJLe:P.J.card≤m+1:=by
    simpa only [card_range] using Finset.card_le_card P.subsetRange
  have hScale:etaQ*delta=mu q/(4*(d:ℝ)):=by
    dsimp [etaQ,delta]
    field_simp [hdR.ne']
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
    have hConst:(2/etaC)*((d^5:ℕ):ℝ)^2=8*(d:ℝ)^11:=by
      dsimp [etaC]
      push_cast
      field_simp [hdR.ne']
      <;> ring
    rw [hConst] at hCoverBound
    refine ⟨⟨P.Jb,hO,hI,hNestI,hNestB⟩,?_ ,?_⟩
    · calc
        _ < 8*(d:ℝ)^11*physicalMod (P.source j) Wq:=hCoverBound
        _ ≤ 8*(d:ℝ)^11*mu q:=mul_le_mul_of_nonneg_left hSrc (by positivity)
        _ < delta:=by dsimp [delta];nlinarith [mul_pos (show 0<(d:ℝ)^11 by positivity) hMu]
    · rw [hScale]
      exact hGap.trans_le (hBad j hj)
  have hFinal:=hQuasi V0 B P.inner P.outer P.J delta P.Jv0 P.Jb P.baseNest hJPos hJLe hdelt hdeltaQ hTerms P.disjoint
  have hCardBig:4096*d^23<P.J.card:=by have:=P.many;omega
  have hCardBigR:4096*(d:ℝ)^23<(P.J.card:ℝ):=by exact_mod_cast hCardBig
  have hCardR:0<(P.J.card:ℝ):=by exact_mod_cast hJPos
  have hConst:(2/etaQ)*delta=2048*(d:ℝ)^23*mu q:=by
    dsimp [etaQ,delta]
    field_simp [hdR.ne']
    <;> ring
  rw [P.modBase,hConst] at hFinal
  refine ⟨0,by omega,hFinal.trans ?_⟩
  apply (div_lt_iff₀ hCardR).2
  nlinarith [mul_pos (sub_pos.mpr hCardBigR) hMu]

/-- For a positive real sequence, the descent rule gives a
uniform positive lower bound from a finite initial block. -/
theorem uniform_positive_of_small_descent (mu:ℕ→ℝ) (hPos:∀q,0<mu q)
    (N:ℕ) {eps:ℝ} (he:0<eps)
    (hDesc:∀q≥N,mu q<eps→∃p<q,mu p<mu q/2):
    ∃delta:ℝ,0<delta∧∀q,delta≤mu q:=by
  have hInit(n:ℕ):∃e:ℝ,0<e∧∀q<n,e≤mu q:=by
    induction n with
    | zero=>exact ⟨1,by norm_num,fun q hq=>by omega⟩
    | succ n ih=>
      obtain ⟨e,he,hB⟩:=ih
      refine ⟨min e (mu n),lt_min he (hPos n),?_⟩
      intro q hq
      by_cases h:q=n
      · rw [h];exact min_le_right _ _
      · exact (min_le_left _ _).trans (hB q (by omega))
  obtain ⟨e,he0,hInitB⟩:=hInit N
  let delta:=min e eps
  refine ⟨delta,lt_min he0 he,?_⟩
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih=>
    by_cases hq:q<N
    · exact (min_le_left _ _).trans (hInitB q hq)
    · by_contra! hSmall
      obtain ⟨p,hp,hHalf⟩:=hDesc q (by omega) (hSmall.trans_le (min_le_right _ _))
      have hLow:=ih p hp
      linarith [hPos q]

/-- Actual arbitrary-degree KL a priori bounds for the literal
infinite dynasty. The geometric and dynamical premises are all
established for true synchronized puzzle orbits elsewhere.
Only the *general* analytic laws remain explicit hypotheses. -/
theorem actual_kl_dynasty_uniform_bounds_of_analytic_laws {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i))
    (hCov:CoveringLaw) (hQA:QuasiAdditivityLaw):
    let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
    ∃delta:ℝ,0<delta∧∀q:ℕ,delta≤physicalMod (Y ((V q).1+1)) (Y ((W q).1+1)):=by
  let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
  let mu:=fun i:ℕ=>physicalMod (Y ((V i).1+1)) (Y ((W i).1+1))
  let m:=8192*d^23+1
  let N:=m+5
  have hN:5≤N:=by dsimp [N];omega
  have hm:m<2^(N-5):=by simpa only [N,Nat.add_sub_cancel] using m.lt_two_pow_self
  have hmLarge:8192*d^23<m:=by dsimp [m];omega
  obtain ⟨eps,he,hDesc⟩:=actual_kl_small_mod_descends_of_analytic_laws hd hN hm hmLarge hCov hQA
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

end GeneralMultibrot.ActualKLConditionalBounds
