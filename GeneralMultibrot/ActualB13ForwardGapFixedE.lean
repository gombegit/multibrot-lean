/- Retain every skipped raw gap in the zero-phase E seed itself,
then use actual polynomial iterates of that SAME seed. Entire
finite positive-prefix avoidance holds at every forward phase:
each complete gap is made of genuine exterior arms to a
preperiodic safe vertex. No homotopy pushing through possible
preimages of poles is required. Source only. -/
module
public import GeneralMultibrot.ActualB13HighArmForwardFamily
public import GeneralMultibrot.ActualB13PairedExactGapLoopTransport
public import GeneralMultibrot.ActualB13AllDepthFixedEComparison
@[expose] public section
noncomputable section
open Filter hiding join
open Set Topology Complex Function Metric
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 4000000

/-- Every absolute phase of a common high arm is the literal
scaled true high arm, including the unwrapped real angular
coordinate. In particular it is NOT necessary to rechoose
representatives modulo one at any forward stage. -/
theorem actual_highPhysicalArm_iterate_pointwise {d:ℕ}(hd:2≤d)
    {c x:ℂ}(hc:c∈multibrotSet d){H A₀ A:ℝ}(hH:0<H)
    (e:ℕ){t:ℝ}(ht:t∈I₁):
    (criticalIter d c)^[e] (highPhysicalArm hd c x H A₀ A t)=
      highPhysicalArm hd c ((criticalIter d c)^[e] x)
        ((d:ℝ)^e*H) ((d:ℝ)^e*A₀) ((d:ℝ)^e*A) t:=by
  by_cases h:t=1
  · simp[h,highPhysicalArm]
  let D:ℝ:=(d:ℝ)^e
  let v:=highLogArm H A₀ A t
  let v':=highLogArm (D*H) (D*A₀) (D*A) t
  have hD:0<D:=by dsimp[D];positivity
  have hv:0<v.re:=actual_highLogArm_pos hH (lt_of_le_of_ne ht.2 h)
  have hv':0<v'.re:=actual_highLogArm_pos (mul_pos hD hH) (lt_of_le_of_ne ht.2 h)
  have hV:v'.re=D*v.re∧v'.im=D*v.im:=by
    constructor
    · simp[v,v',highLogArm,add_re,mul_re];ring
    · simp[v,v',highLogArm,add_im,mul_im];ring
  have hEq (z:ℂ):globalChi d hd c (exp z)=
      directPhysicalStrip hd c (z.re,z.im/(2*Real.pi)):=by
    dsimp[directPhysicalStrip,rayPt,phaseAngle]
    have hPi:2*Real.pi≠0:=by positivity
    rw[mul_div_cancel₀ _ hPi,ofReal_exp,←exp_add,re_add_im]
  rw[highPhysicalArm,if_neg h,highPhysicalArm,if_neg h,hEq v,hEq v',
    directPhysicalStrip_iterate hd hc (q:=(v.re,v.im/(2*Real.pi))) hv]
  change directPhysicalStrip hd c (D*v.re,D*(v.im/(2*Real.pi)))=
    directPhysicalStrip hd c (v'.re,v'.im/(2*Real.pi))
  rw[hV.1,hV.2]
  ring_nf

/-- Finite retained gap seed. The R/L pairs are the genuine
adjacent raw-gap rays; their common physical endpoint is only
used to concatenate, not to declare the gap loop null. -/
theorem actual_retained_gap_seed_E_family {d N k:ℕ}(hd:2≤d)
    {c x:ℂ}(hc:c∈RepellingInfinite d){H A₀ A:ℝ}(hH:0<H)
    (v:ℕ→ℂ)(U V:ℕ→ℝ)(hU:∀j<k,U j∈landingAngles d hd c (v j))
    (hV:∀j<k,V j∈landingAngles d hd c (v j))
    (hPre:∀j<k,∃m n:ℕ,0<n∧(criticalIter d c)^[n] ((criticalIter d c)^[m] (v j))=
      (criticalIter d c)^[m] (v j))
    {m n:ℕ}(hn:0<n)(hper:(criticalIter d c)^[n] ((criticalIter d c)^[m] x)=
      (criticalIter d c)^[m] x)(hA:A∈landingAngles d hd c x)
    {g:ℝ→ℂ}(G:LandedPath (horizonPunctures d c N)ᶜ x (criticalOrbit d c 1) g):
    let p:=directPhysicalStrip hd c (H,A₀)
    let gap:=fun j=>join (highPhysicalArm hd c (v j) H A₀ (V j))
      (reversePath (highPhysicalArm hd c (v j) H A₀ (U j)))
    let seed:=join (join (capChain p gap k) (highPhysicalArm hd c x H A₀ A)) g
    let E:=forwardAccess d c seed
    (∀κ∈Icc (1:ℕ) N,LandedPath (finitePostcritical d c N)ᶜ
      (directPhysicalStrip hd c ((d:ℝ)^(κ-1)*H,(d:ℝ)^(κ-1)*A₀))
      (criticalOrbit d c κ) (E κ))∧
    (∀κ,1≤κ→κ<N→E (κ+1)=criticalIter d c∘E κ)∧
    ∀κ∈Icc (1:ℕ) N,let e:=κ-1;let D:ℝ:=(d:ℝ)^e
      let f:ℂ→ℂ:=(criticalIter d c)^[e]
      let p':=directPhysicalStrip hd c (D*H,D*A₀)
      let gap':=fun j=>join (highPhysicalArm hd c (f (v j)) (D*H) (D*A₀) (D*V j))
        (reversePath (highPhysicalArm hd c (f (v j)) (D*H) (D*A₀) (D*U j)))
      EqOn (E κ) (join (join (capChain p' gap' k)
        (highPhysicalArm hd c (f x) (D*H) (D*A₀) (D*A))) (f∘g)) I₁:=by
  intro p gap seed E
  let O:=(horizonPunctures d c N)ᶜ
  have hArm:FullPath O p x (highPhysicalArm hd c x H A₀ A):=
    actual_high_arm_horizon_full_path hd hc hn hper hH hA
  have hp:p∈O:=by rw[←hArm.2.2.1];exact hArm.2.1 zI
  have hGap(j:ℕ)(hj:j<k):FullPath O p p (gap j):=by
    obtain ⟨m',n',hn',hper'⟩:=hPre j hj
    have hR:=actual_high_arm_horizon_full_path (N:=N) hd hc hn' hper' hH (A₀:=A₀) (hV j hj)
    have hL:=actual_high_arm_horizon_full_path (N:=N) hd hc hn' hper' hH (A₀:=A₀) (hU j hj)
    exact hR.cat hL.reverse
  have hChain:FullPath O p p (capChain p gap k):=
    actual_cap_chain_full_path (fun _=>p) gap hp hGap
  have hPrefix:=hChain.cat hArm
  have hSeed:LandedPath O p (criticalOrbit d c 1) seed:=by
    refine ⟨join_continuous hPrefix.1 G.1 (hPrefix.2.2.2.trans G.2.2.1.symm),?_,?_,?_⟩
    · intro t ht
      change join _ g t∈O
      rw[join]
      split_ifs with h
      · exact hPrefix.2.1 ⟨by linarith[ht.1],by linarith⟩
      · exact G.2.1 ⟨by linarith,by linarith[ht.2]⟩
    · exact (join_zero _ _).trans hPrefix.2.2.1
    · exact (join_one _ _).trans G.2.2.2
  obtain ⟨hPath,hStep,_⟩:=actual_forward_access_family hSeed.1 hSeed.2.1 hSeed.2.2.1 hSeed.2.2.2
  refine ⟨?_,hStep,?_⟩
  · intro κ hκ
    simpa only[p,directPhysicalStrip_iterate hd hc.1 (q:=(H,A₀)) hH] using hPath κ hκ
  · intro κ hκ e D f p' gap'
    have hp':f p=p':=directPhysicalStrip_iterate hd hc.1 (q:=(H,A₀)) hH e
    have hG(j:ℕ)(hj:j<k):EqOn (f∘gap j) (gap' j) I₁:=by
      intro t ht
      by_cases h:t≤1/2
      · simp only[gap,gap',Function.comp_apply,join,if_pos h]
        exact actual_highPhysicalArm_iterate_pointwise hd hc.1 hH e ⟨by linarith[ht.1],by linarith⟩
      · simp only[gap,gap',Function.comp_apply,join,if_neg h,reversePath]
        exact actual_highPhysicalArm_iterate_pointwise hd hc.1 hH e ⟨by linarith[ht.2],by linarith⟩
    have hChainEq:∀r≤k,EqOn (f∘capChain p gap r) (capChain p' gap' r) I₁:=by
      intro r
      induction r with
      | zero=>intro _ t ht;exact hp'
      | succ r ih=>
        intro hr t ht
        change f (join (capChain p gap r) (gap r) t)=join (capChain p' gap' r) (gap' r) t
        by_cases h:t≤1/2
        · simp only[join,if_pos h]
          exact ih (by omega) ⟨by linarith[ht.1],by linarith⟩
        · simp only[join,if_neg h]
          exact hG r (by omega) ⟨by linarith,by linarith[ht.2]⟩
    intro t ht
    change f (join (join (capChain p gap k) (highPhysicalArm hd c x H A₀ A)) g t)=_
    by_cases h:t≤1/2
    · simp only[join,if_pos h]
      by_cases h':2*t≤1/2
      · simp only[join,if_pos h']
        exact hChainEq k le_rfl ⟨by linarith[ht.1],by linarith⟩
      · simp only[join,if_neg h']
        exact actual_highPhysicalArm_iterate_pointwise hd hc.1 hH e ⟨by linarith,by linarith⟩
    · simp only[join,if_neg h,Function.comp_apply]

/-- The selected actual complete raw census supplies every gap
vertex and both genuine incident rays. Thus the forward E seed
exists with no extra gap geometry or gap-length requirement. -/
theorem actual_raw_rank_gap_seed_E_family {d P N:ℕ}{hd:2≤d}{c a x:ℂ}
    (hc:c∈RepellingInfinite d)(hP:0<P)(ha:(criticalIter d c)^[P] a=a)
    {A B H:ℝ}{Q W:Set ℂ}(R:RawRankCensus hd c P a A B H Q W)
    (hCyc:∀j,R.w j=R.v (rankSuccessor hd j))
    (k:Fin d){H₀ A₀ α:ℝ}(hH₀:0<H₀)
    {m n:ℕ}(hn:0<n)(hper:(criticalIter d c)^[n] ((criticalIter d c)^[m] x)=
      (criticalIter d c)^[m] x)(hα:α∈landingAngles d hd c x)
    {g:ℝ→ℂ}(G:LandedPath (horizonPunctures d c N)ᶜ x (criticalOrbit d c 1) g):
    let p:=directPhysicalStrip hd c (H₀,A₀)
    let v(j:ℕ):ℂ:=if hj:j<k.val then R.w ⟨j,hj.trans k.isLt⟩ else a
    let U(j:ℕ):ℝ:=if hj:j<k.val then R.Uall (rankSuccessor hd ⟨j,hj.trans k.isLt⟩) else A
    let V(j:ℕ):ℝ:=if hj:j<k.val then R.Vall ⟨j,hj.trans k.isLt⟩ else A
    let gap:=fun j=>join (highPhysicalArm hd c (v j) H₀ A₀ (V j))
      (reversePath (highPhysicalArm hd c (v j) H₀ A₀ (U j)))
    let seed:=join (join (capChain p gap k.val) (highPhysicalArm hd c x H₀ A₀ α)) g
    let E:=forwardAccess d c seed
    (∀κ∈Icc (1:ℕ) N,LandedPath (finitePostcritical d c N)ᶜ
      (directPhysicalStrip hd c ((d:ℝ)^(κ-1)*H₀,(d:ℝ)^(κ-1)*A₀))
      (criticalOrbit d c κ) (E κ))∧
    (∀κ,1≤κ→κ<N→E (κ+1)=criticalIter d c∘E κ)∧
    ∀κ∈Icc (1:ℕ) N,let e:=κ-1;let D:ℝ:=(d:ℝ)^e
      let f:ℂ→ℂ:=(criticalIter d c)^[e]
      let p':=directPhysicalStrip hd c (D*H₀,D*A₀)
      let gap':=fun j=>join (highPhysicalArm hd c (f (v j)) (D*H₀) (D*A₀) (D*V j))
        (reversePath (highPhysicalArm hd c (f (v j)) (D*H₀) (D*A₀) (D*U j)))
      EqOn (E κ) (join (join (capChain p' gap' k.val)
        (highPhysicalArm hd c (f x) (D*H₀) (D*A₀) (D*α))) (f∘g)) I₁:=by
  intro p v U V gap seed E
  have hUL(j:ℕ)(hj:j<k.val):U j∈landingAngles d hd c (v j):=by
    simp only[U,v,dif_pos hj,hCyc]
    exact R.vLand _
  have hVL(j:ℕ)(hj:j<k.val):V j∈landingAngles d hd c (v j):=by
    simp only[V,v,dif_pos hj]
    exact R.wLand _
  have hPre(j:ℕ)(hj:j<k.val):∃m n:ℕ,0<n∧
      (criticalIter d c)^[n] ((criticalIter d c)^[m] (v j))=
        (criticalIter d c)^[m] (v j):=by
    let u:Fin d:=⟨j,hj.trans k.isLt⟩
    have hv:(criticalIter d c)^[P] (R.w u)=a:=by
      have hz:(R.w u)∈{z|z∈Q∧(criticalIter d c)^[P] z=a}:=R.wFiber ▸ mem_range_self u
      exact hz.2
    refine ⟨P,P,hP,?_⟩
    simp only[v,dif_pos hj]
    rw[hv]
    exact ha
  exact actual_retained_gap_seed_E_family hd hc hH₀ v U V hUL hVL hPre hn hper hα G

end GeneralMultibrot.ActualNormalizedFilledEnd
