/- Corrected actual canonical lifted cycle with the enlarged critical
child hole. All local return maps are calibrated into the once-chosen
physical petal reservoirs; the source hole includes all critical
inverse fans, not merely the original child. -/
module
public import GeneralMultibrot.ActualEnlargedRingToBasedMarkSmallLow
public import GeneralMultibrot.ActualPetalInverseLowPaths
public import GeneralMultibrot.ActualPetalLocalInverseIdentity
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
public import GeneralMultibrot.ActualPowerEnlargedChildRingCover
public import GeneralMultibrot.ActualMarkedCycleAxisBound
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLInverseCollars
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
universe uPath
set_option maxHeartbeats 3200000

theorem actual_enlarged_petal_cycle_selected_inverse_low {d q:ℕ}(hd:2≤d)(hq:2≤q)
    (Z Q B K:Fin q→Set ℂ)
    (hZ:∀i,IsCompact (Z i)∧IsPreconnected (Z i)∧IsPreconnected (Z i)ᶜ∧(Z i).Nontrivial)
    (hQ:∀i,IsCompact (Q i)∧IsConnected (Q i)∧IsPreconnected (Q i)ᶜ∧(Q i).Nontrivial)
    (hK:∀i,IsCompact (K i)∧IsPreconnected (K i)∧IsPreconnected (K i)ᶜ∧(K i).Nontrivial)
    (hBc:∀i,IsPreconnected (B i))
    (hZQ:∀i,Z i⊆Q i)(hKB:∀i,K i⊆B i)
    (hQD:∀i,Q i⊆ball (0:ℂ) 1)(hQZ:∀i j,i≠j→Disjoint (Q i) (Z j))
    (i₀:Fin q)(h0Z:(0:ℂ)∈Z i₀)
    {P:Fin q→ℂ→ℂ}{θ:Fin q→ℂ→ℂ}{h:Fin q→ℝ}
    {p:ℂ→ℂ}
    (hp:Univ (ball (0:ℂ) 1\⋃i,Z i) p)
    (E:∀i,UniversalEnd (ball (0:ℂ) 1\⋃j,Z j) (𝓝ˢ (Z i)) (θ i) (P i) (h i))
    (hAnchor:∀i,p 0∈Q i)
    {U:Set ℂ}(hU:IsOpen U)(hUD:U⊆ball (0:ℂ) 1)
    {V G f:ℂ→ℂ}(hV:DifferentiableOn ℂ V (ball 0 1))
    (hG:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    (hPow:∀z∈ball (0:ℂ) 1,(V z)^d=p z)
    (hComp:∀z∈ball (0:ℂ) 1,p (G z)=f (V z))
    (hfd:DifferentiableOn ℂ f U)(hfi:InjOn f U)(hfm:MapsTo f U (ball 0 1))
    (hBU:∀i,B i⊆U)(hBaseB:∀i,V 0∈B i)
    (hFQ:∀i,f '' B i=Q i)(hFZ:∀i,f '' K i=Z i)
    (hPre:∀i,U∩f⁻¹'Z i=K i)
    (hGQ:∀i,(fun z:ℂ=>z^d) '' B i=Q (childSuccessor hq i))
    (hGZ:∀i,(fun z:ℂ=>z^d) '' K i=Z (childSuccessor hq i))
    (hFullQ:∀i,(0:ℂ)∈Q (childSuccessor hq i)→(fun z:ℂ=>z^d)⁻¹'Q (childSuccessor hq i)=B i)
    (hCritical:∀i,(0:ℂ)∈Q (childSuccessor hq i)→(0:ℂ)∈Z (childSuccessor hq i))
    (M₀:∀i,BasedPetalMark (ball (0:ℂ) 1\⋃j,Z j) (Q i) (Z i) p (P i) (h i)):
    ∀i:Fin q,∀{ι:Type uPath}{l:Filter ι}{u:ι→ℂ},
      (∀ᶠ t in l,u t∈S (h (childSuccessor hq i)))→
      (∀ε>0,∀ᶠ t in l,(u t).im<ε)→
      (∀O∈𝓝ˢ (Z i),∀ᶠ t in l,p (G ((M₀ (childSuccessor hq i)).L.T' (u t)))∈O)→
      ∀ε>0,∀ᶠ t in l,((M₀ i).L.T (G ((M₀ (childSuccessor hq i)).L.T' (u t)))).im<ε:=by
  classical
  let D:=ball (0:ℂ) 1
  let Y:=D\⋃i,Z i
  have hP0:p 0∈Y:=hp.maps h00
  have hpZ:∀i,p 0∉Z i:=fun i hi=>hP0.2 (mem_iUnion.2 ⟨i,hi⟩)
  have h0:(0:ℂ)∉Y:=fun hz=>hz.2 (mem_iUnion.2 ⟨i₀,h0Z⟩)
  let O:=fun i:Fin q=>D\⋃ j∈Finset.univ.filter (·≠i),Z j
  have hOo:∀i,IsOpen (O i):=fun i=>isOpen_ball.sdiff
    (isClosed_biUnion_finset fun j _=>(hZ j).1.isClosed)
  have hQO:∀i,Q i⊆O i:=by
    intro i z hz
    refine ⟨hQD i hz,?_⟩
    intro h
    obtain ⟨j,hj⟩:=mem_iUnion.1 h
    obtain ⟨hj',hZ'⟩:=mem_iUnion.1 hj
    exact disjoint_left.1 (hQZ i j (Ne.symm ((Finset.mem_filter.1 hj').2))) hz hZ'
  have hOY:∀i,O i\Z i⊆Y:=by
    intro i z hz
    refine ⟨hz.1.1,?_⟩
    intro h
    obtain ⟨j,hj⟩:=mem_iUnion.1 h
    by_cases he:j=i
    · exact hz.2 (he ▸ hj)
    · exact hz.1.2 (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,he⟩,hj⟩⟩)
  have hM(i:Fin q):∃M:BasedPetalMark Y (Q i) (Z i) p (P i) (h i),
      IsSimplyConnected M.W∧IsBounded M.W∧M.W⊆O i:=
    actual_based_petal_mark_in_reservoir (hQ i).1 (hQ i).2.1.isPreconnected (hQ i).2.2.1 (hQ i).2.2.2
      (hZ i).1 (hZ i).2.1 (hZ i).2.2.1 (hZ i).2.2.2 (hZQ i)
      (hOo i) (hQO i) (hOY i) hp (E i) ⟨hAnchor i,hpZ i⟩
  let M:=fun i=>Classical.choose (hM i)
  have hMprop(i:Fin q):IsSimplyConnected (M i).W∧IsBounded (M i).W∧(M i).W⊆O i:=
    Classical.choose_spec (hM i)
  let e:=fun i=>if (0:ℂ)∈Q (childSuccessor hq i) then d else 1
  have hDeck:∀i:Fin q,∀{ι:Type uPath}{l:Filter ι}{u:ι→ℂ},
      (∀ᶠ t in l,u t∈S (h (childSuccessor hq i)))→
      (∀ε>0,∀ᶠ t in l,(u t).im<ε)→
      (∀O∈𝓝ˢ (Z i),∀ᶠ t in l,p (G ((M (childSuccessor hq i)).L.T' (u t)))∈O)→
      ∀ε>0,∀ᶠ t in l,((M i).L.T (G ((M (childSuccessor hq i)).L.T' (u t)))).im<ε:=by
    intro i
    let j:=childSuccessor hq i
    let X:=U∩f⁻¹'(M i).W
    have hXo:IsOpen X:=hfd.continuousOn.isOpen_inter_preimage hU (M i).openW
    have hBX:B i⊆X:=fun z hz=>⟨hBU i hz,(M i).petal (hFQ i ▸ mem_image_of_mem f hz)⟩
    obtain ⟨C⟩:=actual_power_petal_inverse_neighborhood hd (hQ j).1 (hQ j).2.1 (hQ j).2.2.1 (hQ j).2.2.2
      (hBc i) (hBaseB i) (hGQ i) (hFullQ i) hXo (M j).openW hBX (M j).petal
    have hA:(V 0)^d∈Q j\Z j:=by rw[hPow _ h00];exact ⟨hAnchor j,hpZ j⟩
    have hBc':connectedComponentIn ((fun z:ℂ=>z^d)⁻¹'Q j) (V 0)=B i:=
      actual_power_petal_component hd (hQ j).1 (hQ j).2.1 (hQ j).2.2.1 (hQ j).2.2.2
        (hBc i) (hBaseB i) (hGQ i) (hFullQ i)
    obtain ⟨K',hKK,hK'B,hK'c,hK'conn,hK'f,hK'n,hK'Z,A₀,A₁,⟨F⟩⟩:=
      actual_power_enlarged_child_ring_cover hd
        (hQ j).1 (hQ j).2.1 (hQ j).2.2.1 (hQ j).2.2.2
        (hK i).1 (hK i).2.1 (hK i).2.2.1 (hK i).2.2.2
        (hZ j).1 (hZ j).2.1 (hZ j).2.2.1 (hZ j).2.2.2
        (hKB i) (hZQ j) hA hBc' (hGZ i) (hFullQ i) (hCritical i) C
    have hCU:C.U⊆U:=C.subU.trans inter_subset_left
    have hK'U:K'⊆C.U:=hK'B.trans C.containsK
    have hFW:f '' C.U⊆(M i).W:=by
      rintro z ⟨x,hx,rfl⟩
      exact (C.subU hx).2
    have hFree:V 0∈C.U\K':=by
      refine ⟨C.containsK (hBaseB i),?_⟩
      intro h
      exact hA.2 (hK'Z ▸ mem_image_of_mem (fun z:ℂ=>z^d) h)
    obtain ⟨w,hw,hW⟩:=A₀.chart.af.surj _ hFree
    have hwF:f (A₀.P w)=p 0:=by rw[hW,←hComp _ h00,hG0]
    have hwG:A₁.P (F.F w)=p 0:=by rw[F.Fe _ hw,hW,hPow _ h00]
    have hZK:Z i⊆f '' K':=(hFZ i).symm ▸ image_mono hKK
    obtain ⟨T,Td,Tm,Te,Tp,T0,TLow⟩:=actual_enlarged_ring_to_based_mark_small_low (M i)
      (hMprop i).1 (hMprop i).2.1 A₀ C.openU C.simplyU hK'U hK'c hK'conn hK'n
      (hZ i).2.2.2.nonempty (hfd.mono hCU) (hfi.mono hCU) hFW hZK hw hwF
    obtain ⟨R,Rd,Rm,Re,Rp,R0,RLow⟩:=actual_target_ring_to_based_mark_low (M j) A₁ C.subV (F.Fm hw) hwG
    let J:ℂ→ℂ:=R∘F.F
    have hJd:DifferentiableOn ℂ J (S A₀.h):=Rd.comp F.Fd F.Fm
    have hJm:MapsTo J (S A₀.h) (S (h j)):=Rm.comp F.Fm
    have hJpow:∀z∈S A₀.h,(A₀.P z)^d=P j (J z):=by
      intro z hz
      change (A₀.P z)^d=P j (R (F.F z))
      rw[Re _ (F.Fm hz),F.Fe _ hz]
    have hRi:∀z∈S A₁.h,∀n:ℤ,R (z+n)=R z+(n:ℂ)*(1:ℤ):=
      actual_peripheral_lift_int_shift (e:=(1:ℤ)) (fun z hz=>by simpa using Rp z hz)
    have hJp:∀z∈S A₀.h,J (z+1)=J z+(e i:ℂ):=by
      intro z hz
      change R (F.F (z+1))=R (F.F z)+(e i:ℂ)
      rw[F.Fp _ hz]
      simpa [e,j] using hRi (F.F z) (F.Fm hz) (e i:ℤ)
    have hAQ':∀z∈S (h j),P j (z+(e i:ℂ))=P j z:=by
      intro z hz
      simpa using (E j).af.per hz (e i:ℤ)
    have hVpin:V ((M j).L.T' (J w))=A₀.P w:=by
      change V ((M j).L.T' (R (F.F w)))=A₀.P w
      rw[R0,hW]
    have hGpin:G ((M j).L.T' (J w))=(M i).L.T' (T w):=by
      change G ((M j).L.T' (R (F.F w)))=(M i).L.T' (T w)
      rw[R0,hG0,T0]
    have hLocal:=actual_petal_local_inverse_identity (by omega:0<d) hp (E j).af.h_pos A₀.chart.af.h_pos h0 (M i).L (M j).L
      hV hG hGm hPow hComp A₀.chart.af.diff (fun z hz=>A₀.chart.af.period _ hz)
      hJd hJm hJpow hJp Td Tm Te Tp hw hVpin hGpin
    have hLow:∀{ι:Type uPath}{l:Filter ι}{u:ι→ℂ},(∀ᶠ t in l,u t∈S A₀.h)→
        (∀O∈𝓝ˢ (Z i),∀ᶠ t in l,P i (T (u t))∈O)→∀ε>0,∀ᶠ t in l,(T (u t)).im<ε:=by
      intro ι l u hu hApp
      apply TLow hu
      intro O hO
      filter_upwards[hu,hApp O hO] with t ht hOt
      rwa[←Te _ ht]
    have hYZ:Disjoint Y (Z j):=by
      apply disjoint_left.2
      intro z hz hzj
      exact hz.2 (mem_iUnion.2 ⟨j,hzj⟩)
    intro ι l u hu huLow hSource
    have hTarget:∀O∈𝓝ˢ (Z j),∀ᶠ t in l,P j (u t)∈O:=by
      intro O hO
      obtain ⟨ε,hε,hLow₀⟩:=(E j).af.low O hO
      filter_upwards[hu,huLow ε hε] with t ht hti
      exact hLow₀ _ ht hti
    exact actual_petal_inverse_low_paths (E j).af (M i).L (M j).L A₀ A₁ F C.openV
      ((hZQ j).trans C.containsL) hYZ Rm Re Rp RLow Tm (fun z hz=>hLocal z hz) hLow hu huLow hTarget hSource
  have hTrans:∀i,∃n:ℤ,∀z∈S (h i),(M₀ i).L.T' z=(M i).L.T' (z+n):=by
    intro i
    exact actual_based_petal_marks_translate (hQ i).1 (hQ i).2.1.isPreconnected (hQ i).2.2.1 (hQ i).2.2.2
      (hZ i).1 (hZ i).2.1 (hZ i).2.2.1 (hZ i).2.2.2 (hZQ i)
      hp (E i).af ⟨hAnchor i,hpZ i⟩ (M₀ i) (M i)
  choose n hn using hTrans
  intro i ι l u hu huLow hSource ε hε
  let j:=childSuccessor hq i
  let v:ι→ℂ:=fun t=>u t+n j
  have hv:∀ᶠ t in l,v t∈S (h j):=hu.mono (fun t ht=>add_mem ht (n j))
  have hvLow:∀ε>0,∀ᶠ t in l,(v t).im<ε:=by
    intro ε hε
    simpa[v,add_im] using huLow ε hε
  have hEq:∀ᶠ t in l,(M₀ j).L.T' (u t)=(M j).L.T' (v t):=hu.mono (fun t ht=>hn j _ ht)
  have hSource':∀O∈𝓝ˢ (Z i),∀ᶠ t in l,p (G ((M j).L.T' (v t)))∈O:=by
    intro O hO
    filter_upwards[hEq,hSource O hO] with t ht hOt
    rwa[←ht]
  have hBound:=hDeck i hv hvLow hSource' ε hε
  filter_upwards[hu,hEq,hBound] with t ht htEq hTi
  rw[htEq]
  let w:=G ((M j).L.T' (v t))
  have hw: w∈ball 0 1:=hGm ((M j).L.maps' (add_mem ht (n j)))
  have A:=(M₀ i).L.maps hw
  have hP:=(hn i _ A)
  rw[(M₀ i).L.left _ hw] at hP
  have hE: (M i).L.T w=(M₀ i).L.T w+n i:=by
    nth_rw 1[hP]
    exact (M i).L.right _ (add_mem A (n i))
  change ((M₀ i).L.T w).im<ε
  change ((M i).L.T w).im<ε at hTi
  rw[hE,add_im,intCast_im,add_zero] at hTi
  exact hTi

end GeneralMultibrot.ActualNormalizedFilledEnd
