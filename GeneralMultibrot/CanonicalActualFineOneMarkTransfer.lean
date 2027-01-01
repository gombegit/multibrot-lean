/-
Private all-degree Multibrot AL6.3, case r=0 with no intermediate
contact. A true fine one-hole same/adjacent-side path in a
physical nested pair preserves the coarse actual one-mark bound.
The old marked rays are actual members of the fine ray census.
Compress only in fine strip, fixing true original tails; each
coarse crossed mark then hits a true fine lifted trace at one
admissible real mark. Actual covering uniqueness identifies both
coarse deck labels if the fine mark is the same. Crucially this
works even when multiple lifted marks project to the same
physical external ray; no replacement by circular ordering.
-/
module
public import GeneralMultibrot.CanonicalActualFineGapCompression
public import GeneralMultibrot.CanonicalActualCrossedRayMark
public import GeneralMultibrot.CanonicalStripAutomorphism

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2400000

/-- Fundamental all-degree real mark transfer. Exact physical
ray access data on a finite list is the only mark assumption.
`hFew` is one fine actual mark in a slightly enlarged interval,
as holds on a same/adjacent pair of consecutive true fine sides.
-/
theorem actual_AL_fine_one_mark_coarse_transfer {m:ℕ}{K A U:Set ℂ}
    (hK:IsCompact K)(hA:IsCompact A)(hU:IsOpen U)(hKA:K⊆A)(hAU:A⊆U)
    {φ θ ψ ξ P Q:ℂ→ℂ}{h k:ℝ}
    (EC:ExteriorPair K φ θ)(EF:ExteriorPair A ψ ξ)
    (C:AF (U\K) (𝓝ˢ K) Q k)(F:AF (U\A) (𝓝ˢ A) P h)
    (RC:ReflectedOrdinaryEnd θ Q k)(RF:ReflectedOrdinaryEnd ξ P h)
    (hCF:∀z∈S k,∀w∈S k,Q z=Q w→∃n:ℤ,w=z+n)
    (hFF:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (γ:Fin m→ℝ→ℂ)(γc:∀i,Continuous (γ i))(γzero:∀i,γ i 0∈K)
    (γone:∀i,γ i 1∈frontier U)(γmap:∀i,MapsTo (γ i) (Ioo 0 1) (U\A))
    (γout:∀i,∀t∈Ioc (0:ℝ) 1,γ i t∉A)(γinj:∀i,InjOn (γ i) (Ioo 0 1))
    (a:Fin m→ℝ)(hFine:∀i,Tendsto (ξ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (RF.axisPhase (a i))))
    (hDistinct:Injective (fun i=>RF.axisPhase (a i)))
    (MF MC:Set ℝ)(hFineMark:∀i,∀n:ℤ,a i+n∈MF)
    (hCoarse:∀x∈MC,∃i,Tendsto (θ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (RC.axisPhase x)))
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 0 J L)(β:ProperIdealPath k 0 0 J' L')
    (hPhys:∀t∈Ioo (0:I) 1,P (α.path t)=Q (β.path t))
    {l u ε:ℝ}(hε:0<ε)(h₀:(α.path 0).re∈Ioo l u)(h₁:(α.path 1).re∈Ioo l u)
    (hFew:∀x∈Icc (l-ε) (u+ε),x∈MF→∀y∈Icc (l-ε) (u+ε),y∈MF→x=y):
    ∀x∈Ioo (min (β.path 0).re (β.path 1).re) (max (β.path 0).re (β.path 1).re),x∈MC→
      ∀y∈Ioo (min (β.path 0).re (β.path 1).re) (max (β.path 0).re (β.path 1).re),y∈MC→x=y:=by
  classical
  have hAC:U\A⊆U\K:=fun z hz=>⟨hz.1,fun he=>hz.2 (hKA he)⟩
  have hζ(i:Fin m):=actual_fine_mark_trace_lift (hU.sdiff hA.isClosed) EF
    (fun _ hz=>hz.2) F RF hFF (γc i) (γmap i) (hFine i)
  choose ζ ζc ζm ζp ζlim using hζ
  obtain ⟨δ,hδ,hLow⟩:=actual_finite_fine_low_trace_translation F hFF γ ζ a γc γout ζm ζp ζlim hε
  let v:I:=⟨1/2,by norm_num,by norm_num⟩
  have hv:v∈Ioo (0:I) 1:=by
    change (0:ℝ)<(1/2) ∧ (1/2:ℝ)<1
    constructor <;> norm_num
  obtain ⟨T,Td,Tm,Tp,Tv⟩:=C.lift (S h) (isOpen_S h) (convex_S h) P F.diff
    (fun z hz=>hAC (F.maps hz)) (α.path v) (α.interior v hv) (β.path v) (β.interior v hv) (hPhys v hv).symm
  have hT:∀t∈Ioo (0:I) 1,T (α.path t)=β.path t:=
    C.uniq isPreconnected_Ioo (Td.continuousOn.comp α.path.continuous.continuousOn α.interior)
      β.path.continuous.continuousOn (Tm.comp α.interior)
      (fun t ht=>(Tp _ (α.interior t ht)).trans (hPhys t ht)) hv Tv
  obtain ⟨α',β',ha₀,ha₁,hb₀,hb₁,hRect,hT'⟩:=actual_fine_gap_pinned_low_rectangle
    Td.continuousOn Tm α β hT hδ h₀ h₁
  have hCert(x:ℝ)(hx:x∈Ioo (min (β.path 0).re (β.path 1).re) (max (β.path 0).re (β.path 1).re))
      (hxM:x∈MC):
      ∃i:Fin m,∃n:ℤ,a i+n∈Icc (l-ε) (u+ε)∧
        Tendsto (fun s:ℝ=>T (ζ i s+n)) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
    obtain ⟨i,hi⟩:=hCoarse x hxM
    have hx':x∈Ioo (min (β'.path 0).re (β'.path 1).re) (max (β'.path 0).re (β'.path 1).re):=by
      rw [hb₀,hb₁];exact hx
    obtain ⟨r,hr,hrk,η,hη,w,hw,hP,s,hs,t,ht,hHit⟩:=actual_crossed_coarse_mark_ray hK hU (hKA.trans hAU)
      EC C RC hCF (γc i) (γzero i) (γone i) (fun z hz=>hAC (γmap i hz)) (γinj i) hi β' hx'
    have hsw:(s:ℝ)*w∈Ioo (0:ℝ) 1:=⟨mul_pos hs.1 hw.1,(mul_le_of_le_one_left hw.1.le hs.2.le).trans_lt hw.2⟩
    have hPz:P (α'.path t)=γ i ((s:ℝ)*w):=by
      rw [←Tp _ (α'.interior t ht),hT' t ht,←hHit,hP s hs]
    obtain ⟨n,hn,hNear⟩:=hLow i _ (α'.interior t ht) (hRect t ht).2.2 _ hsw hPz
    have hMark:a i+(n:ℝ)∈Icc (l-ε) (u+ε):=by
      have hB:=abs_lt.mp hNear
      exact ⟨by linarith [(hRect t ht).1.1,hB.2],by linarith [(hRect t ht).1.2,hB.1]⟩
    let G:ℝ→ℂ:=fun t=>T (ζ i t+n)
    have hGm:MapsTo G (Ioo 0 1) (S k):=fun t ht=>Tm (add_mem (ζm i ht) n)
    have hGc:ContinuousOn G (Ioo 0 1):=Td.continuousOn.comp ((ζc i).add continuousOn_const)
      (fun t ht=>add_mem (ζm i ht) n)
    have hGp:∀t∈Ioo 0 1,Q (G t)=γ i t:=by
      intro t ht
      change Q (T (ζ i t+n))=γ i t
      rw [Tp _ (add_mem (ζm i ht) n),F.per (ζm i ht) n,ζp i t ht]
    have hHit':G ((s:ℝ)*w)=η.path s:=by
      change T (ζ i ((s:ℝ)*w)+n)=η.path s
      rw [←hn,hT' t ht,←hHit]
    have hLim:=actual_crossed_ray_mark_pinned C hrk η hGc hGm hGp hw hP hs hHit'
    rw [hη] at hLim
    exact ⟨i,n,hMark,hLim⟩
  intro x hx hxM y hy hyM
  obtain ⟨i,n,hi,hxL⟩:=hCert x hx hxM
  obtain ⟨j,p,hj,hyL⟩:=hCert y hy hyM
  have he:a i+(n:ℝ)=a j+(p:ℝ):=hFew _ hi (hFineMark i n) _ hj (hFineMark j p)
  have hij:i=j:=hDistinct (by change RF.axisPhase (a i)=RF.axisPhase (a j);rw [←RF.axisPhase_period (a i) n,←RF.axisPhase_period (a j) p,he])
  subst j
  have hnp:n=p:=by exact_mod_cast (show (n:ℝ)=(p:ℝ) by linarith)
  subst p
  exact ofReal_injective (tendsto_nhds_unique hxL hyL)

end GeneralMultibrot.CanonicalFullContinuum
