/-
Two actual globally calibrated same-side wave slots from the local
ordinary return's exact whole interval images. The original and
target old tree sides use the SAME common-cap lift. Freeness from
both original and deeper complete obstacles follows from the
literal physical return of every point approaching the compact hole.
-/
module
public import GeneralMultibrot.ActualDLSubslotCalibration
public import GeneralMultibrot.ActualDLGlobalOrdinaryReturn
public import GeneralMultibrot.ActualDLGlobalReturnRingCover

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2200000

/-- A continuous increasing bijection sends the exact open interval
to the open interval between its endpoint values. -/
theorem actual_real_increasing_full_interval {g:ℝ→ℝ}(gm:StrictMono g)(gs:Surjective g)(a c:ℝ):
    g '' Ioo a c=Ioo (g a) (g c):=by
  ext w;constructor
  · rintro ⟨x,hx,rfl⟩;exact ⟨gm hx.1,gm hx.2⟩
  · intro hw;obtain ⟨x,rfl⟩:=gs w
    exact ⟨x,⟨gm.lt_iff_lt.1 hw.1,gm.lt_iff_lt.1 hw.2⟩,rfl⟩

/-- Exact global pair of wave slots. The two local intervals lie
inside one original petal side, each returns onto exactly one
translate of the target petal side. In particular all the ordinary
boundary coordinates, maximum-width side labels, true free-side
collars and relative deck offsets are coherent. -/
theorem actual_two_calibrated_petal_slots
    {U K T W V Q E X:Set ℂ}
    (hU:IsOpen U)(hT:IsCompact T)(hW:IsCompact W)(hWU:W⊆U)(hKT:K⊆T)(hTW:T⊆W)
    (hV:IsOpen V)(hE:IsCompact E)(hEV:E⊆V)(hQE:Q⊆E)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates U W)
    (D₀:RingCoordinates V Q)(D:RingCoordinates V E)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)
    {ι:ℂ→ℂ}(Ep:EndTransport A.P D₀.P ι A.h D₀.h)(Et:EndTransport B.P D.P ι B.h D.h)
    (hCap:∀z∈T\K,ι z∈E\Q)
    {J₁ J₂ Jt:ℂ→ℂ}
    (J₁d:DifferentiableOn ℂ J₁ (S B.h))(J₂d:DifferentiableOn ℂ J₂ (S C.h))
    (J₁m:MapsTo J₁ (S B.h) (S A.h))(J₂m:MapsTo J₂ (S C.h) (S B.h))
    (J₁i:InjOn J₁ (S B.h))(J₂i:InjOn J₂ (S C.h))
    (J₁e:∀z∈S B.h,A.P (J₁ z)=B.P z)(J₂e:∀z∈S C.h,B.P (J₂ z)=C.P z)
    (J₁p:∀z∈S B.h,J₁ (z+1)=J₁ z+1)(J₂p:∀z∈S C.h,J₂ (z+1)=J₂ z+1)
    (J₁Im:J₁ '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)(J₂Im:J₂ '' S C.h=S B.h∩(B.P ⁻¹'W)ᶜ)
    (Jtd:DifferentiableOn ℂ Jt (S D.h))(Jtm:MapsTo Jt (S D.h) (S D₀.h))(Jti:InjOn Jt (S D.h))
    (Jte:∀z∈S D.h,D₀.P (Jt z)=D.P z)(Jtp:∀z∈S D.h,Jt (z+1)=Jt z+1)
    (JtIm:Jt '' S D.h=S D₀.h∩(D₀.P ⁻¹'E)ᶜ)
    {f L:ℂ→ℂ}{Dg:ℕ}(R:ActualWaveReturnCover C D f Dg)
    (hX:IsOpen X)(hKX:K⊆X){μ:ℝ→ℝ}(μc:Continuous μ)
    (hL:∀x:ℝ,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S D₀.h] (μ x:ℂ)))
    (hComm:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),D₀.P (L z)=f (A.P z))
    (hMap:∀z∈W\K,z∈X\K→f z∈E\Q)
    {n:ℕ}{s:ℕ→ℝ}(hs:∀i<n,s i<s (i+1))(hsp:s n=s 0+1)
    {Ct:Set ℂ}(hCt:∀x:ℝ,RD₀.axisPhase x∈Ct↔∃i:Fin n,∃l:ℤ,x=s i+l)
    (hTgt:∀q∈closure (D₀.theta '' (E\Q)),‖q‖=1→q∈Ct)
    (Z:TargetFreeSideList D₀ D Jt (n:=n) s)(i:Fin n)
    {a c a₁ c₁ a₂ c₂:ℝ}(ha:Ep.k a=s i)(hc:Ep.k c=s (i+1))
    (h₁:a≤a₁)(h₂:a₁<c₁)(h₃:c₁≤a₂)(h₄:a₂<c₂)(h₅:c₂≤c)
    {l₁ l₂:ℤ}
    (hImg₁:μ '' Ioo a₁ c₁=Ioo (s i+l₁) (s (i+1)+l₁))
    (hImg₂:μ '' Ioo a₂ c₂=Ioo (s i+l₂) (s (i+1)+l₂)):
    ∃t j k:ℤ,
      ∃S₁:CalibratedFreeSlot B C D RB J₂ (endTransportShift B D Et t) R.ν (Z.u i) (Z.v i) j,
      ∃S₂:CalibratedFreeSlot B C D RB J₂ (endTransportShift B D Et t) R.ν (Z.u i) (Z.v i) k,
        S₁.c≤S₂.a:=by
  have hac:a<c:=Ep.km.lt_iff_lt.1 (by rw [ha,hc];exact hs i i.isLt)
  have hspan:c≤a+1:=Ep.km.le_iff_le.1 (by rw [hc,Ep.kp,ha];exact actual_sorted_mark_span s hs hsp i)
  have hOldmap:MapsTo Ep.k (Ioo a c) (Ioo (s i) (s (i+1))):=by
    intro x hx;exact ⟨by rw [←ha];exact Ep.km hx.1,by rw [←hc];exact Ep.km hx.2⟩
  have hFreeTarget:∀x∈Ioo (s i) (s (i+1)),RD₀.axisPhase x∉closure (D₀.theta '' (E\Q)):=by
    intro x hx h
    exact actual_sorted_interval_mark_free RD₀ s hs hsp hCt (i:=i) (n:=0) (x:=x)
      (by simpa using hx) (hTgt _ h (RD₀.axisPhase_norm x))
  have hEpL:∀x:ℝ,Tendsto Ep.T (𝓝[S A.h] (x:ℂ)) (𝓝[S D₀.h] (Ep.k x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨Ep.low x,eventually_mem_nhdsWithin.mono Ep.m⟩
  have hEpC:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),D₀.P (Ep.T z)=ι (A.P z):=fun x=>
    eventually_mem_nhdsWithin.mono fun z hz=>Ep.c _ hz
  have hFreeOld:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)):=by
    intro x hx hm
    exact hFreeTarget _ (hOldmap hx) (actual_global_obstacle_mark_preimage A D₀ RA RD₀
      hT (hTW.trans hWU) hU (hKT.trans (hTW.trans hWU)) hEpL hEpC (fun z hz _=>hCap _ hz) hm)
  obtain ⟨bOld,_,_,bOldc,bOldm,_,_,_,bOldL⟩:=actual_nested_free_side_full_extent hU hT (hTW.trans hWU)
    hKT A B RA J₁d J₁i J₁e J₁p J₁Im hac hspan hFreeOld
  obtain ⟨t,hAlign⟩:=actual_same_cap_free_side_alignment A B D₀ D RA RD₀ Ep Et
    J₁i Jti J₁e Jte J₁Im JtIm isPreconnected_Ioo (nonempty_Ioo.mpr hac)
    bOldc (Z.cont i) hOldmap (fun x hx=>(bOldL _ hx).1) (Z.forward i) hFreeOld hFreeTarget
  have hInside:∀x∈Ioo a c,(endTransportShift B D Et t).k (bOld x)∈Icc (Z.u i) (Z.v i):=by
    intro x hx
    rw [hAlign _ hx]
    exact Ioo_subset_Icc_self (Z.image i ▸ mem_image_of_mem (Z.b i) (hOldmap hx))
  have hSlot (a' c':ℝ)(ha':a≤a')(hc':c'≤c)(hac':a'<c')(l:ℤ)
      (hImg:μ '' Ioo a' c'=Ioo (s i+l) (s (i+1)+l)):
      ∃j:ℤ,∃S₀:CalibratedFreeSlot B C D RB J₂ (endTransportShift B D Et t) R.ν (Z.u i) (Z.v i) j,
        bOld '' Ioo a' c'=Ioo S₀.a S₀.c:=by
    obtain ⟨bt,btc,btL,btImg,hFreeT⟩:=actual_shifted_target_free_side hV hE hEV hQE D₀ D RD₀
      Jtd Jtm Jti Jte Jtp JtIm hs hsp hCt hTgt Z i l
    have hμmap:MapsTo μ (Ioo a' c') (Ioo (s i+l) (s (i+1)+l)):=by
      intro x hx; rw [←hImg];exact mem_image_of_mem μ hx
    have hFree:∀x∈Ioo a' c',RA.axisPhase x∉closure (A.theta '' (W\K)):=by
      intro x hx hm
      exact hFreeT _ (hμmap hx) (actual_global_obstacle_mark_preimage A D₀ RA RD₀ hW hWU hX hKX
        hL hComm hMap hm)
    have hOnto:(bt∘μ) '' Ioo a' c'=Ioo (Z.u i+l) (Z.v i+l):=by rw [image_comp,hImg,btImg]
    exact actual_calibrated_petal_subslot hU hW hWU hKT hTW A B C D₀ D RA RB RD₀
      (endTransportShift B D Et t) J₁d J₂d J₁m J₂m J₁i J₂i Jti J₁e J₂e J₁p J₂p J₁Im J₂Im Jte JtIm
      R.Fm R.Fe R.νc R.νL ha' hc' hac' hspan bOldc bOldm (fun x hx=>(bOldL _ hx).2) hInside
      hFree btc μc.continuousOn hμmap btL (fun x _=>hL x) (fun x _=>hComm x) hFreeT hOnto
  obtain ⟨j,S₁,hI₁⟩:=hSlot a₁ c₁ h₁ (h₃.trans (h₄.le.trans h₅)) h₂ l₁ hImg₁
  obtain ⟨k,S₂,hI₂⟩:=hSlot a₂ c₂ (h₁.trans (h₂.le.trans h₃)) h₅ h₄ l₂ hImg₂
  exact ⟨t,j,k,S₁,S₂,actual_subslot_image_order bOldm h₁ h₃ h₅ h₂ h₄ hI₁ hI₂ S₁.ac S₂.ac⟩

end GeneralMultibrot.ActualDLRealAttachment
