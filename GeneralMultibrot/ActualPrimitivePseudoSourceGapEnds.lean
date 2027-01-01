/- Genuine corrected source universal lift and actual low/far terminal tests. The finite class geometry requires continuity of the *real* strip T only, not holomorphicity. -/
module
public import GeneralMultibrot.ActualPrimitiveTrimmedEndGeometryChain
public import GeneralMultibrot.PrimitiveProperHomotopyTails
public import GeneralMultibrot.CanonicalActualGapMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveTrimmedTailSeeds GeneralMultibrot.ActualPrimitiveSelectedFarExclusion
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.RouteArcCount
open GeneralMultibrot.CanonicalPeriodicGapArea
namespace GeneralMultibrot.ActualPrimitivePseudoSourceGapEnds
set_option autoImplicit false
set_option maxHeartbeats 4200000
theorem actual_pseudo_source_based_gap_ends {ι:Type}[Fintype ι]{Y X:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(L Lsmall:LowSystem H)(a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)
    {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)
    (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
    {P₀ T R F:ℂ→ℂ}{h₀:ℝ}{N₀:Filter ℂ}(A₀:AF X N₀ P₀ h₀)(hX:IsOpen X)
    (e f:ι)(Td:ContinuousOn T (S h₀))(Tm:MapsTo T (S h₀) (S (h e)))
    (hRT:∀z∈S h₀,R (T z)=z)(hT:∀z∈S h₀,P e (T z)=F (P₀ z))
    {κ:Type}[Fintype κ](b:κ→Arc P h)(l r:κ→ℝ)(hBE:∀i,(b i).e=e)(hJ:∀i,Icc (l i) (r i)⊆(b i).J)
    {δ ε:ℝ}(hδ:0<δ)(hδL:δ≤L.k e)(hδE:δ≤ε*h e)
    (hFar:∀i,∀w∈S (h (b i).e),w.re∈Icc (l i) (r i)→h (b i).e-δ<w.im→(b i).T w∈S (L.k (b i).f))
    (hMiddle:∀i j z w,z∈S (h i)→w∈S (Lsmall.k j)→P i z=P j w→z.im<δ∨h i-δ<z.im)
    (γ:C(J,ℂ))(hγ:∀t,γ t∈X)(β:J→trimmed H L a)(hβ:Continuous β)
    (hProj:∀t,F (γ t)=(β t:ℂ))
    (hNon:¬PTriv (pulledPath H L a (E:=E) β))
    (hNoSel:∀i,¬∃B:MarkedPath (Y:=Y) (b i),B.path=pulledPath H L a (E:=E) β)
    {s₀:ℝ}(hs₀:0<s₀)(hStartTail:∀t:J,(t:ℝ)<s₀→(β t:ℂ)∈P e '' S (L.k e))
    (hPullStart:∀ε>0,∃s>0,∀t:J,(t:ℝ)<s→(pulledPath H L a (E:=E) β t:ℂ)∈P e '' S ε)
    (t₀:J)(ht₀:(t₀:ℝ)<s₀)(ht₀':(t₀:ℝ)<1/4)(u₀:ℂ)(hu₀:u₀∈S h₀)(huP:P₀ u₀=γ t₀)
    (huT:T u₀∈S (L.k e))(huLow:(T u₀).im≤ε*h e)
    (hFinishTail:∃s>0,∀t:J,1-s<(t:ℝ)→(β t:ℂ)∈P f '' S (L.k f))
    (hFinishTiny:∃s>0,∀t:J,1-s<(t:ℝ)→(β t:ℂ)∈P f '' S (Lsmall.k f))
    (hPullFinish:∀ε>0,∃s>0,∀t:J,1-s<(t:ℝ)→(pulledPath H L a (E:=E) β t:ℂ)∈P f '' S ε):
    ∃z:C(J,ℂ),∃t₁:J,(t₀:ℝ)<(t₁:ℝ)∧(∀t,z t∈S (h e))∧
      (∀t,P e (z t)=(β t:ℂ))∧(∀t,γ t=P₀ (R (z t)))∧
      (z t₀).im≤ε*h e∧(1-ε)*h e≤(z t₁).im∧
      -(z t₁).re∈Cm (fun i=> -r i) (fun i=> -l i):=by
  let q:C(J,X):=⟨fun t=>⟨γ t,hγ t⟩,γ.continuous.subtype_mk _⟩
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨G,⟨hG0,hG⟩,_⟩:=A₀.actual_cover hX |>.existsUnique_continuousMap_lifts q t₀ ⟨u₀,hu₀⟩ (Subtype.ext huP)
  let v:C(J,ℂ):=⟨fun t=>G t,G.continuous.subtype_val⟩
  have hv(t:J):v t∈S h₀:=(G t).2
  have hVP(t:J):P₀ (v t)=γ t:=congrArg Subtype.val (congrFun hG t)
  have hV0:v t₀=u₀:=congrArg Subtype.val hG0
  let z:C(J,ℂ):=⟨fun t=>T (v t),Td.comp_continuous v.continuous hv⟩
  have hz(t:J):z t∈S (h e):=Tm (hv t)
  have hZP(t:J):P e (z t)=(β t:ℂ):=by rw [show z t=T (v t) from rfl,hT _ (hv t),hVP,hProj]
  have hPhysical(t:J):γ t=P₀ (R (z t)):=by rw [show z t=T (v t) from rfl,hRT _ (hv t),hVP]
  have hZ0:z t₀=T u₀:=by change T (v t₀)=T u₀;rw [hV0]
  have hStart:=actual_trim_start_from_seed H L a ha hEi β e z hz hZP hs₀ t₀ ht₀ (hZ0.symm ▸ huT) hStartTail hPullStart
  obtain ⟨s,hs,hTail⟩:=hFinishTail
  obtain ⟨q, hq,hTiny⟩:=hFinishTiny
  obtain ⟨t₁,ht₁,ht₁'⟩:=choose_high_time (lt_min hs hq) (show 0<(1:ℝ)/4 by norm_num)
  have hts:1-s<(t₁:ℝ):=by linarith [min_le_left s q]
  have htq:1-q<(t₁:ℝ):=by linarith [min_le_right s q]
  obtain ⟨w,hw,hWP⟩:=hTiny t₁ htq
  have hAlt:=hMiddle e f (z t₁) w (hz _) hw ((hZP _).trans hWP.symm)
  have hExit:=actual_projected_terminal_exclusion H L a ha hEi hY hCompact b l r e f hBE hJ δ hδ hδL hFar
    β hβ z hz hZP hStart hNon hNoSel hs hTail hPullFinish t₁ hts hAlt
  refine ⟨z,t₁,by linarith,hz,hZP,hPhysical,hZ0.symm ▸ huLow,?_,hExit.2⟩
  linarith [hExit.1,hδE]


end GeneralMultibrot.ActualPrimitivePseudoSourceGapEnds
