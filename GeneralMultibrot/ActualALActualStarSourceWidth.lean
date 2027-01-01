/- Actual S5 selected original analytic whole class × actual
opposite rotated whole class in the SAME source global cover.
Construct the original model's four true announced sector marks,
recover the literal original proper reference's precise model
pair, transport the chosen cover lines topologically, and use
analytic source widths only. Source-only recovery. -/
module
public import GeneralMultibrot.ActualALModelStarReferencePair
public import GeneralMultibrot.ActualPhaseAStarClassUniqueness

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualPhaseAStarClassUniqueness
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualGlobalFlowerWidth GeneralMultibrot.ActualGlobalFlowerLineOrder
open GeneralMultibrot.ActualDiskMarkedWidth (disk)
open GeneralMultibrot.SatelliteTwoCoords (chi)
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
open GeneralMultibrot.ActualPhaseANestedRefinement (CellSystem)
open GeneralMultibrot.ActualPhaseARelativeAttachment (ReturnGeom)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4200000

/-- For one chosen actual model star and four ordered actual host
sectors, the literal selected original proper model/source reference
is the 0--2 pair of the true global source cover. The 1--3 pair is
an actual rotated Arc in that SAME source system, and their true
whole source widths have product at most one. Both transported
pair squares and all true chosen source lines are retained. -/
theorem actual_AL_source_width_from_four_actual_star_sides {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H₀:ℝ}(hH:0<H₀){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (St:CellSystem hd c H₀ Lold X)
    (N:CellSystem hd c H₀ Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H₀ (St.sample i)) (actualFlower Lnew i) H₀)
    {P θ φ:Fin p→ℂ→ℂ}{h:Fin p→ℝ}
    (Hm:Sys (flowerComplement Lnew H₀) (fun i:Fin p=>𝓝ˢ (actualFlower Lnew i)) P h)
    (Ext:∀i:Fin p,ExteriorPair (actualFlower Lnew i) (φ i) (θ i))
    (A:∀i:Fin p,UniversalEnd (flowerComplement Lnew H₀) (𝓝ˢ (actualFlower Lnew i)) (θ i) (P i) (h i))
    (R:∀i:Fin p,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    {Y':Set ℂ}{N':Fin p→Filter ℂ}{Q:Fin p→ℂ→ℂ}{k:Fin p→ℝ}{F:ℂ→ℂ}
    (Hs:Sys Y' N' Q k)(E:∀i:Fin p,TopologicalEndTransport (P i) (Q i) F (h i) (k i))
    (base:Fin p)(hE:InjOn (E base).T (S (h base)))
    (x:↥X){ψ:ℂ→ℂ}
    (hψ:TauCeti.IsNormalizedRiemannMapOn ψ (connectedComponentIn (obstacle (Lnew:=Lnew) St B)ᶜ x.1) x.1)
    (o:Fin 4→{a:Σi:Fin p,Fin (B i).m // ((B a.1).b a.2:ℂ)=x.1})(ho:Injective o)
    (s:Fin 4→ℝ)(hs:∀i:Fin 4,s i∈Ioo ((B (o i).1.1).r (o i).1.2) ((B (o i).1.1).r ((o i).1.2.val+1)))
    (j:Fin 4→ℂ)(hJ:∀i:Fin 4,Tendsto (ψ∘(B (o i).1.1).R)
      (𝓝[cutSector (B (o i).1.1).h ((B (o i).1.1).r (o i).1.2) ((B (o i).1.1).r ((o i).1.2.val+1))] ((s i:ℂ)*Complex.I)) (𝓝 (j i)))
    (hOrder:∃a b c d:ℝ,phaseAngle a=j 0∧phaseAngle b=j 1∧phaseAngle c=j 2∧phaseAngle d=j 3∧
      a<b∧a<c∧a<d∧b<a+1∧c<a+1∧d<a+1∧((b<c∧c<d)∨(d<c∧c<b)))
    {T R':ℂ→ℂ}(aL:Lift (P (o 0).1.1) (P (o 2).1.1) (h (o 0).1.1) (h (o 2).1.1) T R')
    (aN:Nt (h (o 0).1.1) (h (o 2).1.1) T)
    (α:ProperIdealPath (h (o 0).1.1) 0 (h (o 0).1.1) univ (⟨(o 0).1.1,(o 2).1.1,T,R',aL,aN⟩:Arc P h).J)
    (ξ:C(I,ℂ))(hξ0:ξ 0∈actualFlower Lnew (o 0).1.1)(hξ1:ξ 1∈actualFlower Lnew (o 2).1.1)
    (hStar:∀r∈Ioo (0:I) 1,ξ r∈actualStarDisk St B x)
    (hTrace:∀r∈Ioo (0:I) 1,P (o 0).1.1 (α.path r)=ξ r)
    (b:Arc Q k)(β:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    (hPhys:∀r∈Ioo (0:I) 1,Q b.e (β.path r)=F (ξ r)):
    let e:=fun i:Fin 4=>(o i).1.1
    let he:Injective e:=(actual_star_flower_index_injective St B x).comp ho
    let a:Arc P h:=⟨e 0,e 2,T,R',aL,aN⟩
    ∃Tm Rm:Fin 4→ℂ→ℂ,∃Wm:∀i,Lift (P (e i)) (P base) (h (e i)) (h base) (Tm i) (Rm i),
    ∃Ts Rs:Fin 4→ℂ→ℂ,∃Ws:∀i,Lift (Q (e i)) (Q base) (k (e i)) (k base) (Ts i) (Rs i),
      (∀i z,z∈S (h (e i))→Ts i ((E (e i)).T z)=(E base).T (Tm i z))∧
      a.Eqv (global_pair_arc Hm (Wm 0) (Wm 2) (he.ne (by decide:(0:Fin 4)≠2)))∧
      b.Eqv (global_pair_arc Hs (Ws 0) (Ws 2) (he.ne (by decide:(0:Fin 4)≠2)))∧
      b.wid*(global_pair_arc Hs (Ws 1) (Ws 3) (he.ne (by decide:(1:Fin 4)≠3))).wid≤1∧
      (∀a':Arc P h,a'.e=e 1→a'.f=e 3→∀w:↥X,ActualS5ModelStarRep Lnew St B w a'→
        a'.Eqv (global_pair_arc Hm (Wm 1) (Wm 3) (he.ne (by decide:(1:Fin 4)≠3)))):=by
  intro e he a
  obtain ⟨L,Tm,Rm,Wm,v,hLd,hLm,hLz,hLim,_,_⟩:=actual_state_four_global_rectangles_width hd hq hc hy hH
    Lold Lnew O G St N hSub B x hψ Hm Ext R base o ho s hs j hJ hOrder
  have hLi:InjOn L disk:=by
    intro u hu w hw hEq
    obtain ⟨z,hz,hez⟩:=hψ.bijOn.surjOn hu
    obtain ⟨z',hz',hez'⟩:=hψ.bijOn.surjOn hw
    have hL:L (ψ z)=L (ψ z'):=by rw [hez,hez',hEq]
    have hezEq:z=z':=(hLz z hz).symm.trans ((congrArg (P base) hL).trans (hLz z' hz'))
    rw [←hez,←hez',hezEq]
  have hAM:a.Eqv (global_pair_arc Hm (Wm 0) (Wm 2) (he.ne (by decide:(0:Fin 4)≠2))):=
    actual_AL_model_star_reference_pair_eqv hd hq hc hy hH Lold Lnew O G St N hSub B Hm A x hψ
      base L hLd.continuousOn hLm hLz a (he.ne (by decide:(0:Fin 4)≠2))
      (o 0).1.2 (o 2).1.2 (o 0).2 (o 2).2 (Wm 0) (Wm 2) (v 0) (v 2) (s 0) (s 2)
      (hs 0) (hs 2) (hJ 0) (hJ 2) (hLim 0) (hLim 2) α ξ hξ0 hξ1 hStar hTrace
  obtain ⟨Ts,Rs,Ws,hSq,_,_,hProd⟩:=actual_AL_transfer_four_star_linked_widths Hm Hs E base hE L hLd.continuousOn hLm hLi
    e he Wm v j hLim hOrder
  let aM:=global_pair_arc Hm (Wm 0) (Wm 2) (he.ne (by decide:(0:Fin 4)≠2))
  let aS:=global_pair_arc Hs (Ws 0) (Ws 2) (he.ne (by decide:(0:Fin 4)≠2))
  let bS:=global_pair_arc Hs (Ws 1) (Ws 3) (he.ne (by decide:(1:Fin 4)≠3))
  have hPair:=actual_AL_transferred_pair_square Hm Hs E (Wm 0) (Wm 2) (Ws 0) (Ws 2)
    (hSq 0) (hSq 2) (he.ne (by decide:(0:Fin 4)≠2))
  let AI:ArcImage E aM:=⟨aS.T,aS.T',aS.L,aS.N,hPair⟩
  have hb:b.Eqv aS:=actual_AL_transferred_literal_pair_eqv Hm Hs E a aM AI b hAM α β
    (fun r hr=>(hPhys r hr).trans (congrArg F (hTrace r hr).symm))
  obtain ⟨C₀⟩:=exists_rec Hs GeneralMultibrot.CanonicalQuadIntegral.quadMap aS
  obtain ⟨C₁⟩:=exists_rec Hs GeneralMultibrot.CanonicalQuadIntegral.quadMap bS
  have hh:=hProd C₀ C₁
  rw [←C₀.wid,←C₁.wid] at hh
  have hWidth:b.wid=aS.wid:=Arc.Rel.wid Hs GeneralMultibrot.CanonicalQuadIntegral.quadMap (Or.inl hb)
  rw [←hWidth] at hh
  refine ⟨Tm,Rm,Wm,Ts,Rs,Ws,hSq,hAM,hb,hh,?_⟩
  intro a' hE' hF' w hRep
  rcases a' with ⟨e',f',T',R'',a'L,a'N⟩
  change e'=e 1 at hE'
  change f'=e 3 at hF'
  subst e'
  subst f'
  let a':Arc P h:=⟨e 1,e 3,T',R'',a'L,a'N⟩
  obtain ⟨α',ξ',h0',h1',hStar',hTrace'⟩:ActualS5ModelStarRep Lnew St B w a':=hRep
  have hx:w=x:=actual_state_two_flower_star_unique hd hq hc hy hH Lold Lnew O G St N hSub B
    (he.ne (by decide:(1:Fin 4)≠3)) (x:=x) (w:=w) ⟨(o 1).1.2,(o 1).2⟩ ⟨(o 3).1.2,(o 3).2⟩
    ξ' h0' h1' hStar'
  subst w
  exact actual_AL_model_star_reference_pair_eqv hd hq hc hy hH Lold Lnew O G St N hSub B Hm A x hψ
    base L hLd.continuousOn hLm hLz a' (he.ne (by decide:(1:Fin 4)≠3))
    (o 1).1.2 (o 3).1.2 (o 1).2 (o 3).2 (Wm 1) (Wm 3) (v 1) (v 3) (s 1) (s 3)
    (hs 1) (hs 3) (hJ 1) (hJ 3) (hLim 1) (hLim 3) α' ξ' h0' h1' hStar' hTrace' 

end GeneralMultibrot.ActualALMeasuredSelection
