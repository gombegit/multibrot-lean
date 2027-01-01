/- Simultaneous actual standard-obstacle family with one fixed
whole source and target ring. Every member uses its prescribed
periodic target's already fixed true wave list. The local
source mark count is at most d times the genuine relative
sewn degree, proved from the SAME regular physical cap fiber.
No independently selected target side or absolute period factor. -/
module
public import GeneralMultibrot.ActualDLFixedSewnTargetWaves
public import GeneralMultibrot.ActualFilledCapDegree
public import GeneralMultibrot.ActualSelectedDiskCapture
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLSewnObstacleFromPhysical GeneralMultibrot.ActualDLFixedSewnTargetWaves
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualFilledCapDegree
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
namespace GeneralMultibrot.ActualDLFixedTargetObstacleFamily
set_option maxHeartbeats 2600000

/-- All actual inverse-petal obstacles in a given true pruned
source tree with the literal chosen fixed target wave list,
uniformly many source marks and exact whole return degree. -/
theorem actual_fixed_target_obstacle_family {d t:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {Y Y' K L W T:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    {e Dmax m:ℕ}(he:0<e)(heM:e≤Dmax)(heDy:(e:ℝ)≤2^m)
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    (hCV:Disjoint Y' (criticalValueSet d c t))
    (hWK:W⊆K)(hTL:T⊆L)(hW:IsCompact W)(hWc:IsPreconnected W)(hWG:W⊆filledJuliaSet d c)
    (hT:IsCompact T)(hWT:W⊆((criticalIter d c)^[t])⁻¹'T)
    {M:ℝ}{ι:Type*}
    (Q Q':ι→Set ℂ)
    (hQ:∀i,IsCompact (Q i)∧IsConnected (Q i)∧IsPreconnected (Q i)ᶜ∧(Q i).Nontrivial)
    (hQ':∀i,IsCompact (Q' i)∧IsConnected (Q' i)∧IsPreconnected (Q' i)ᶜ∧(Q' i).Nontrivial)
    (hQW:∀i,Q i⊆W)(hQ'T:∀i,Q' i⊆T)(hAtt:∀i,Attached hd c (Q i))
    (hCx:∀i,∃x,((criticalIter d c)^[t]) x∈Q' i∧Q i=connectedComponentIn (((criticalIter d c)^[t])⁻¹'Q' i) x)
    (C:RingCoordinates A.D (A.H ''W))(D:RingCoordinates B.D (B.H ''T))
    (RC:ReflectedOrdinaryEnd C.theta C.P C.h)(Ret:ActualWaveReturnCover C D R.G e)
    (D₀:∀i,RingCoordinates B.D (B.H ''Q' i))
    (RD₀:∀i,ReflectedOrdinaryEnd (D₀ i).theta (D₀ i).P (D₀ i).h)
    (F:∀i,FixedTargetWaves d (D₀ i) D (RD₀ i) M Dmax m):
    ∃Z:ι→SewnStandardObstacleData A.D M Dmax m,
      ∀i,(Z i).K=A.H ''Q i∧(Z i).T=A.H ''W∧(Z i).sourceN≤d*e∧(Z i).D=e∧
        ∃hn:(Z i).targetN=d,∀j:Fin d,(Z i).u (Fin.cast hn.symm j)=(F i).Z.u j∧(Z i).v (Fin.cast hn.symm j)=(F i).Z.v j:=by
  classical
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  have hCVfin:(criticalValueSet d c t).Finite:=(Set.finite_Icc 1 t).image _
  have hEach(i:ι):∃Z:SewnStandardObstacleData A.D M Dmax m,
      Z.K=A.H ''Q i∧Z.T=A.H ''W∧Z.sourceN≤d*e∧Z.D=e∧
        ∃hn:Z.targetN=d,∀j:Fin d,Z.u (Fin.cast hn.symm j)=(F i).Z.u j∧Z.v (Fin.cast hn.symm j)=(F i).Z.v j:=by
    let Tgt:=F i
    let Ct:Set ℂ:=range Tgt.r
    have hCt:Ct.Finite:=finite_range _
    have hCtn:Ct.Nonempty:=range_nonempty _
    have hCtN:∀q∈Ct,‖q‖=1:=by rintro _ ⟨j,rfl⟩;exact Tgt.rn j
    have hNC:∃w∈Q' i,w∉criticalValueSet d c t:=by
      by_contra! h
      exact ((hQ' i).2.1.isPreconnected.infinite_of_nontrivial (hQ' i).2.2.2) (hCVfin.subset h)
    obtain ⟨w,hw,hwr⟩:=hNC
    obtain ⟨x,hx,hComp⟩:=hCx i
    obtain ⟨hQc,hQco,hQf,hQn⟩:=hQ i
    obtain ⟨hQ'c,hQ'co,hQ'f,hQ'n⟩:=hQ' i
    obtain ⟨Z,hZK,hZT,hZN,hZD,hN,hZside⟩:=actual_sewn_obstacle_from_physical_inverse hc A B he heM heDy R
      hQc hQco hQf hQn hQ'c hQ'co hQ'f hQ'n (hQW i) hWK (hQ'T i) hTL hW hWc hWG hT (hAtt i)
      hx hComp hw hwr hWT C (D₀ i) D RC (RD₀ i) Ret hCt hCtn hCtN Tgt.complete
      Tgt.Jtd Tgt.Jtm Tgt.Jti Tgt.Jte Tgt.Jtp Tgt.JtIm Tgt.s Tgt.so Tgt.sp Tgt.cover Tgt.Z Tgt.waves
    have hCount:=actual_filled_peripheral_degree_eq_regular_cap_fiber hd c A B hCV R.maps R.diff R.proper
      R.cap R.ann R.rel R.count (hTL (hQ'T i hw)) hwr
    have hRegFin:({z:ℂ|z∈K∧(criticalIter d c)^[t] z=w}:Set ℂ).Finite:=
      (GeneralMultibrot.ActualSelectedDiskCapture.actual_iterate_fiber_finite hd c w t).subset (fun z hz=>hz.2)
    have hDegree:{z:ℂ|z∈Q i∧(criticalIter d c)^[t] z=w}.ncard≤e:=by
      rw[←hCount]
      exact Set.ncard_le_ncard (fun z hz=>⟨hWK (hQW i hz.1),hz.2⟩) hRegFin
    have hCtCard:Ct.ncard=d:=by
      rw[Set.ncard_range_of_injective Tgt.ri];simp
    exact ⟨Z,hZK,hZT,hZN.trans (by rw[hCtCard];exact Nat.mul_le_mul_left _ hDegree),hZD,hN,hZside⟩
  choose Z hZ using hEach
  exact ⟨Z,hZ⟩

end GeneralMultibrot.ActualDLFixedTargetObstacleFamily
